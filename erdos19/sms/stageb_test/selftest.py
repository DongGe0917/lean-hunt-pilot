#!/usr/bin/env python3
"""End-to-end self-test for stageb_convert.py.

T1 synthetic sb lines with hand-computed DIMACS expectations.
T2 observation-run archive (sms/evac/obs/, sha-sealed complete files)
   converted against a locally regenerated L_13_55.cnf; output checked
   by (a) an independent closed-form-only retranslator on a line sample,
   (b) PySAT's CNF parser (independent code path) clause counting.
T3 var-map dump/load round trip produces byte-identical output.
Run: python3 selftest.py   (PySAT part needs the shared venv python)
"""
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SMS = os.path.dirname(HERE)
CONV = os.path.join(SMS, "stageb_convert.py")
OBS = os.path.join(SMS, "evac", "obs")
BASE = os.path.join(HERE, "L_13_55.cnf")
ENV = dict(os.environ,
           PYTHONPATH=os.path.join(SMS, "upstream-v1.0.0"),
           SMS_SRC=os.path.join(SMS, "upstream-v1.0.0"))
NVARS, NVERT = 77738, 68


def cf(u, v):
    """closed form only -- the independent retranslator's whole knowledge"""
    if u > v:
        u, v = v, u
    return 67 * u - u * (u - 1) // 2 + (v - u)


def run_conv(sb, added, base, out, extra=None, manifest=None, extra_args=()):
    cmd = [sys.executable, CONV, "--sb", sb, "--added", added, "--base", base,
           "--out", out]
    if extra:
        cmd += ["--extra-out", extra]
    if manifest:
        cmd += ["--manifest", manifest]
    cmd += list(extra_args)
    r = subprocess.run(cmd, env=ENV, capture_output=True, text=True)
    if r.returncode != 0:
        print(r.stdout)
        print(r.stderr)
        raise SystemExit(f"converter failed rc={r.returncode}")
    return r.stdout


def check(name, cond, detail=""):
    print(f"  [{'OK' if cond else 'FAIL'}] {name} {detail}")
    if not cond:
        raise SystemExit(f"selftest FAILED at {name}")


def t1():
    print("T1 synthetic")
    ident = " ".join(map(str, range(NVERT)))
    rev = " ".join(map(str, reversed(range(NVERT))))
    sb = os.path.join(HERE, "t1_sb.txt")
    with open(sb, "w") as fh:
        fh.write(f"-(0,1) (66,67) ; {ident}\n")
        fh.write(f"(0,67) -(1,2) (12,13) ; {rev}\n")
        fh.write(f"(5,6) ; {ident}\n")
    added = os.path.join(HERE, "t1_added.txt")
    with open(added, "w") as fh:
        fh.write("-5 12 0\n7 0\n")
    base = os.path.join(HERE, "t1_base.cnf")
    with open(base, "w") as fh:
        fh.write(f"p cnf {NVARS} 2\n1 0\n-2 3 0\n")
    extra = os.path.join(HERE, "t1_extra.cnf")
    out = os.path.join(HERE, "t1_combined.cnf")
    run_conv(sb, added, base, out, extra=extra,
             extra_args=["--dump-map", os.path.join(HERE, "var_map_13_55.json")])
    got = open(extra).read().splitlines()
    check("sb translations", got == ["-1 2278 0", "67 -68 739 0", "326 0"], str(got))
    lines = open(out).read().splitlines()
    check("combined header", lines[2] == f"p cnf {NVARS} 7", lines[2])
    check("combined body", lines[3:] == ["1 0", "-2 3 0", "-1 2278 0",
                                         "67 -68 739 0", "326 0", "-5 12 0", "7 0"],
          str(lines[3:]))


def t3_map_roundtrip():
    print("T3 map dump/load round trip")
    mapf = os.path.join(HERE, "var_map_13_55.json")
    out2 = os.path.join(HERE, "t1_combined_map.cnf")
    run_conv(os.path.join(HERE, "t1_sb.txt"), os.path.join(HERE, "t1_added.txt"),
             os.path.join(HERE, "t1_base.cnf"), out2,
             extra_args=["--map", mapf])
    a = open(os.path.join(HERE, "t1_combined.cnf"), "rb").read()
    b = open(out2, "rb").read()
    check("map-loaded output identical", a == b)


def t2():
    print("T2 observation archive end-to-end")
    sb = os.path.join(OBS, "sb_13_55.txt")
    added = os.path.join(OBS, "added_13_55.txt")
    extra = os.path.join(HERE, "obs_extra.cnf")
    out = os.path.join(HERE, "obs_combined.cnf")
    man = os.path.join(HERE, "obs_manifest.json")
    run_conv(sb, added, BASE, out, extra=extra, manifest=man,
             extra_args=["--dump-map", os.path.join(HERE, "var_map_13_55.json")])
    m = json.load(open(man))
    n_sb_lines = sum(1 for line in open(sb) if line.strip())
    # the obs writer was pkill'ed mid-line: exactly one truncated tail line
    check("sb truncated tail dropped == 1",
          m["inputs"]["sb"]["truncated_tail_dropped"] == 1)
    check("sb clause count == sb lines - 1",
          m["inputs"]["sb"]["clauses"] == n_sb_lines - 1,
          f'{m["inputs"]["sb"]["clauses"]} vs {n_sb_lines}')
    check("perms all valid", m["inputs"]["sb"]["perms_ok"] == n_sb_lines - 1)
    # independent count of the added file's truncated tail literals
    toks = open(added).read().split()
    tail_lits = len(toks) - 1 - max(i for i, t in enumerate(toks) if t == "0")
    check("added truncated tail literals",
          m["inputs"]["added"]["dropped_tail_literals"] == tail_lits,
          f'{m["inputs"]["added"]["dropped_tail_literals"]} vs {tail_lits}')
    check("sb max var <= 2278", m["inputs"]["sb"]["max_var"] <= 2278,
          str(m["inputs"]["sb"]["max_var"]))
    check("base clauses", m["inputs"]["base"]["clauses"] == 399130)
    tot = 399130 + m["inputs"]["sb"]["clauses"] + m["inputs"]["added"]["clauses"]
    check("total clauses", m["output"]["clauses"] == tot, str(tot))

    # (a) independent retranslation of a sample: first 5000 + last 100 lines
    import re
    pair_re = re.compile(r"([+-]?)\((\d+)\s*,\s*(\d+)\)")
    sb_lines = [line.strip() for line in open(sb) if line.strip()]
    extra_lines = open(extra).read().splitlines()
    check("extra line count", len(extra_lines) == len(sb_lines) - 1)
    idx = list(range(5000)) + list(range(len(extra_lines) - 100, len(extra_lines)))
    bad = 0
    for i in idx:
        clause_part = sb_lines[i].split(";")[0]
        expect = []
        for sgn, u, v in pair_re.findall(clause_part):
            var = cf(int(u), int(v))
            expect.append(-var if sgn == "-" else var)
        if extra_lines[i] != " ".join(map(str, expect)) + " 0":
            bad += 1
    check("independent retranslation sample (5100 lines)", bad == 0, f"bad={bad}")

    # (b) PySAT parse of the combined file (independent parser)
    try:
        from pysat.formula import CNF
        f = CNF(from_file=out)
        check("PySAT parses combined", f.nv == NVARS and len(f.clauses) == tot,
              f"nv={f.nv} clauses={len(f.clauses)}")
        f2 = CNF(from_file=extra)
        check("PySAT parses extra", len(f2.clauses) == n_sb_lines - 1)
    except ImportError:
        print("  [SKIP] PySAT not importable under this python; rerun with shared venv python")


def main():
    t1()
    t3_map_roundtrip()
    t2()
    print("SELFTEST ALL OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
