#!/usr/bin/env python3
"""EFL (KPS/SMS) formula size statistics driver -- this line's own tool.

Imports the upstream SMS repo (sms/upstream) as a library ONLY; does not
modify upstream code. Builds the EFL encoding exactly as encodings/efl.py's
__main__ does (same parser + same extra arguments), then reports
#variables / #clauses and optionally writes DIMACS. No solving is done.

Usage:
  PYTHONPATH=<upstream> python3 formula_stats.py --n1 13 --n2 55 \
      [--selectCriticalSubgraph 14] [--dimacs out.cnf] [--extra "<efl args>"]
"""
import argparse
import os
import sys


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n1", type=int, required=True)
    ap.add_argument("--n2", type=int, required=True)
    ap.add_argument("--dimacs", type=str, default=None)
    ap.add_argument("--extra", type=str, default="",
                    help="extra argv forwarded to the efl parser, space separated")
    a = ap.parse_args()

    from pysms.incidince_matrix_builder import getParserIncidence
    # replicate encodings/efl.py __main__ argument set verbatim
    parser = getParserIncidence()
    parser.add_argument("--intersectionMinDegree", type=int)
    parser.add_argument("--intersectionMinDegreeLarge", type=int)
    parser.add_argument("--selectCriticalSubgraph", type=int)
    parser.add_argument("--differentNeighborhood", action="store_true")
    parser.add_argument("--critical", action="store_true")
    parser.add_argument("--hindman", action="store_true")
    parser.add_argument("--maxClosedNeighborhood", type=int)
    parser.add_argument("--neighborhoodMaximal", action="store_true")
    parser.add_argument("--deactivateCovering", action="store_true", default=False)
    parser.add_argument("--vizing", type=int)
    parser.add_argument("--minDegreeAtmost", type=int)

    argv = ["--n1", str(a.n1), "--n2", str(a.n2)] + (a.extra.split() if a.extra else [])
    args = parser.parse_args(argv)

    src = os.environ.get("SMS_SRC", os.path.join(os.path.dirname(os.path.abspath(__file__)), "upstream"))
    sys.path.insert(0, os.path.join(src, "encodings"))
    from efl import EFL
    b = EFL(args.n1, args.n2, staticInitialPartition=args.static_partition)
    b.add_constraints_by_arguments(args)

    nvars = b.nextId - 1
    nclauses = len(b)
    print(f"n1={a.n1} n2={a.n2} extra='{a.extra}' vars={nvars} clauses={nclauses}")
    if a.dimacs:
        with open(a.dimacs, "w") as fh:
            b.print_dimacs(fh)
        print(f"dimacs written: {a.dimacs}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
