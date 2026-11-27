#!/usr/bin/env python3
"""
题二 · 等关联族 p_ij = (1 + t*(-1)^{i+j})/4 的高精度数值路标 (本轮: 进展-03)

内容 (全部是数值路标, 不是证明):
  A. mpmath 50 位: 单副本闭式 E1(t) = h2((1+sqrt(1-t^2))/2) 与典范两副本谱
     {lam+^2, lam+*lam-, lam+*lam-, lam-^2} 的熵 (= 2*E1), 在代数点 t 上取值。
     单副本闭式依赖 NBK26 定理 1 (未评审预印本), 见 命题与现状.md。
  B. 两副本一般酉 U(16) 优化 (第一期只做了实正交 O(16)): U = expm(K),
     K 反厄米 (256 实参数), L-BFGS 数值梯度多重启。所得熵是 E_P(rho^{⊗2}) 的
     合法上界; gap = 2*E1 - best。若 gap 不显著为正, 即无反例迹象。
  C. Renyi alpha 扫描: 符号翻转 ansatz 在 alpha in {0.5,0.9,0.99,0.999,1} 的
     S_alpha gap, 记录 NBK 的 alpha<1 机制在本族上随 alpha->1 的关闭情况
     (注意: NBK 的 alpha<1 见证族不是本族, 此扫描仅作机制文档)。

用法: python3 scan_family.py
依赖: numpy, scipy, mpmath (系统 python3)。
输出: family_scan.json + 标准输出。
"""

import json
import time

import numpy as np
from scipy.linalg import expm
from scipy.optimize import minimize
import mpmath as mp

mp.mp.dps = 50

# ----------------------------------------------------------------------------
# A. 高精度闭式值
# ----------------------------------------------------------------------------

def h2_mp(x):
    """二元熵 (比特), mpmath 高精度。"""
    if x == 0 or x == 1:
        return mp.mpf(0)
    return -x * mp.log(x, 2) - (1 - x) * mp.log(1 - x, 2)


def exact_values(t_str):
    """t 以字符串给入以保精度。返回 dict (字符串形式的 50 位数值)。"""
    t = mp.mpf(t_str)
    s = mp.sqrt(1 - t * t)
    lam_p = (1 + s) / 2
    lam_m = (1 - s) / 2
    e1 = h2_mp(lam_p)
    spec2 = [lam_p ** 2, lam_p * lam_m, lam_p * lam_m, lam_m ** 2]
    s2 = -sum(l * mp.log(l, 2) for l in spec2 if l > 0)
    return {
        "t": t_str,
        "s = sqrt(1-t^2)": mp.nstr(s, 40),
        "lambda+": mp.nstr(lam_p, 40),
        "lambda-": mp.nstr(lam_m, 40),
        "E1(t) = h2(lambda+)": mp.nstr(e1, 40),
        "2*E1(t)": mp.nstr(2 * e1, 40),
        "canonical two-copy spectrum": [mp.nstr(x, 25) for x in spec2],
        "S(canonical two-copy spectrum)": mp.nstr(s2, 40),
        "check S(spec) - 2*E1": mp.nstr(s2 - 2 * e1, 5),
    }


# ----------------------------------------------------------------------------
# B. 一般酉 U(16) 两副本优化 (复数安全版)
# ----------------------------------------------------------------------------

def fam_corr(t):
    return np.array([[(1 + t), (1 - t)], [(1 - t), (1 + t)]]) / 4.0


def two_copy_P(p):
    P = np.zeros((4, 4))
    for i1 in range(2):
        for i2 in range(2):
            for j1 in range(2):
                for j2 in range(2):
                    P[2 * i1 + i2, 2 * j1 + j2] = p[i1, j1] * p[i2, j2]
    return P


def canonical_tensor(P):
    da, db = P.shape
    T = np.zeros((da, db, da, db), dtype=complex)
    ia, ib = np.arange(da), np.arange(db)
    T[ia[:, None], ib[None, :], ia[:, None], ib[None, :]] = np.sqrt(P)
    return T.reshape(da, db, da * db)


def entropy_bits_from_evals(evals):
    ev = np.clip(np.real(evals), 0.0, None)
    ev = ev[ev > 1e-14]
    return float(-np.sum(ev * np.log2(ev)))


def entropy_with_Uc(P, U):
    """复数酉版本: |Psi> = sum sqrt(P_ab) |a>|b> (U|ab>); 返回 S(rho_AA')。"""
    da, db = P.shape
    T = canonical_tensor(P) @ U.T            # (a, b, m), m = 新 A'B' 合并指标
    M = T.reshape(da, db, da, db).transpose(0, 2, 1, 3).reshape(da * da, db * db)
    rho = M @ M.conj().T
    return entropy_bits_from_evals(np.linalg.eigvalsh(rho))


def _antiherm_from_params(x, d):
    """x: 实参数 (d^2 个) -> 反厄米 K = X + iY, X 反对称实, Y 对称实。"""
    n_asym = d * (d - 1) // 2
    x_asym = x[:n_asym]
    rest = x[n_asym:]
    n_sym = d * (d + 1) // 2
    x_sym = rest[:n_sym]
    X = np.zeros((d, d))
    iu = np.triu_indices(d, 1)
    X[iu] = x_asym
    X[(iu[1], iu[0])] = -x_asym
    Y = np.zeros((d, d))
    it = np.triu_indices(d)
    Y[it] = x_sym
    Y[(it[1], it[0])] = x_sym
    return X + 1j * Y


def opt_unitary(P, restarts, maxiter, rng, seed_mats=()):
    """在 U(d) 上随机重启 + L-BFGS 压低纯化熵。返回 (best_S, best_U)。"""
    da, db = P.shape
    d = da * db
    npar = d * d

    def fun(x):
        U = expm(_antiherm_from_params(x, d))
        return entropy_with_Uc(P, U)

    best_S, best_U = np.inf, np.eye(d, dtype=complex)
    starts = [np.zeros(npar)]
    for _ in range(restarts):
        starts.append(rng.normal(scale=0.5, size=npar))
    for x0 in starts:
        r = minimize(fun, x0, method="L-BFGS-B",
                     options={"maxiter": maxiter, "ftol": 1e-13, "gtol": 1e-10})
        if r.fun < best_S:
            best_S = float(r.fun)
            best_U = expm(_antiherm_from_params(r.x, d))
    for U0 in seed_mats:
        s = entropy_with_Uc(P, U0)
        if s < best_S:
            best_S, best_U = s, U0
    return best_S, best_U


def exact_e1_float(t):
    s = np.sqrt(1 - t * t)
    lam = (1 + s) / 2
    return float(-lam * np.log2(lam) - (1 - lam) * np.log2(1 - lam))


# ----------------------------------------------------------------------------
# C. Renyi alpha 符号翻转扫描
# ----------------------------------------------------------------------------

def renyi_entropy(evals, alpha):
    ev = np.clip(np.real(evals), 0.0, None)
    ev = ev[ev > 1e-15]
    if abs(alpha - 1.0) < 1e-12:
        return float(-np.sum(ev * np.log2(ev)))
    return float(np.log2(np.sum(ev ** alpha)) / (1.0 - alpha))


def entropy_alpha_with_signs(P, signs, alpha):
    da, db = P.shape
    U = np.diag(signs.astype(float)).astype(complex)
    T = canonical_tensor(P) @ U.T
    M = T.reshape(da, db, da, db).transpose(0, 2, 1, 3).reshape(da * da, db * db)
    rho = M @ M.conj().T
    return renyi_entropy(np.linalg.eigvalsh(rho), alpha)


def sign_flip_search_alpha(P, alpha, rng, n_random=3000):
    da, db = P.shape
    d = da * db

    def S_of(sgn):
        return entropy_alpha_with_signs(P, sgn, alpha)

    best_signs = np.ones(d, dtype=int)
    best_S = S_of(best_signs)
    improved = True
    while improved:
        improved = False
        for k in range(d):
            s = best_signs.copy(); s[k] *= -1
            v = S_of(s)
            if v < best_S - 1e-13:
                best_S, best_signs = v, s
                improved = True
    for _ in range(n_random):
        s = rng.choice([-1, 1], size=d)
        v = S_of(s)
        if v < best_S:
            best_S, best_signs = v, s
    return best_S, best_signs


# ----------------------------------------------------------------------------
# 主流程
# ----------------------------------------------------------------------------

def main():
    rng = np.random.default_rng(20261128)
    t_start = time.time()
    out = {}

    print("=" * 78)
    print("A. mpmath 50 位闭式值 (单副本依赖 NBK26 定理 1; 两副本典范值是上界)")
    print("=" * 78)
    exact = {}
    for t_str in ["3/5", "5/13", "7/25", "20/29", "12/13", "1/2", "9/10", "99/100"]:
        t = mp.mpf(t_str) if "/" in t_str else mp.mpf(t_str)
        if "/" in t_str:
            num, den = t_str.split("/")
            t = mp.mpf(num) / mp.mpf(den)
        ev = exact_values(mp.nstr(t, 30))
        exact[t_str] = ev
        print(f"  t={t_str:>7}: E1 = {ev['E1(t) = h2(lambda+)'][:22]}...  "
              f"2E1 = {ev['2*E1(t)'][:22]}...  谱检差 = {ev['check S(spec) - 2*E1']}")
    out["exact_values_mpmath50"] = exact

    print()
    print("=" * 78)
    print("B. 两副本一般酉 U(16) 优化 (上界搜索; gap = 2E1 - best, 正且显著才是迹象)")
    print("=" * 78)
    unitary = {}
    for t, restarts, maxiter in [(0.6, 4, 120), (0.5, 4, 120), (0.9, 3, 120)]:
        P2 = two_copy_P(fam_corr(t))
        e1 = exact_e1_float(t)
        canon = entropy_with_Uc(P2, np.eye(16, dtype=complex))
        best, _U = opt_unitary(P2, restarts=restarts, maxiter=maxiter, rng=rng)
        gap = 2 * e1 - best
        unitary[str(t)] = {"E1": e1, "two_copy_canonical": canon,
                           "two_copy_unitary_best": best, "gap": gap}
        print(f"  t={t}: E1={e1:.12f}  典范={canon:.12f}  U(16)最优={best:.12f}  "
              f"gap={gap:+.3e}")
    out["unitary_U16_search"] = unitary

    print()
    print("=" * 78)
    print("C. Renyi alpha 符号翻转扫描 (机制文档; NBK 见证族与本族不同, 不作结论)")
    print("=" * 78)
    alpha_scan = {}
    for t in [0.5, 0.9]:
        P2 = two_copy_P(fam_corr(t))
        row = {}
        for alpha in [0.5, 0.9, 0.99, 0.999, 1.0]:
            canon_a = entropy_alpha_with_signs(P2, np.ones(16, dtype=int), alpha)
            best_a, _sgn = sign_flip_search_alpha(P2, alpha, rng, n_random=1500)
            row[str(alpha)] = {"canonical_S_alpha": canon_a,
                               "signflip_best_S_alpha": best_a,
                               "gap_alpha": canon_a - best_a}
            print(f"  t={t} alpha={alpha:<6}: 典范 S_a={canon_a:.10f}  "
                  f"翻转最优={best_a:.10f}  gap={canon_a - best_a:+.3e}")
        alpha_scan[str(t)] = row
    out["renyi_signflip_scan"] = alpha_scan

    out["elapsed_s"] = time.time() - t_start
    with open("family_scan.json", "w") as f:
        json.dump(out, f, indent=2, ensure_ascii=False)
    print(f"\n结果写入 family_scan.json; 总耗时 {out['elapsed_s']:.1f}s")


if __name__ == "__main__":
    main()
