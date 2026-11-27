#!/usr/bin/env python3
"""
题二 · 纯化数据松弛诊断 (进展-03)

背景 (见 进展-03.md 的推导):
  经典态 rho_P (分布 P, A 维数 dA, B 维数 dB) 的任一纯化可写为
      |Psi> = sum_{a,b} sqrt(P_ab) |a>_A |b>_B |psi_ab>_{A'B'},
  {|psi_ab>} 是 A'B' 中的标准正交系。定义环境 Gram 数据 (算子值矩阵, 作用在 A' 上)
      X_{(a,b),(a',b')} = Tr_{B'} |psi_ab><psi_{a'b'}|。
  则 rho_AA' 仅由 X 决定:
      rho_AA'[(a,al),(a',al')] = sum_b sqrt(P_ab P_a'b) * X_{(a,b),al; (a',b),al'}。
  真实数据必满足松弛条件 (R):
      (i)  X 作为 (C^{dA*dB} ⊗ A') 上的块矩阵半正定;
      (ii) Tr X_{(a,b),(a',b')} = delta_{aa'} delta_{bb'}。
  (R) 是真实可行集的凸松弛 (是否完备是开的 — B' 侧可实现性未纳入)。
  本脚本在 (R) 上最小化 S(rho_AA'(X)):
    - 若最小值 (在数值精度内) = 典范值, 则 (R) 对本族紧, 证明可望只用 (R);
    - 若显著更低, 则 (R) 松, 缺失的承重约束被定位为 B' 侧可实现性。
  本脚本输出是数值诊断, 不是证明。

方法: X = R R^dagger 参数化 (自动半正定), 约束 (ii) 用罚函数 (mu 递增),
  解析梯度 (已用有限差分自检), 最后用交替投影 (PSD 锥 <-> 约束仿射集)
  把最优点抛光到严格可行点并在该点重算熵。

用法: python3 relax.py
依赖: numpy, scipy。
输出: relax_results.json + 标准输出。
"""

import json
import time

import numpy as np
from scipy.optimize import minimize

LN2 = np.log(2.0)
EPS = 1e-12


# ----------------------------------------------------------------------------
# 态族与权重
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


def exact_e1(t):
    s = np.sqrt(1 - t * t)
    lam = (1 + s) / 2
    return float(-lam * np.log2(lam) - (1 - lam) * np.log2(1 - lam))


# ----------------------------------------------------------------------------
# 松弛问题: 给定 P (dA x dB) 与 A' 维数 dAp, 在 (R) 上最小化 S(rho_AA')
# ----------------------------------------------------------------------------

class RelaxProblem:
    def __init__(self, P, dAp):
        self.P = P
        self.dA, self.dB = P.shape
        self.dAp = dAp
        self.n = self.dA * self.dB * dAp          # X 的边长
        self.m = self.dA * self.dAp               # rho_AA' 的边长
        # W[b, a, a'] = sqrt(P_ab * P_a'b)
        self.W = np.sqrt(P[:, :, None] * P.T[None, :, :]).transpose(1, 0, 2)
        # self.W axes: (b, a, a')  -- 检查: P[:, :, None] 是 (a, b, 1)? 见下方注释
        # P 形状 (dA, dB): P[a, b]。P[:, :, None]: (a, b, 1); P.T[None]: (1, b, a)
        # 乘积 (a, b, a'); transpose(1,0,2) -> (b, a, a') ✓

    # -- X 的表示: 复矩阵 (n, n), 按 (a, b, al) 展平, 顺序 a*dB*dAp + b*dAp + al
    def X_to_6(self, X):
        dA, dB, dAp = self.dA, self.dB, self.dAp
        return X.reshape(dA, dB, dAp, dA, dB, dAp)

    def rho_of_X(self, X):
        X6 = self.X_to_6(X)
        # rho[a, al, a', al'] = sum_b W[b,a,a'] X6[a,b,al,a',b,al']
        rho4 = np.einsum('bac,abicbj->aicj', self.W, X6)
        return rho4.reshape(self.m, self.m)

    def Astar(self, Y):
        """伴随映射: Y (m x m) -> GX (n x n), 使 Tr(GX dX) = Tr(Y d rho)。"""
        dA, dB, dAp = self.dA, self.dB, self.dAp
        Y4 = Y.reshape(dA, dAp, dA, dAp)
        Z = np.einsum('bac,aicj->abicj', self.W, Y4)     # (a,b,al,a',al')
        GX6 = np.zeros((dA, dB, dAp, dA, dB, dAp), dtype=complex)
        for b in range(dB):
            GX6[:, b, :, :, b, :] = Z[:, b, :, :, :]
        return GX6.reshape(self.n, self.n)

    def constraints_g(self, X):
        """g[(a,b),(a',b')] = sum_al X[(a,b),al,(a',b),al] - delta。"""
        X6 = self.X_to_6(X)
        # g[a, b, a', b'] = trace over al of X6[a,b,al, a',b,al]
        X6t = X6.transpose(0, 1, 3, 4, 2, 5)   # (a, b, a', b', al, al')
        g = np.trace(X6t, axis1=4, axis2=5)    # (a, b, a', b')
        g = g.reshape(self.dA * self.dB, self.dA * self.dB)
        g = g - np.eye(self.dA * self.dB)
        return g

    def entropy_and_grad(self, X):
        """返回 (S, G) 使 dS = Tr(G dX) (G 厄米)。"""
        rho = self.rho_of_X(X)
        rho = (rho + rho.conj().T) / 2
        evals, V = np.linalg.eigh(rho)
        lam = np.clip(evals, EPS, None)
        S = float(-np.sum(evals * np.log2(lam)))
        logrho = (V * np.log2(lam)) @ V.conj().T
        GY = -(logrho + (1.0 / LN2) * np.eye(self.m))
        G = self.Astar(GY)
        return S, (G + G.conj().T) / 2

    def penalty_and_grad(self, X, mu):
        """P = mu * sum |g|^2; 返回 (P, G), dP = Tr(G dX)。"""
        g = self.constraints_g(X)
        P = mu * float(np.sum(np.abs(g) ** 2))
        dA, dB, dAp = self.dA, self.dB, self.dAp
        GP6 = np.zeros((dA, dB, dAp, dA, dB, dAp), dtype=complex)
        gg = g.reshape(dA, dB, dA, dB)
        for a in range(dA):
            for b in range(dB):
                for ap in range(dA):
                    for bp in range(dB):
                        # G_P 的 (α,β) 块 = mu * g_{αβ} * I, (β,α) 块 = mu * conj(g_{αβ}) * I
                        # (由 dP = Tr(G_P dX) 与 dg_{αβ} = sum_i dX_{(α,i),(β,i)} 推导;
                        #  循环遍历全部有序对后 (α,β) 块总计 2*mu*g_{αβ}*I, 与直接求导一致)
                        GP6[a, b, :, ap, bp, :] += mu * gg[a, b, ap, bp] * np.eye(dAp)
                        GP6[ap, bp, :, a, b, :] += mu * np.conj(gg[a, b, ap, bp]) * np.eye(dAp)
        G = GP6.reshape(self.n, self.n)
        return P, (G + G.conj().T) / 2


def pack(R):
    return np.concatenate([R.real.ravel(), R.imag.ravel()])


def unpack(x, n):
    R = x[:n * n].reshape(n, n) + 1j * x[n * n:].reshape(n, n)
    return R


def objective_factory(prob, mu):
    def fg(x):
        R = unpack(x, prob.n)
        X = R @ R.conj().T
        S, GS = prob.entropy_and_grad(X)
        P, GP = prob.penalty_and_grad(X, mu)
        G = GS + GP
        GR = G @ R
        grad = np.concatenate([2 * GR.real.ravel(), 2 * GR.imag.ravel()])
        return S + P, grad
    return fg


def canonical_X(prob):
    """典范纯化的数据: X_{(a,b),(a',b')} = delta_{bb'} |a><a'|_{A'}, 需 dAp >= dA。"""
    dA, dB, dAp = prob.dA, prob.dB, prob.dAp
    X6 = np.zeros((dA, dB, dAp, dA, dB, dAp), dtype=complex)
    for a in range(dA):
        for ap in range(dA):
            for b in range(dB):
                X6[a, b, a, ap, b, ap] = 1.0
    return X6.reshape(prob.n, prob.n)


def sqrt_factor(X):
    X = (X + X.conj().T) / 2
    evals, V = np.linalg.eigh(X)
    evals = np.clip(evals, 0, None)
    return (V * np.sqrt(evals)) @ V.conj().T


def polish_feasible(prob, X, iters=300):
    """交替投影: PSD 锥 <-> 约束仿射集 {g = 0}, 返回抛光后的 X 与最终违例。"""
    dA, dB, dAp = prob.dA, prob.dB, prob.dAp
    X = (X + X.conj().T) / 2
    for _ in range(iters):
        # 投影到仿射集: X <- X - Astar-like 校正。约束是 Tr E_{αβ} X = delta,
        # 校正量取 sum_{αβ} c_{αβ} E_{αβ} + h.c. 的最小二乘解。
        g = prob.constraints_g(X)
        # 校正: 找厄米 D 使 constraints_g(X - D) = 0 且 D 形如 sum y_{αβ} E_{αβ}+h.c.
        # E 校正对 g 的作用: (L y)_{αβ} = dAp * (y_{αβ} + conj(y_{βα})) /1 ... 直接数值:
        # 用 g 本身构造: D 的 (α,β) 块 = (g_{αβ}/(2*dAp)) * I 会使新 g'_{αβ} = g - g/2 - conj(g_{βα})/2
        # 对厄米 g (g_{βα}=conj(g_{αβ})) 给出 g' = 0 的 (α,β) 分量当 α≠β 需联立;
        # 简单稳健做法: 迭代校正 D_{αβ} = g_{αβ} * I / (2 dAp), 重复若干次内层迭代。
        for _ in range(60):
            g = prob.constraints_g(X)
            if np.max(np.abs(g)) < 1e-13:
                break
            gg = g.reshape(dA, dB, dA, dB)
            D6 = np.zeros((dA, dB, dAp, dA, dB, dAp), dtype=complex)
            for a in range(dA):
                for b in range(dB):
                    for ap in range(dA):
                        for bp in range(dB):
                            D6[a, b, :, ap, bp, :] += gg[a, b, ap, bp] * np.eye(dAp) / (2 * dAp)
                            D6[ap, bp, :, a, b, :] += np.conj(gg[a, b, ap, bp]) * np.eye(dAp) / (2 * dAp)
            X = X - D6.reshape(prob.n, prob.n)
            X = (X + X.conj().T) / 2
        # 投影到 PSD 锥
        evals, V = np.linalg.eigh(X)
        evals = np.clip(evals, 0, None)
        X = (V * evals) @ V.conj().T
    return X


def run_case(P, dAp, target, label, rng, restarts=2):
    prob = RelaxProblem(P, dAp)
    Xc = canonical_X(prob)
    Sc, _ = prob.entropy_and_grad(Xc)
    gc = np.max(np.abs(prob.constraints_g(Xc)))
    print(f"  [{label}] 典范点: S = {Sc:.12f} (目标 {target:.12f}), 约束违例 {gc:.2e}")
    fg_small = objective_factory(prob, mu=200.0)
    # 梯度自检 (小扰动有限差分)
    R0 = sqrt_factor(Xc) + 0.01 * (rng.normal(size=(prob.n, prob.n))
                                   + 1j * rng.normal(size=(prob.n, prob.n)))
    x0 = pack(R0)
    f0, gr = fg_small(x0)
    idx = rng.integers(0, len(x0), size=6)
    maxerr = 0.0
    for i in idx:
        xp = x0.copy(); xp[i] += 1e-6
        xm = x0.copy(); xm[i] -= 1e-6
        fd = (fg_small(xp)[0] - fg_small(xm)[0]) / 2e-6
        maxerr = max(maxerr, abs(fd - gr[i]) / max(1.0, abs(fd)))
    print(f"  [{label}] 梯度自检最大相对误差: {maxerr:.2e}")
    assert maxerr < 1e-4, "梯度自检失败"

    best = None
    starts = [sqrt_factor(Xc)]
    for _ in range(restarts):
        Rr = rng.normal(size=(prob.n, prob.n)) + 1j * rng.normal(size=(prob.n, prob.n))
        Rr *= np.sqrt(P.size / np.sum(np.abs(Rr) ** 2))   # Tr X = dA*dB
        starts.append(Rr)
    for si, Rs in enumerate(starts):
        x = pack(Rs)
        for mu, iters in [(200.0, 250), (5000.0, 250), (100000.0, 200)]:
            fg = objective_factory(prob, mu=mu)
            r = minimize(fg, x, jac=True, method="L-BFGS-B",
                         options={"maxiter": iters, "ftol": 1e-15, "gtol": 1e-12})
            x = r.x
        R = unpack(x, prob.n)
        X = R @ R.conj().T
        S, _ = prob.entropy_and_grad(X)
        viol = np.max(np.abs(prob.constraints_g(X)))
        print(f"  [{label}] 起点{si}: 罚函数后 S = {S:.10f}, 违例 {viol:.2e}")
        if best is None or S < best[0]:
            best = (S, X, viol)
    S_raw, X_best, viol_raw = best
    Xp = polish_feasible(prob, X_best)
    S_pol, _ = prob.entropy_and_grad(Xp)
    viol_pol = np.max(np.abs(prob.constraints_g(Xp)))
    mineig = float(np.min(np.linalg.eigvalsh((Xp + Xp.conj().T) / 2)))
    print(f"  [{label}] 抛光后: S = {S_pol:.10f}, 违例 {viol_pol:.2e}, "
          f"X 最小特征值 {mineig:.2e}")
    print(f"  [{label}] 结论量: 松弛最优 ≈ {min(S_raw, S_pol):.10f} vs 目标 {target:.10f}, "
          f"差 {min(S_raw, S_pol) - target:+.3e}")
    return {"label": label, "dAp": dAp, "canonical_S": Sc, "target": target,
            "penalty_best_S": S_raw, "penalty_viol": viol_raw,
            "polished_S": S_pol, "polished_viol": viol_pol,
            "polished_min_eig": mineig}


def main():
    rng = np.random.default_rng(20261128)
    t0 = time.time()
    results = []

    print("=" * 78)
    print("单副本松弛 (R1): 目标 = E1(t)  (松弛若紧, 最优应 = E1)")
    print("=" * 78)
    for t in [0.6, 0.5]:
        for dAp in [2, 4]:
            results.append(run_case(fam_corr(t), dAp, exact_e1(t),
                                    f"1copy t={t} dA'={dAp}", rng, restarts=2))

    print()
    print("=" * 78)
    print("两副本松弛 (R): 目标 = 2*E1(t)  (松弛若紧, 最优应 = 2E1)")
    print("=" * 78)
    for t in [0.6, 0.5]:
        results.append(run_case(two_copy_P(fam_corr(t)), 4, 2 * exact_e1(t),
                                f"2copy t={t} dA'=4", rng, restarts=2))

    with open("relax_results.json", "w") as f:
        json.dump({"results": results, "elapsed_s": time.time() - t0},
                  f, indent=2, ensure_ascii=False)
    print(f"\n结果写入 relax_results.json; 总耗时 {time.time() - t0:.1f}s")


if __name__ == "__main__":
    main()
