/-
# Lonely Runner — k=4 支 (ii) 的 1-FC 层关闭（里程碑 27）

支 (ii) 在 FC0 层关闭（M25/M26）后，前沿剩 1-FC 与 2-FC 层。
本文件关闭 **1-FC 层**（恰一名杀手 `5 ∣ gcd(v, W)`、另两名
为 F2 型）：关闭机制不在 (★) 的同余层、也不在截面/影子层，
而在**覆盖层本身**——M20 的机制定理 II（`not_cover_of_one_fc`，
K4Fiber）已证 1-FC 构型在边条件 `0 < v_fc < W` 下根本不可能
覆盖。本文件补上此前缺的组装：

- 置换型 `not_cover_of_one_fc_mid` / `not_cover_of_one_fc_last`
  （FC 杀手居中 / 居末），与 K4Fiber 的原形成三位置齐全；
- **核心层** `not_k4FailEq_of_one_fc`：core 语境（正性、
  不等锚、锚最大性）下 `K4FailEq` 与「恰一 FC」不相容——
  边条件由 `5 ∣ gcd` + 锚最大性 + 不等锚读出（与 K4Disj
  在支 (iii) 的读法同款），覆盖由 `antipodal5_fail_iff`
  自失败方程读出；
- **h2 层** `not_k4FailEq_of_one_fc_h2`：h2 语境（正性、
  严格单调）下同一结论——边条件来源不同：FC 杀手
  （`5 ∣ w k`）的下标必在锚（最大 5 倍下标）之前，
  StrictMono 给出其值 `< W`；其余杀手的锚最大性由
  锚定义 vacuous 或单调性给出（四情形拆分）。

探针（`notes/probe_m27.py`，双跑一致）：人群内 174,832 个
1-FC 构型覆盖 0、纤维机制违例 0；裸普查 W ≤ 60 覆盖 0；
20-影子点只见证约 79% 的漏盖（W=30/50），单独不够——
纤维计数才是关闭机制。假设 (ii) 全程未使用。见进展-27。
-/

import LonelyRunner.K4Fiber
import LonelyRunner.K4Main

namespace LonelyRunner

/-- **1-FC 不可覆盖（FC 杀手居中）**：`not_cover_of_one_fc`
的置换型——FC 杀手为 `v₁` 时同样不可能覆盖。 -/
theorem not_cover_of_one_fc_mid {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (h0 : ¬ 5 ∣ v₀.gcd W) (hfc : 5 ∣ v₁.gcd W) (hv1 : 0 < v₁) (hv1W : v₁ < W)
    (h2 : ¬ 5 ∣ v₂.gcd W) :
    BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ ≠ Finset.range W := by
  intro hcov
  have hcov' : BadF5 W v₁ ∪ BadF5 W v₀ ∪ BadF5 W v₂ = Finset.range W := by
    rw [Finset.union_comm (BadF5 W v₁) (BadF5 W v₀)]
    exact hcov
  exact not_cover_of_one_fc hW h5 hfc hv1 hv1W h0 h2 hcov'

/-- **1-FC 不可覆盖（FC 杀手居末）**：`not_cover_of_one_fc`
的置换型——FC 杀手为 `v₂` 时同样不可能覆盖。 -/
theorem not_cover_of_one_fc_last {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (h0 : ¬ 5 ∣ v₀.gcd W) (h1 : ¬ 5 ∣ v₁.gcd W) (hfc : 5 ∣ v₂.gcd W)
    (hv2 : 0 < v₂) (hv2W : v₂ < W) :
    BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ ≠ Finset.range W := by
  intro hcov
  have hcov' : BadF5 W v₂ ∪ BadF5 W v₀ ∪ BadF5 W v₁ = Finset.range W := by
    rw [Finset.union_right_comm,
      Finset.union_comm (BadF5 W v₂ ∪ BadF5 W v₁) (BadF5 W v₀),
      Finset.union_comm (BadF5 W v₂) (BadF5 W v₁),
      ← Finset.union_assoc]
    exact hcov
  exact not_cover_of_one_fc hW h5 hfc hv2 hv2W h0 h1 hcov'

/-- **支 (ii) 的 1-FC 层关闭（核心层）**：核心语境（正性、
不等锚、锚最大性）下，失败方程与「恰一 FC 杀手」不相容。
机制：`K4FailEq` 经 `antipodal5_fail_iff` 给出覆盖；FC 杀手
的边条件 `0 < v < W` 由正性、`5 ∣ gcd` ⟹ `5 ∣ v`、锚最大性
与不等锚读出；M20 定理 II 及其置换型给出不可覆盖，矛盾。
不需要 `Even W`、不需要 (★)；假设 (ii) 未用。 -/
theorem not_k4FailEq_of_one_fc {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (hv : 0 < v₀ ∧ 0 < v₁ ∧ 0 < v₂)
    (hne : v₀ ≠ W ∧ v₁ ≠ W ∧ v₂ ≠ W)
    (hmax : (5 ∣ v₀ → v₀ ≤ W) ∧ (5 ∣ v₁ → v₁ ≤ W) ∧ (5 ∣ v₂ → v₂ ≤ W))
    (hEq : K4FailEq W v₀ v₁ v₂) :
    ¬ ((5 ∣ v₀.gcd W ∧ ¬ 5 ∣ v₁.gcd W ∧ ¬ 5 ∣ v₂.gcd W)
      ∨ (¬ 5 ∣ v₀.gcd W ∧ 5 ∣ v₁.gcd W ∧ ¬ 5 ∣ v₂.gcd W)
      ∨ (¬ 5 ∣ v₀.gcd W ∧ ¬ 5 ∣ v₁.gcd W ∧ 5 ∣ v₂.gcd W)) := by
  intro hone
  have hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W :=
    (antipodal5_fail_iff hW).mpr hEq
  have h5W : ∀ {v : ℕ}, 5 ∣ v.gcd W → 5 ∣ W := by
    intro v hv
    exact dvd_trans hv (Nat.gcd_dvd_right v W)
  have hlt : ∀ {v : ℕ}, 5 ∣ v.gcd W → v ≠ W → (5 ∣ v → v ≤ W) → v < W := by
    intro v hg hne hmax
    exact lt_of_le_of_ne (hmax (dvd_trans hg (Nat.gcd_dvd_left v W))) hne
  rcases hone with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact not_cover_of_one_fc hW (h5W h0) h0 hv.1
      (hlt h0 hne.1 hmax.1) h1 h2 hcov
  · exact not_cover_of_one_fc_mid hW (h5W h1) h0 h1 hv.2.1
      (hlt h1 hne.2.1 hmax.2.1) h2 hcov
  · exact not_cover_of_one_fc_last hW (h5W h2) h0 h1 h2 hv.2.2
      (hlt h2 hne.2.2 hmax.2.2) hcov

/-- **支 (ii) 的 1-FC 层关闭（h2 层）**：h2 语境（正性、
严格单调）下，锚四元组的失败方程与「恰一 FC 杀手」
不相容。边条件来源与核心层不同：杀手下标 ≠ 锚下标 +
StrictMono 给不等；FC 杀手（`5 ∣ w k`）下标必在锚
（最大 5 倍下标）之前，故其值 `< W`；其余杀手的锚
最大性由锚定义（`5 ∤ w k` 时 vacuous）或单调性给出。
四情形拆分与 `h2_4_outside_gap` 的下标读法同款。 -/
theorem not_k4FailEq_of_one_fc_h2 {w : Fin 4 → ℕ}
    (hpos : ∀ i, 0 < w i) (hmono : StrictMono w)
    (hEq : K4FailEq (w (anchorIdx4 w)) (w (killerA4 w))
      (w (killerB4 w)) (w (killerC4 w))) :
    ¬ ((5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
        ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
        ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
      ∨ (¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
        ∧ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
        ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
      ∨ (¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
        ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
        ∧ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))) := by
  intro hone
  have key : ∀ {a k0 k1 k2 : Fin 4}, anchorIdx4 w = a → killerA4 w = k0 →
      killerB4 w = k1 → killerC4 w = k2 →
      w k0 ≠ w a → w k1 ≠ w a → w k2 ≠ w a →
      (5 ∣ w k0 → w k0 ≤ w a) → (5 ∣ w k1 → w k1 ≤ w a) →
      (5 ∣ w k2 → w k2 ≤ w a) → False := by
    intro a k0 k1 k2 ha hA hB hC hne0 hne1 hne2 hm0 hm1 hm2
    rw [ha, hA, hB, hC] at hEq hone
    exact not_k4FailEq_of_one_fc (hpos a) ⟨hpos k0, hpos k1, hpos k2⟩
      ⟨hne0, hne1, hne2⟩ ⟨hm0, hm1, hm2⟩ hEq hone
  by_cases h3 : (4 + 1) ∣ w 3
  · exact key (by unfold anchorIdx4; rw [if_pos h3])
      (by unfold killerA4; rw [if_pos h3])
      (by unfold killerB4; rw [if_pos h3])
      (by unfold killerC4; rw [if_pos h3])
      (hmono (show (0 : Fin 4) < 3 by decide)).ne
      (hmono (show (1 : Fin 4) < 3 by decide)).ne
      (hmono (show (2 : Fin 4) < 3 by decide)).ne
      (fun _ => le_of_lt (hmono (show (0 : Fin 4) < 3 by decide)))
      (fun _ => le_of_lt (hmono (show (1 : Fin 4) < 3 by decide)))
      (fun _ => le_of_lt (hmono (show (2 : Fin 4) < 3 by decide)))
  · by_cases h2 : (4 + 1) ∣ w 2
    · exact key (by unfold anchorIdx4; rw [if_neg h3, if_pos h2])
        (by unfold killerA4; rw [if_neg h3, if_pos h2])
        (by unfold killerB4; rw [if_neg h3, if_pos h2])
        (by unfold killerC4; rw [if_neg h3, if_pos h2])
        (hmono (show (0 : Fin 4) < 2 by decide)).ne
        (hmono (show (1 : Fin 4) < 2 by decide)).ne
        (hmono (show (2 : Fin 4) < 3 by decide)).ne'
        (fun _ => le_of_lt (hmono (show (0 : Fin 4) < 2 by decide)))
        (fun _ => le_of_lt (hmono (show (1 : Fin 4) < 2 by decide)))
        (fun h => absurd h h3)
    · by_cases h1 : (4 + 1) ∣ w 1
      · exact key (by unfold anchorIdx4; rw [if_neg h3, if_neg h2, if_pos h1])
          (by unfold killerA4; rw [if_neg h3, if_neg h2, if_pos h1])
          (by unfold killerB4; rw [if_neg h3, if_neg h2, if_pos h1])
          (by unfold killerC4; rw [if_neg h3, if_neg h2, if_pos h1])
          (hmono (show (0 : Fin 4) < 1 by decide)).ne
          (hmono (show (1 : Fin 4) < 2 by decide)).ne'
          (hmono (show (1 : Fin 4) < 3 by decide)).ne'
          (fun _ => le_of_lt (hmono (show (0 : Fin 4) < 1 by decide)))
          (fun h => absurd h h2)
          (fun h => absurd h h3)
      · exact key (by unfold anchorIdx4; rw [if_neg h3, if_neg h2, if_neg h1])
          (by unfold killerA4; rw [if_neg h3, if_neg h2, if_neg h1])
          (by unfold killerB4; rw [if_neg h3, if_neg h2, if_neg h1])
          (by unfold killerC4; rw [if_neg h3, if_neg h2, if_neg h1])
          (hmono (show (0 : Fin 4) < 1 by decide)).ne'
          (hmono (show (0 : Fin 4) < 2 by decide)).ne'
          (hmono (show (0 : Fin 4) < 3 by decide)).ne'
          (fun h => absurd h h1)
          (fun h => absurd h h2)
          (fun h => absurd h h3)

end LonelyRunner
