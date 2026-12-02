/-
# K4V13Route — residual_v13 路由引理的正确形状（里程碑 30）

`K4V13.residual_v13_of_residual_v12` 的 h12 类型是 v11 残差
形状（漏 (ii-d) 1-FC 支，gen_v13.py 抽取缺陷，进展-29 §6
登记在案）：其假设型比 v12 残差少一个析取叶，故该定理按
字面虽真且已证，却不构成「v12 残差覆盖 ⟹ v13 残差覆盖」。
本文件按 M30 授权以新陈述重抽：h12 类型逐字取自
`h2_4_v12` 的 hres（v12 全部支：(i)、(ii-a)、(ii-b)、
(ii-c)、(ii-d)、(odd)、(4b)），结论逐字取自 `h2_4_v13`
的 hres（v13 残差），逐支纯路由注入——(ii-e) 为永假析取
支，路由不需要。旧缺陷定理不删不改（历史记录）。
假设 (ii) 全程未使用。
-/

import LonelyRunner.K4V13

namespace LonelyRunner

/-- **残差覆盖（v12 ⟹ v13，正确形状）**：v12 残差覆盖
蕴含 v13 残差覆盖。h12 的类型含 (ii-d) 在内的 v12 全部
支（与 `K4V13.residual_v13_of_residual_v12` 的 v11 形
假设相区别，见文件头）。各支原样注入，支 (ii) 的
(ii-a)–(ii-d) 原样、奇支注入加深一层。故 `h2_4_v13`
相对 `h2_4_v12` 的收窄不丢任何构型。 -/
theorem residual_v13_of_residual_v12_full
    (h12 : ∀ w : Fin 4 → ℕ, (∀ i, 0 < w i) → StrictMono w →
      Finset.univ.gcd w = 1 →
      K4FailEq (w (anchorIdx4 w)) (w (killerA4 w)) (w (killerB4 w))
        (w (killerC4 w)) →
      (((BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
            ∩ BadF5 (w (anchorIdx4 w)) (w (killerB4 w))).card = 0
          ∧ (BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
              ∩ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))).card = 0
          ∧ (BadF5 (w (anchorIdx4 w)) (w (killerB4 w))
              ∩ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))).card = 0
          ∧ ((w (anchorIdx4 w) = 5 ∨ w (anchorIdx4 w) = 10)
            ∨ ¬ (5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
              ∧ ¬ (¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
            ∨ (w (anchorIdx4 w) / Nat.gcd (w (anchorIdx4 w))
                  ((w (killerA4 w)).gcd ((w (killerB4 w)).gcd
                    (w (killerC4 w)))) = 5
              ∨ w (anchorIdx4 w) / Nat.gcd (w (anchorIdx4 w))
                  ((w (killerA4 w)).gcd ((w (killerB4 w)).gcd
                    (w (killerC4 w)))) = 10)))
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (10 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w)))
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (20 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
            ∧ ¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
            ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
            ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w))
            ∧ 20 ∣ w (anchorIdx4 w))
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (20 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
            ∧ ¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
            ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
            ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w))
            ∧ 5 ∣ w (anchorIdx4 w) ∧ w (anchorIdx4 w) % 4 = 2)
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (10 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
            ∧ ((5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
              ∨ (¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
              ∨ (¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))))
        ∨ (Odd (w (anchorIdx4 w))
            ∧ ¬ (20 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
              - 5 * pairParity5 (w (killerA4 w)) (w (killerB4 w))
                  (w (killerC4 w))
              - 10 * oddPsi5 (w (anchorIdx4 w)) (w (killerA4 w))
                  (w (killerB4 w)) (w (killerC4 w))))
        ∨ ((w (anchorIdx4 w)) / (w (killerA4 w)).gcd (w (anchorIdx4 w)) = 5
          ∧ e5Of (w (anchorIdx4 w)) (w (killerA4 w)) = -5
          ∧ ((¬ 5 ∣ (w (anchorIdx4 w))
                / (w (killerB4 w)).gcd (w (anchorIdx4 w))
              ∧ 5 ∣ (w (anchorIdx4 w))
                  / (w (killerC4 w)).gcd (w (anchorIdx4 w)))
            ∨ (5 ∣ (w (anchorIdx4 w))
                  / (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (anchorIdx4 w))
                    / (w (killerC4 w)).gcd (w (anchorIdx4 w)))))) :
    ∀ w : Fin 4 → ℕ, (∀ i, 0 < w i) → StrictMono w →
      Finset.univ.gcd w = 1 →
      K4FailEq (w (anchorIdx4 w)) (w (killerA4 w)) (w (killerB4 w))
        (w (killerC4 w)) →
      (((BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
            ∩ BadF5 (w (anchorIdx4 w)) (w (killerB4 w))).card = 0
          ∧ (BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
              ∩ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))).card = 0
          ∧ (BadF5 (w (anchorIdx4 w)) (w (killerB4 w))
              ∩ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))).card = 0
          ∧ ((w (anchorIdx4 w) = 5 ∨ w (anchorIdx4 w) = 10)
            ∨ ¬ (5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
              ∧ ¬ (¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
            ∨ (w (anchorIdx4 w) / Nat.gcd (w (anchorIdx4 w))
                  ((w (killerA4 w)).gcd ((w (killerB4 w)).gcd
                    (w (killerC4 w)))) = 5
              ∨ w (anchorIdx4 w) / Nat.gcd (w (anchorIdx4 w))
                  ((w (killerA4 w)).gcd ((w (killerB4 w)).gcd
                    (w (killerC4 w)))) = 10)))
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (10 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w)))
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (20 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
            ∧ ¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
            ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
            ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w))
            ∧ 20 ∣ w (anchorIdx4 w))
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (20 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
            ∧ ¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
            ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
            ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w))
            ∧ 5 ∣ w (anchorIdx4 w) ∧ w (anchorIdx4 w) % 4 = 2)
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (10 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
            ∧ ((5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
              ∨ (¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
              ∨ (¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))))
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (10 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
            ∧ ((5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
              ∨ (5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
              ∨ (¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w))))
            ∧ Nat.gcd (w (killerA4 w)) (Nat.gcd (w (killerB4 w))
                (Nat.gcd (w (killerC4 w)) (w (anchorIdx4 w)))) = 1)
        ∨ (Odd (w (anchorIdx4 w))
            ∧ ¬ (20 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
              - 5 * pairParity5 (w (killerA4 w)) (w (killerB4 w))
                  (w (killerC4 w))
              - 10 * oddPsi5 (w (anchorIdx4 w)) (w (killerA4 w))
                  (w (killerB4 w)) (w (killerC4 w))))
        ∨ ((w (anchorIdx4 w)) / (w (killerA4 w)).gcd (w (anchorIdx4 w)) = 5
          ∧ e5Of (w (anchorIdx4 w)) (w (killerA4 w)) = -5
          ∧ ((¬ 5 ∣ (w (anchorIdx4 w))
                / (w (killerB4 w)).gcd (w (anchorIdx4 w))
              ∧ 5 ∣ (w (anchorIdx4 w))
                  / (w (killerC4 w)).gcd (w (anchorIdx4 w)))
            ∨ (5 ∣ (w (anchorIdx4 w))
                  / (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (anchorIdx4 w))
                    / (w (killerC4 w)).gcd (w (anchorIdx4 w))))) := by
  intro w hpos hmono hgcd hEq
  rcases h12 w hpos hmono hgcd hEq with (h | h | h | h | h | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · exact Or.inr h

end LonelyRunner
