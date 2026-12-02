import LonelyRunner.K4V7

/-!
# 里程碑 17 组装：(N,N) 支在 h2 层放电——主定理 v8

v5 的证明曾把 (N,N) 支（深缺陷 ∧ 双同伴非均匀）在 h2 层路由进
v4 第一支（不交 ∧ 锚 ∈ {5, 10}），但 v6、v7 的陈述把该支
（支 (iv) 的 (4a)）原样保留、证明只作恒等路由——(4a) 遂成
组装残余：它仍列在 `h2_4_v7` 的残差假设里，尽管 K4NN 的
核心层结论在 h2 层（全体速度 gcd = 1）下已蕴含它落入第一支。

本文件完成这步组装：

* `nn_common_dvd_gcd`：(N,N) 公共因子 `d` 整除全体速度的
  gcd（下标四构型穷举，自 v5 证明中抽出为独立引理）；
* `h2_nn_discharge`：h2 层 (4a) 构型 ⟹ 第一支构型
  （两两不交 ∧ 锚 ∈ {5, 10}）——K4NN 结论在 h2 层的组装；
* `h2_4_v8`：残差不再含 (4a) 的主定理（支 (iv) 只剩 (4b)
  裸混合支，按口径原样保留）；
* `residual_v8_of_residual_v7`：v7 残差覆盖 ⟹ v8 残差覆盖
  （经 `h2_nn_discharge` 路由 (4a)）——删去 (4a) 不丢任何
  构型的机器核验证据。

组装所用事实逐项来源：全覆盖由 `antipodal5_fail_iff`
（K4Main）从 `K4FailEq` 读出；不交由 `deep_nn_disjoint`
（K4NN，经 `nn_classification`）；尺度关系由
`deep_nn_common_dvd`（K4NN）给出公共因子 `d` 与
`W = 5 * d ∨ W = 10 * d`；伴随结构由 `anchorIdx4` /
`killerA4` / `killerB4` / `killerC4`（K4Main）的定义按
`5 ∣ w 3`、`5 ∣ w 2`、`5 ∣ w 1` 三分支穷举（四构型恰覆盖
`Fin 4` 全体下标）；全体 gcd = 1（h2 层假设）迫使 `d = 1`。
锚点极大性（`anchorIdx4_max`）在本路由中不需要——不交与
尺度两条结论只依赖核心层分类，与锚的极大性无关，如实记录。
假设 (ii) 仍未用（与此前各里程碑一致）。见进展-17。
-/

namespace LonelyRunner

/-- **(N,N) 公共因子整除全体 gcd**：若 `d` 整除锚与三名
杀手处的速度，则 `d` 整除全体速度的 gcd——锚与三名杀手的
下标（`anchorIdx4`/`killerA4`/`killerB4`/`killerC4` 的定义）
在四种构型下恰好是 `Fin 4` 的一个排列（下标穷举）。 -/
theorem nn_common_dvd_gcd (w : Fin 4 → ℕ) {d : ℕ}
    (hdW : d ∣ w (anchorIdx4 w)) (hd0 : d ∣ w (killerA4 w))
    (hd1 : d ∣ w (killerB4 w)) (hd2 : d ∣ w (killerC4 w)) :
    d ∣ Finset.univ.gcd w := by
  apply Finset.dvd_gcd
  intro i _
  by_cases h3 : (4 + 1) ∣ w 3
  · have ha : anchorIdx4 w = 3 := by
      unfold anchorIdx4; rw [if_pos h3]
    have hA : killerA4 w = 0 := by
      unfold killerA4; rw [if_pos h3]
    have hB : killerB4 w = 1 := by
      unfold killerB4; rw [if_pos h3]
    have hC : killerC4 w = 2 := by
      unfold killerC4; rw [if_pos h3]
    rw [ha] at hdW
    rw [hA] at hd0
    rw [hB] at hd1
    rw [hC] at hd2
    fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
    · exact hdW
  · by_cases h2 : (4 + 1) ∣ w 2
    · have ha : anchorIdx4 w = 2 := by
        unfold anchorIdx4; rw [if_neg h3, if_pos h2]
      have hA : killerA4 w = 0 := by
        unfold killerA4; rw [if_neg h3, if_pos h2]
      have hB : killerB4 w = 1 := by
        unfold killerB4; rw [if_neg h3, if_pos h2]
      have hC : killerC4 w = 3 := by
        unfold killerC4; rw [if_neg h3, if_pos h2]
      rw [ha] at hdW
      rw [hA] at hd0
      rw [hB] at hd1
      rw [hC] at hd2
      fin_cases i
      · exact hd0
      · exact hd1
      · exact hdW
      · exact hd2
    · by_cases h1 : (4 + 1) ∣ w 1
      · have ha : anchorIdx4 w = 1 := by
          unfold anchorIdx4; rw [if_neg h3, if_neg h2, if_pos h1]
        have hA : killerA4 w = 0 := by
          unfold killerA4; rw [if_neg h3, if_neg h2, if_pos h1]
        have hB : killerB4 w = 2 := by
          unfold killerB4; rw [if_neg h3, if_neg h2, if_pos h1]
        have hC : killerC4 w = 3 := by
          unfold killerC4; rw [if_neg h3, if_neg h2, if_pos h1]
        rw [ha] at hdW
        rw [hA] at hd0
        rw [hB] at hd1
        rw [hC] at hd2
        fin_cases i
        · exact hd0
        · exact hdW
        · exact hd1
        · exact hd2
      · have ha : anchorIdx4 w = 0 := by
          unfold anchorIdx4; rw [if_neg h3, if_neg h2, if_neg h1]
        have hA : killerA4 w = 1 := by
          unfold killerA4; rw [if_neg h3, if_neg h2, if_neg h1]
        have hB : killerB4 w = 2 := by
          unfold killerB4; rw [if_neg h3, if_neg h2, if_neg h1]
        have hC : killerC4 w = 3 := by
          unfold killerC4; rw [if_neg h3, if_neg h2, if_neg h1]
        rw [ha] at hdW
        rw [hA] at hd0
        rw [hB] at hd1
        rw [hC] at hd2
        fin_cases i
        · exact hdW
        · exact hd0
        · exact hd1
        · exact hd2

/-- **(N,N) 支在 h2 层放电**：深缺陷锚（约化 `W' = 5`、
`e5Of = -5`）+ 双同伴非均匀（`5 ∣ W'ᵢ`）+ 全覆盖
（`K4FailEq`）+ 全体 gcd = 1 ⟹ 三坏集两两不交且锚
`W ∈ {5, 10}`（即主定理残差第一支的构型）。核心层结论
`deep_nn_disjoint` / `deep_nn_common_dvd`（K4NN）在 h2 层
的组装：公共因子被 gcd = 1 压成 1，尺度关系随之定锚。 -/
theorem h2_nn_discharge (w : Fin 4 → ℕ) (hpos : ∀ i, 0 < w i)
    (hgcd : Finset.univ.gcd w = 1)
    (hEq : K4FailEq (w (anchorIdx4 w)) (w (killerA4 w))
      (w (killerB4 w)) (w (killerC4 w)))
    (hWp : (w (anchorIdx4 w))
      / (w (killerA4 w)).gcd (w (anchorIdx4 w)) = 5)
    (he : e5Of (w (anchorIdx4 w)) (w (killerA4 w)) = -5)
    (h5₁ : 5 ∣ (w (anchorIdx4 w))
      / (w (killerB4 w)).gcd (w (anchorIdx4 w)))
    (h5₂ : 5 ∣ (w (anchorIdx4 w))
      / (w (killerC4 w)).gcd (w (anchorIdx4 w))) :
    (BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
        ∩ BadF5 (w (anchorIdx4 w)) (w (killerB4 w))).card = 0
      ∧ (BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
          ∩ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))).card = 0
      ∧ (BadF5 (w (anchorIdx4 w)) (w (killerB4 w))
          ∩ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))).card = 0
      ∧ (w (anchorIdx4 w) = 5 ∨ w (anchorIdx4 w) = 10) := by
  have hW : 0 < w (anchorIdx4 w) := hpos _
  have h5W : 5 ∣ w (anchorIdx4 w) := by
    have h1 : w (anchorIdx4 w)
        = (w (killerA4 w)).gcd (w (anchorIdx4 w))
          * (w (anchorIdx4 w)
            / (w (killerA4 w)).gcd (w (anchorIdx4 w))) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    rw [hWp] at h1
    exact ⟨(w (killerA4 w)).gcd (w (anchorIdx4 w)), by omega⟩
  have hfail : BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
        ∪ BadF5 (w (anchorIdx4 w)) (w (killerB4 w))
        ∪ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))
      = Finset.range (w (anchorIdx4 w)) :=
    (antipodal5_fail_iff hW).mpr hEq
  obtain ⟨h01, h02, h12⟩ :=
    deep_nn_disjoint hW h5W hWp he hfail h5₁ h5₂
  obtain ⟨d, hdW, hd0, hd1, hd2, hWd⟩ :=
    deep_nn_common_dvd hW h5W hWp he hfail h5₁ h5₂
  have hdvd : d ∣ Finset.univ.gcd w :=
    nn_common_dvd_gcd w hdW hd0 hd1 hd2
  rw [hgcd] at hdvd
  have hd1' : d = 1 := Nat.dvd_one.mp hdvd
  have hanchor : w (anchorIdx4 w) = 5 ∨ w (anchorIdx4 w) = 10 := by
    rcases hWd with h | h
    · left
      rw [hd1'] at h
      simpa using h
    · right
      rw [hd1'] at h
      simpa using h
  exact ⟨h01, h02, h12, hanchor⟩

/-- **k=4 主定理（v8，(N,N) 支放电）**：残差 = v7 残差去掉
(4a)（(N,N)）支——该支构型在 h2 层经 `h2_nn_discharge`
必落入第一支（不交 ∧ 锚 ∈ {5, 10}），故不再单列；支 (iv)
只剩 (4b) 裸混合支（已由 `deep_mixed_impossible` 证伪，
按口径原样保留）。残余 (i)(ii)(iii) 与 v7 相同。 -/
theorem h2_4_v8
    (hres : ∀ w : Fin 4 → ℕ, (∀ i, 0 < w i) → StrictMono w →
      Finset.univ.gcd w = 1 →
      K4FailEq (w (anchorIdx4 w)) (w (killerA4 w)) (w (killerB4 w))
        (w (killerC4 w)) →
      (((BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
            ∩ BadF5 (w (anchorIdx4 w)) (w (killerB4 w))).card = 0
          ∧ (BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
              ∩ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))).card = 0
          ∧ (BadF5 (w (anchorIdx4 w)) (w (killerB4 w))
              ∩ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))).card = 0
          ∧ (w (anchorIdx4 w) = 5 ∨ w (anchorIdx4 w) = 10))
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (10 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w)))
        ∨ (Odd (w (anchorIdx4 w))
            ∧ ¬ (10 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
              - 5 * pairParity5 (w (killerA4 w)) (w (killerB4 w))
                  (w (killerC4 w))))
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
    H2_4 := by
  refine h2_4_v7 (fun w hpos hmono hgcd hEq => ?_)
  rcases hres w hpos hmono hgcd hEq with h | h4b
  · exact Or.inl h
  · exact Or.inr (Or.inr h4b)

/-- **残差覆盖等价（(4a) 方向）**：v7 残差覆盖蕴含 v8 残差
覆盖——(4a) 构型经 `h2_nn_discharge` 路由进第一支，其余
各支原样。故 `h2_4_v8` 删去 (4a) 不丢任何构型：任何满足
v7 残差覆盖的失败构型都满足 v8 残差覆盖。 -/
theorem residual_v8_of_residual_v7
    (h7 : ∀ w : Fin 4 → ℕ, (∀ i, 0 < w i) → StrictMono w →
      Finset.univ.gcd w = 1 →
      K4FailEq (w (anchorIdx4 w)) (w (killerA4 w)) (w (killerB4 w))
        (w (killerC4 w)) →
      (((BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
            ∩ BadF5 (w (anchorIdx4 w)) (w (killerB4 w))).card = 0
          ∧ (BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
              ∩ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))).card = 0
          ∧ (BadF5 (w (anchorIdx4 w)) (w (killerB4 w))
              ∩ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))).card = 0
          ∧ (w (anchorIdx4 w) = 5 ∨ w (anchorIdx4 w) = 10))
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (10 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w)))
        ∨ (Odd (w (anchorIdx4 w))
            ∧ ¬ (10 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
              - 5 * pairParity5 (w (killerA4 w)) (w (killerB4 w))
                  (w (killerC4 w))))
      ∨ ((w (anchorIdx4 w)) / (w (killerA4 w)).gcd (w (anchorIdx4 w)) = 5
          ∧ e5Of (w (anchorIdx4 w)) (w (killerA4 w)) = -5
          ∧ 5 ∣ (w (anchorIdx4 w))
              / (w (killerB4 w)).gcd (w (anchorIdx4 w))
          ∧ 5 ∣ (w (anchorIdx4 w))
              / (w (killerC4 w)).gcd (w (anchorIdx4 w)))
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
          ∧ (w (anchorIdx4 w) = 5 ∨ w (anchorIdx4 w) = 10))
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (10 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w)))
        ∨ (Odd (w (anchorIdx4 w))
            ∧ ¬ (10 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
              - 5 * pairParity5 (w (killerA4 w)) (w (killerB4 w))
                  (w (killerC4 w))))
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
  rcases h7 w hpos hmono hgcd hEq with h | h4a | h4b
  · exact Or.inl h
  · exact Or.inl (Or.inl (h2_nn_discharge w hpos hgcd hEq h4a.1
      h4a.2.1 h4a.2.2.1 h4a.2.2.2))
  · exact Or.inr h4b

end LonelyRunner
