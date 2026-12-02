/-
# K4-1b′-(N,N) 形式化：类型分类有限核查 + 解析密度界（里程碑 14）

对应进展-12 §1.2 的 (N,N) 同时性论证。非均匀型
`(W', v')`（`5 ∣ W'`、`gcd(v', W') = 1`）的类密度
`pcnt(c)/W'` 满足：带界（`K4Band.pattern_class_band`）+ B5 闭式
给出统一界 `25·pcnt(c) ≤ 2W' + 24`，故 `W' ≥ 55` 的型密度
`< 141/1375` 侧有弱类互补（小类型逐型核查）、双大时密度和
`< 1/5`；`W' ≤ 50` 的 272 个型（`v'` 取模 `2W'` 的完全代表系）
经内核 `decide` 全量分类：密度必要条件
`∀ c ≠ 2, W'₁W'₂ ≤ 5(W'₂·pcnt₁(c) + W'₁·pcnt₂(c))` 的有序对
恰 72 个（存活名单 `survivingPairs`），且每对都有
`pcnt₁(2) = pcnt₂(2) = 0` 与逐 `c ≠ 2` 密度等号、
`W' ∈ {5, 10}`。不使用 `native_decide`/`ofReduceBool`。
-/

import LonelyRunner.K4Lift

namespace LonelyRunner

/-- `Bpat5` 只依赖 `v' mod 2W'`（剩余同余）。 -/
theorem Bpat5_eq_mod (W' v' : ℕ) :
    Bpat5 W' v' = Bpat5 W' (v' % (2 * W')) := by
  unfold Bpat5
  apply Finset.filter_congr
  intro r _
  have e : ((2 * r + 1) * v') % (2 * W')
      = ((2 * r + 1) * (v' % (2 * W'))) % (2 * W') :=
    (Nat.mod_modEq v' (2 * W')).symm.mul_left (2 * r + 1)
  rw [e]

/-- `pcnt` 只依赖 `v' mod 2W'`。 -/
theorem pcnt_eq_mod (W' v' c : ℕ) :
    pcnt W' v' c = pcnt W' (v' % (2 * W')) c := by
  unfold pcnt
  rw [Bpat5_eq_mod]

/-- 取模后仍互素。 -/
theorem coprime_mod_two_mul {W' v' : ℕ} (h : Nat.Coprime v' W') :
    Nat.Coprime (v' % (2 * W')) W' := by
  have e : Nat.gcd (v' % (2 * W')) W' = Nat.gcd v' W' := by
    rw [Nat.gcd_comm (v' % (2 * W')) W', Nat.gcd_comm v' W',
      Nat.gcd_rec, Nat.mod_mod_of_dvd _ (dvd_mul_left W' 2), ← Nat.gcd_rec]
  show Nat.gcd (v' % (2 * W')) W' = 1
  rw [e]
  exact h

/-- **B5 统一界**：互素时 `5·B5 ≤ 2W' + 4`（由 `bpat5_card_closed`
两支闭式直接读出）。 -/
theorem five_mul_bpat5_card_le {W' v' : ℕ} (hcop : Nat.Coprime v' W') :
    5 * (Bpat5 W' v').card ≤ 2 * W' + 4 := by
  rw [bpat5_card_closed hcop]
  by_cases hev : Even v'
  · rw [if_pos hev]
    omega
  · rw [if_neg hev]
    omega

/-- **类密度统一界**：`5 ∣ W'`、互素时 `25·pcnt(c) ≤ 2W' + 24`
（带界 `pattern_class_band` 与 B5 界合成）。 -/
theorem pcnt_density_bound {W' v' : ℕ} (h5 : 5 ∣ W') (hW' : 0 < W')
    (hcop : Nat.Coprime v' W') {c : ℕ} (hc : c < 5) :
    25 * pcnt W' v' c ≤ 2 * W' + 24 := by
  have hb := pattern_class_band h5 hW' hcop hc
  have hB := five_mul_bpat5_card_le hcop
  omega

/-- 图样类计数向量（五元组形）。 -/
def pcntVec5 (W' v' : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (pcnt W' v' 0, pcnt W' v' 1, pcnt W' v' 2, pcnt W' v' 3, pcnt W' v' 4)

/-- 小非均匀型全表：`W' ∈ {5, 10, …, 50}`、`v' ∈ [0, 2W')`、
`gcd(v', W') = 1`，共 272 个型。 -/
def nTypes : List (ℕ × ℕ) :=
  ((List.range 10).map (fun i => 5 * (i + 1))).flatMap (fun W' =>
    ((List.range (2 * W')).filter (fun v' => Nat.gcd v' W' = 1)).map
      (fun v' => (W', v')))

/-- 型 + 类计数向量数据表。 -/
def nVecData : List (ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ)) :=
  nTypes.map (fun t => (t.1, t.2, pcntVec5 t.1 t.2))

/-- 弱类谓词：类 `0, 1, 3, 4` 中有一类满足
`1375·pcnt(c) < 141·W'`。 -/
def weakB (t : ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  decide (1375 * t.2.2.1 < 141 * t.1)
    || decide (1375 * t.2.2.2.1 < 141 * t.1)
    || decide (1375 * t.2.2.2.2.2.1 < 141 * t.1)
    || decide (1375 * t.2.2.2.2.2.2 < 141 * t.1)

/-- 密度必要条件（Bool）：逐 `c ≠ 2` 类
`W'₁W'₂ ≤ 5(W'₂·pcnt₁(c) + W'₁·pcnt₂(c))`。 -/
def densCondB (t₁ t₂ : ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  decide (t₁.1 * t₂.1 ≤ 5 * (t₂.1 * t₁.2.2.1 + t₁.1 * t₂.2.2.1))
    && decide (t₁.1 * t₂.1 ≤ 5 * (t₂.1 * t₁.2.2.2.1 + t₁.1 * t₂.2.2.2.1))
    && decide (t₁.1 * t₂.1 ≤ 5 * (t₂.1 * t₁.2.2.2.2.2.1 + t₁.1 * t₂.2.2.2.2.2.1))
    && decide (t₁.1 * t₂.1 ≤ 5 * (t₂.1 * t₁.2.2.2.2.2.2 + t₁.1 * t₂.2.2.2.2.2.2))

/-- (N,N) 存活有序对全表（72 对，密度必要条件 + 等号 + 类 2
消失的完整分类；由里程碑 14 探针在修正型约定下算出，
`nVec_class` 以内核 decide 复核其完备性）。 -/
def survivingPairs : List (ℕ × ℕ × ℕ × ℕ) := [
  (5, 1, 5, 3),
  (5, 1, 5, 7),
  (5, 3, 5, 1),
  (5, 3, 5, 9),
  (5, 7, 5, 1),
  (5, 7, 5, 9),
  (5, 9, 5, 3),
  (5, 9, 5, 7),
  (10, 1, 10, 1),
  (10, 1, 10, 3),
  (10, 1, 10, 7),
  (10, 1, 10, 9),
  (10, 1, 10, 11),
  (10, 1, 10, 13),
  (10, 1, 10, 17),
  (10, 1, 10, 19),
  (10, 3, 10, 1),
  (10, 3, 10, 3),
  (10, 3, 10, 7),
  (10, 3, 10, 9),
  (10, 3, 10, 11),
  (10, 3, 10, 13),
  (10, 3, 10, 17),
  (10, 3, 10, 19),
  (10, 7, 10, 1),
  (10, 7, 10, 3),
  (10, 7, 10, 7),
  (10, 7, 10, 9),
  (10, 7, 10, 11),
  (10, 7, 10, 13),
  (10, 7, 10, 17),
  (10, 7, 10, 19),
  (10, 9, 10, 1),
  (10, 9, 10, 3),
  (10, 9, 10, 7),
  (10, 9, 10, 9),
  (10, 9, 10, 11),
  (10, 9, 10, 13),
  (10, 9, 10, 17),
  (10, 9, 10, 19),
  (10, 11, 10, 1),
  (10, 11, 10, 3),
  (10, 11, 10, 7),
  (10, 11, 10, 9),
  (10, 11, 10, 11),
  (10, 11, 10, 13),
  (10, 11, 10, 17),
  (10, 11, 10, 19),
  (10, 13, 10, 1),
  (10, 13, 10, 3),
  (10, 13, 10, 7),
  (10, 13, 10, 9),
  (10, 13, 10, 11),
  (10, 13, 10, 13),
  (10, 13, 10, 17),
  (10, 13, 10, 19),
  (10, 17, 10, 1),
  (10, 17, 10, 3),
  (10, 17, 10, 7),
  (10, 17, 10, 9),
  (10, 17, 10, 11),
  (10, 17, 10, 13),
  (10, 17, 10, 17),
  (10, 17, 10, 19),
  (10, 19, 10, 1),
  (10, 19, 10, 3),
  (10, 19, 10, 7),
  (10, 19, 10, 9),
  (10, 19, 10, 11),
  (10, 19, 10, 13),
  (10, 19, 10, 17),
  (10, 19, 10, 19)
]

/-- 存活对结论（Bool）：类 2 双消失、逐 `c ≠ 2` 密度等号、
`W' ∈ {5, 10}`、且对子在存活名单内。 -/
def pairOkB (t₁ t₂ : ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  decide (t₁.2.2.2.2.1 = 0) && decide (t₂.2.2.2.2.1 = 0)
    && decide (5 * (t₂.1 * t₁.2.2.1 + t₁.1 * t₂.2.2.1) = t₁.1 * t₂.1)
    && decide (5 * (t₂.1 * t₁.2.2.2.1 + t₁.1 * t₂.2.2.2.1) = t₁.1 * t₂.1)
    && decide (5 * (t₂.1 * t₁.2.2.2.2.2.1 + t₁.1 * t₂.2.2.2.2.2.1)
        = t₁.1 * t₂.1)
    && decide (5 * (t₂.1 * t₁.2.2.2.2.2.2 + t₁.1 * t₂.2.2.2.2.2.2)
        = t₁.1 * t₂.1)
    && decide (t₁.1 = 5 ∨ t₁.1 = 10) && decide (t₂.1 = 5 ∨ t₂.1 = 10)
    && survivingPairs.contains (t₁.1, t₁.2.1, t₂.1, t₂.2.1)

set_option maxRecDepth 16384

/-- **弱类核查**：每个小非均匀型都有弱类（内核 decide）。 -/
theorem nVec_weak : nVecData.all weakB = true := by decide

/-- **(N,N) 分类核查**：密度必要条件的有序对必满足存活结论
（内核 decide）。 -/
theorem nVec_class : nVecData.all (fun t₁ => nVecData.all (fun t₂ =>
    !densCondB t₁ t₂ || pairOkB t₁ t₂)) = true := by decide

set_option maxRecDepth 512


/-- 型表成员刻画。 -/
theorem mem_nTypes {W' v' : ℕ} :
    (W', v') ∈ nTypes ↔ (∃ i : ℕ, i < 10 ∧ W' = 5 * (i + 1))
      ∧ v' < 2 * W' ∧ Nat.gcd v' W' = 1 := by
  classical
  unfold nTypes
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨a, ⟨i, hi, rfl⟩, x, ⟨hx, hg⟩, hax⟩
    have hW' : W' = 5 * (i + 1) := (Prod.ext_iff.mp hax).1.symm
    have hv' : v' = x := (Prod.ext_iff.mp hax).2.symm
    refine ⟨⟨i, hi, hW'⟩, ?_, ?_⟩
    · rw [hv', hW']
      exact hx
    · rw [hv', hW']
      exact of_decide_eq_true hg
  · rintro ⟨⟨i, hi, rfl⟩, hv', hg⟩
    exact ⟨5 * (i + 1), ⟨i, hi, rfl⟩, v', ⟨hv', decide_eq_true hg⟩, rfl⟩

/-- 抽象型（约化代表）进入数据表。 -/
theorem row_mem {W' v' : ℕ} (h5 : 5 ∣ W') (hW' : 0 < W') (hW'50 : W' ≤ 50)
    (hv' : v' < 2 * W') (hcop : Nat.Coprime v' W') :
    (W', v', pcntVec5 W' v') ∈ nVecData := by
  have hmem : (W', v') ∈ nTypes := by
    rw [mem_nTypes]
    refine ⟨⟨W' / 5 - 1, by omega, ?_⟩, hv', hcop⟩
    have h := Nat.mul_div_cancel' h5
    omega
  exact List.mem_map.mpr ⟨(W', v'), hmem, rfl⟩

/-- 弱类规格：小非均匀型必有类 `c ∈ {0,1,3,4}` 使
`1375·pcnt(c) < 141·W'`。 -/
theorem weak_spec {W' v' : ℕ} (h5 : 5 ∣ W') (hW' : 0 < W') (hW'50 : W' ≤ 50)
    (hv' : v' < 2 * W') (hcop : Nat.Coprime v' W') :
    ∃ c : ℕ, (c = 0 ∨ c = 1 ∨ c = 3 ∨ c = 4)
      ∧ 1375 * pcnt W' v' c < 141 * W' := by
  have hmem := row_mem h5 hW' hW'50 hv' hcop
  have hall : ∀ x ∈ nVecData, weakB x = true := by
    have h1 := nVec_weak
    rwa [List.all_eq_true] at h1
  have hrow := hall _ hmem
  unfold weakB at hrow
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hrow
  rcases hrow with ((h | h) | h) | h
  · exact ⟨0, Or.inl rfl, of_decide_eq_true h⟩
  · exact ⟨1, Or.inr (Or.inl rfl), of_decide_eq_true h⟩
  · exact ⟨3, Or.inr (Or.inr (Or.inl rfl)), of_decide_eq_true h⟩
  · exact ⟨4, Or.inr (Or.inr (Or.inr rfl)), of_decide_eq_true h⟩

/-- **(N,N) 分类规格**：两小非均匀型若逐 `c ≠ 2` 类满足密度
必要条件，则类 2 双消失、逐类密度等号、`W' ∈ {5, 10}`。 -/
theorem class_spec {W₁ v₁ W₂ v₂ : ℕ} (h₅₁ : 5 ∣ W₁) (h₅₂ : 5 ∣ W₂)
    (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (hW₁' : W₁ ≤ 50) (hW₂' : W₂ ≤ 50)
    (hcop₁ : Nat.Coprime v₁ W₁) (hcop₂ : Nat.Coprime v₂ W₂)
    (hdens : ∀ c : ℕ, c < 5 → c ≠ 2 →
      W₁ * W₂ ≤ 5 * (W₂ * pcnt W₁ v₁ c + W₁ * pcnt W₂ v₂ c)) :
    pcnt W₁ v₁ 2 = 0 ∧ pcnt W₂ v₂ 2 = 0
    ∧ (∀ c : ℕ, c < 5 → c ≠ 2 →
        5 * (W₂ * pcnt W₁ v₁ c + W₁ * pcnt W₂ v₂ c) = W₁ * W₂)
    ∧ (W₁ = 5 ∨ W₁ = 10) ∧ (W₂ = 5 ∨ W₂ = 10) := by
  have hdens' : ∀ c : ℕ, c < 5 → c ≠ 2 →
      W₁ * W₂ ≤ 5 * (W₂ * pcnt W₁ (v₁ % (2 * W₁)) c
        + W₁ * pcnt W₂ (v₂ % (2 * W₂)) c) := by
    intro c hc hc2
    have h := hdens c hc hc2
    rwa [pcnt_eq_mod W₁ v₁ c, pcnt_eq_mod W₂ v₂ c] at h
  have hmem₁ := row_mem h₅₁ hW₁ hW₁' (Nat.mod_lt _ (by omega))
    (coprime_mod_two_mul hcop₁)
  have hmem₂ := row_mem h₅₂ hW₂ hW₂' (Nat.mod_lt _ (by omega))
    (coprime_mod_two_mul hcop₂)
  have hall : ∀ x ∈ nVecData, ∀ y ∈ nVecData,
      !densCondB x y || pairOkB x y = true := by
    intro x hx y hy
    have h1 := nVec_class
    rw [List.all_eq_true] at h1
    have h2 := h1 x hx
    rw [List.all_eq_true] at h2
    exact h2 y hy
  have hrow := hall _ hmem₁ _ hmem₂
  have hdB : densCondB (W₁, v₁ % (2 * W₁), pcntVec5 W₁ (v₁ % (2 * W₁)))
      (W₂, v₂ % (2 * W₂), pcntVec5 W₂ (v₂ % (2 * W₂))) = true := by
    unfold densCondB pcntVec5
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact decide_eq_true (hdens' 0 (by norm_num) (by norm_num))
    · exact decide_eq_true (hdens' 1 (by norm_num) (by norm_num))
    · exact decide_eq_true (hdens' 3 (by norm_num) (by norm_num))
    · exact decide_eq_true (hdens' 4 (by norm_num) (by norm_num))
  have hpB : pairOkB (W₁, v₁ % (2 * W₁), pcntVec5 W₁ (v₁ % (2 * W₁)))
      (W₂, v₂ % (2 * W₂), pcntVec5 W₂ (v₂ % (2 * W₂))) = true := by
    have h := hrow
    rw [hdB] at h
    simp only [Bool.not_true, Bool.false_or] at h
    exact h
  unfold pairOkB at hpB
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true] at hpB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5'⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hpB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [pcnt_eq_mod]
    exact of_decide_eq_true h1
  · rw [pcnt_eq_mod]
    exact of_decide_eq_true h2
  · intro c hc hc2
    have hc4 : c = 0 ∨ c = 1 ∨ c = 3 ∨ c = 4 := by omega
    rw [pcnt_eq_mod W₁ v₁ c, pcnt_eq_mod W₂ v₂ c]
    rcases hc4 with rfl | rfl | rfl | rfl
    · exact of_decide_eq_true h3
    · exact of_decide_eq_true h4
    · exact of_decide_eq_true h5'
    · exact of_decide_eq_true h6
  · exact of_decide_eq_true h7
  · exact of_decide_eq_true h8

/-- **(N,N) 分类（构型层）**：深缺陷 + 全覆盖 + 双同伴非均匀
⟹ 两同伴的约化型满足：类 2 双消失、逐 `c ≠ 2` 类密度等号、
`W' ∈ {5, 10}`。密度必要条件由逐类平铺方程
`deep_class_tiling` 读出；大 `W'` 情形由弱类 + 密度统一界
排除。 -/
theorem nn_classification {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5W : 5 ∣ W)
    (hWp : W / v₀.gcd W = 5) (he : e5Of W v₀ = -5)
    (hfail : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (h5₁ : 5 ∣ (W / v₁.gcd W)) (h5₂ : 5 ∣ (W / v₂.gcd W)) :
    pcnt (W / v₁.gcd W) (v₁ / v₁.gcd W) 2 = 0
    ∧ pcnt (W / v₂.gcd W) (v₂ / v₂.gcd W) 2 = 0
    ∧ (∀ c : ℕ, c < 5 → c ≠ 2 →
        5 * ((W / v₂.gcd W) * pcnt (W / v₁.gcd W) (v₁ / v₁.gcd W) c
          + (W / v₁.gcd W) * pcnt (W / v₂.gcd W) (v₂ / v₂.gcd W) c)
        = (W / v₁.gcd W) * (W / v₂.gcd W))
    ∧ ((W / v₁.gcd W) = 5 ∨ (W / v₁.gcd W) = 10)
    ∧ ((W / v₂.gcd W) = 5 ∨ (W / v₂.gcd W) = 10) := by
  classical
  set g₁ := v₁.gcd W with hg₁
  set W'₁ := W / g₁ with hW'₁def
  set v'₁ := v₁ / g₁ with hv'₁def
  set g₂ := v₂.gcd W with hg₂
  set W'₂ := W / g₂ with hW'₂def
  set v'₂ := v₂ / g₂ with hv'₂def
  have hg₁pos : 0 < g₁ := Nat.gcd_pos_of_pos_right v₁ hW
  have hg₂pos : 0 < g₂ := Nat.gcd_pos_of_pos_right v₂ hW
  have hW₁ : W = g₁ * W'₁ :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₁ W)).symm
  have hW₂ : W = g₂ * W'₂ :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₂ W)).symm
  have hW'₁pos : 0 < W'₁ :=
    Nat.div_pos (Nat.le_of_dvd hW (Nat.gcd_dvd_right v₁ W)) hg₁pos
  have hW'₂pos : 0 < W'₂ :=
    Nat.div_pos (Nat.le_of_dvd hW (Nat.gcd_dvd_right v₂ W)) hg₂pos
  have hcop₁ : Nat.Coprime v'₁ W'₁ :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right v₁ hW)
  have hcop₂ : Nat.Coprime v'₂ W'₂ :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right v₂ hW)
  have eScale : ∀ c : ℕ,
      (5 * (g₁ * pcnt W'₁ v'₁ c + g₂ * pcnt W'₂ v'₂ c)) * (W'₁ * W'₂)
      = W * (5 * (W'₂ * pcnt W'₁ v'₁ c + W'₁ * pcnt W'₂ v'₂ c)) := by
    intro c
    have t1 : (g₁ * pcnt W'₁ v'₁ c) * (W'₁ * W'₂)
        = W * (W'₂ * pcnt W'₁ v'₁ c) := by
      have e : (g₁ * pcnt W'₁ v'₁ c) * (W'₁ * W'₂)
          = (g₁ * W'₁) * (W'₂ * pcnt W'₁ v'₁ c) := by ring
      rw [e, ← hW₁]
    have t2 : (g₂ * pcnt W'₂ v'₂ c) * (W'₁ * W'₂)
        = W * (W'₁ * pcnt W'₂ v'₂ c) := by
      have e : (g₂ * pcnt W'₂ v'₂ c) * (W'₁ * W'₂)
          = (g₂ * W'₂) * (W'₁ * pcnt W'₂ v'₂ c) := by ring
      rw [e, ← hW₂]
    calc (5 * (g₁ * pcnt W'₁ v'₁ c + g₂ * pcnt W'₂ v'₂ c)) * (W'₁ * W'₂)
        = 5 * ((g₁ * pcnt W'₁ v'₁ c) * (W'₁ * W'₂)
            + (g₂ * pcnt W'₂ v'₂ c) * (W'₁ * W'₂)) := by ring
      _ = 5 * (W * (W'₂ * pcnt W'₁ v'₁ c)
            + W * (W'₁ * pcnt W'₂ v'₂ c)) := by rw [t1, t2]
      _ = W * (5 * (W'₂ * pcnt W'₁ v'₁ c
            + W'₁ * pcnt W'₂ v'₂ c)) := by ring
  have hdens : ∀ c : ℕ, c < 5 → c ≠ 2 →
      W'₁ * W'₂ ≤ 5 * (W'₂ * pcnt W'₁ v'₁ c
        + W'₁ * pcnt W'₂ v'₂ c) := by
    intro c hc hc2
    have ht := deep_class_tiling hW h5W hWp he hfail c hc hc2
    rw [class_count_eq_mul_pattern_of_dvd_five hW h5₁ c,
      class_count_eq_mul_pattern_of_dvd_five hW h5₂ c] at ht
    have ht' : g₁ * pcnt W'₁ v'₁ c + g₂ * pcnt W'₂ v'₂ c
        = W / 5 + ((BadF5 W v₁ ∩ BadF5 W v₂).filter
            (fun m => m % 5 = c)).card := ht
    have hW5 : 5 * (W / 5) = W := Nat.mul_div_cancel' h5W
    have h1 : W ≤ 5 * (g₁ * pcnt W'₁ v'₁ c + g₂ * pcnt W'₂ v'₂ c) := by
      omega
    have h2 := Nat.mul_le_mul_right (W'₁ * W'₂) h1
    rw [eScale c] at h2
    exact le_of_mul_le_mul_left h2 hW
  by_cases h₁ : W'₁ ≤ 50 <;> by_cases h₂ : W'₂ ≤ 50
  · exact class_spec h5₁ h5₂ hW'₁pos hW'₂pos h₁ h₂ hcop₁ hcop₂ hdens
  · exfalso
    have hW'₂55 : 55 ≤ W'₂ := by omega
    obtain ⟨c₀, hc₀, hweak⟩ := weak_spec h5₁ hW'₁pos h₁
      (Nat.mod_lt _ (by omega)) (coprime_mod_two_mul hcop₁)
    rw [← pcnt_eq_mod] at hweak
    have hc₀5 : c₀ < 5 := by rcases hc₀ with rfl | rfl | rfl | rfl <;> norm_num
    have hc₀2 : c₀ ≠ 2 := by rcases hc₀ with rfl | rfl | rfl | rfl <;> norm_num
    have hbd : 25 * pcnt W'₂ v'₂ c₀ ≤ 2 * W'₂ + 24 :=
      pcnt_density_bound h5₂ hW'₂pos hcop₂ hc₀5
    have hm1 : 1375 * (W'₂ * pcnt W'₁ v'₁ c₀) < 141 * (W'₁ * W'₂) := by
      calc 1375 * (W'₂ * pcnt W'₁ v'₁ c₀)
          = (1375 * pcnt W'₁ v'₁ c₀) * W'₂ := by ring
        _ < (141 * W'₁) * W'₂ := by gcongr
        _ = 141 * (W'₁ * W'₂) := by ring
    have hm2 : 1375 * (W'₁ * pcnt W'₂ v'₂ c₀) ≤ 134 * (W'₁ * W'₂) := by
      have h1 : 1375 * pcnt W'₂ v'₂ c₀ ≤ 134 * W'₂ := by omega
      calc 1375 * (W'₁ * pcnt W'₂ v'₂ c₀)
          = (1375 * pcnt W'₂ v'₂ c₀) * W'₁ := by ring
        _ ≤ (134 * W'₂) * W'₁ := by gcongr
        _ = 134 * (W'₁ * W'₂) := by ring
    have h275 : 275 * (W'₁ * W'₂)
        ≤ 1375 * (W'₂ * pcnt W'₁ v'₁ c₀
          + W'₁ * pcnt W'₂ v'₂ c₀) := by
      have h := hdens c₀ hc₀5 hc₀2
      omega
    omega
  · exfalso
    have hW'₁55 : 55 ≤ W'₁ := by omega
    obtain ⟨c₀, hc₀, hweak⟩ := weak_spec h5₂ hW'₂pos h₂
      (Nat.mod_lt _ (by omega)) (coprime_mod_two_mul hcop₂)
    rw [← pcnt_eq_mod] at hweak
    have hc₀5 : c₀ < 5 := by rcases hc₀ with rfl | rfl | rfl | rfl <;> norm_num
    have hc₀2 : c₀ ≠ 2 := by rcases hc₀ with rfl | rfl | rfl | rfl <;> norm_num
    have hbd : 25 * pcnt W'₁ v'₁ c₀ ≤ 2 * W'₁ + 24 :=
      pcnt_density_bound h5₁ hW'₁pos hcop₁ hc₀5
    have hm1 : 1375 * (W'₁ * pcnt W'₂ v'₂ c₀) < 141 * (W'₁ * W'₂) := by
      calc 1375 * (W'₁ * pcnt W'₂ v'₂ c₀)
          = (1375 * pcnt W'₂ v'₂ c₀) * W'₁ := by ring
        _ < (141 * W'₂) * W'₁ := by gcongr
        _ = 141 * (W'₁ * W'₂) := by ring
    have hm2 : 1375 * (W'₂ * pcnt W'₁ v'₁ c₀) ≤ 134 * (W'₁ * W'₂) := by
      have h1 : 1375 * pcnt W'₁ v'₁ c₀ ≤ 134 * W'₁ := by omega
      calc 1375 * (W'₂ * pcnt W'₁ v'₁ c₀)
          = (1375 * pcnt W'₁ v'₁ c₀) * W'₂ := by ring
        _ ≤ (134 * W'₁) * W'₂ := by gcongr
        _ = 134 * (W'₁ * W'₂) := by ring
    have h275 : 275 * (W'₁ * W'₂)
        ≤ 1375 * (W'₂ * pcnt W'₁ v'₁ c₀
          + W'₁ * pcnt W'₂ v'₂ c₀) := by
      have h := hdens c₀ hc₀5 hc₀2
      omega
    omega
  · exfalso
    have hW'₁55 : 55 ≤ W'₁ := by omega
    have hW'₂55 : 55 ≤ W'₂ := by omega
    have hbd₁ : 25 * pcnt W'₁ v'₁ 0 ≤ 2 * W'₁ + 24 :=
      pcnt_density_bound h5₁ hW'₁pos hcop₁ (by norm_num)
    have hbd₂ : 25 * pcnt W'₂ v'₂ 0 ≤ 2 * W'₂ + 24 :=
      pcnt_density_bound h5₂ hW'₂pos hcop₂ (by norm_num)
    have hm1 : 1375 * (W'₂ * pcnt W'₁ v'₁ 0) ≤ 134 * (W'₁ * W'₂) := by
      have h1 : 1375 * pcnt W'₁ v'₁ 0 ≤ 134 * W'₁ := by omega
      calc 1375 * (W'₂ * pcnt W'₁ v'₁ 0)
          = (1375 * pcnt W'₁ v'₁ 0) * W'₂ := by ring
        _ ≤ (134 * W'₁) * W'₂ := by gcongr
        _ = 134 * (W'₁ * W'₂) := by ring
    have hm2 : 1375 * (W'₁ * pcnt W'₂ v'₂ 0) ≤ 134 * (W'₁ * W'₂) := by
      have h1 : 1375 * pcnt W'₂ v'₂ 0 ≤ 134 * W'₂ := by omega
      calc 1375 * (W'₁ * pcnt W'₂ v'₂ 0)
          = (1375 * pcnt W'₂ v'₂ 0) * W'₁ := by ring
        _ ≤ (134 * W'₂) * W'₁ := by gcongr
        _ = 134 * (W'₁ * W'₂) := by ring
    have h275 : 275 * (W'₁ * W'₂)
        ≤ 1375 * (W'₂ * pcnt W'₁ v'₁ 0
          + W'₁ * pcnt W'₂ v'₂ 0) := by
      have h := hdens 0 (by norm_num) (by norm_num)
      omega
    have hnpos : 0 < W'₁ * W'₂ := Nat.mul_pos hW'₁pos hW'₂pos
    omega

/-- **(N,N) 组装：深缺陷 + 双非均匀 ⟹ 两两不交**。深重叠由
`deep_overlap_eq_mul_pattern_class` 与类 2 消失给出；同伴间
重叠逐类由平铺方程 + 密度等号给出（类 2 由类计数消失压平）。 -/
theorem deep_nn_disjoint {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5W : 5 ∣ W)
    (hWp : W / v₀.gcd W = 5) (he : e5Of W v₀ = -5)
    (hfail : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (h5₁ : 5 ∣ (W / v₁.gcd W)) (h5₂ : 5 ∣ (W / v₂.gcd W)) :
    (BadF5 W v₀ ∩ BadF5 W v₁).card = 0
    ∧ (BadF5 W v₀ ∩ BadF5 W v₂).card = 0
    ∧ (BadF5 W v₁ ∩ BadF5 W v₂).card = 0 := by
  classical
  obtain ⟨hpc1, hpc2, heq, -, -⟩ :=
    nn_classification hW h5W hWp he hfail h5₁ h5₂
  have hpc1' : ((Bpat5 (W / v₁.gcd W) (v₁ / v₁.gcd W)).filter
      (fun x => x % 5 = 2)).card = 0 := hpc1
  have hpc2' : ((Bpat5 (W / v₂.gcd W) (v₂ / v₂.gcd W)).filter
      (fun x => x % 5 = 2)).card = 0 := hpc2
  refine ⟨?_, ?_, ?_⟩
  · rw [deep_overlap_eq_mul_pattern_class hW hWp he h5₁, hpc1', Nat.mul_zero]
  · rw [deep_overlap_eq_mul_pattern_class hW hWp he h5₂, hpc2', Nat.mul_zero]
  · have hsum : (BadF5 W v₁ ∩ BadF5 W v₂).card
        = ∑ c ∈ Finset.range 5,
            ((BadF5 W v₁ ∩ BadF5 W v₂).filter (fun m => m % 5 = c)).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun m => m % 5) (s := BadF5 W v₁ ∩ BadF5 W v₂)
        (t := Finset.range 5)]
      intro x _
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))
    rw [hsum]
    apply Finset.sum_eq_zero
    intro c hc
    rw [Finset.mem_range] at hc
    by_cases hc2 : c = 2
    · subst hc2
      have hle : ((BadF5 W v₁ ∩ BadF5 W v₂).filter
            (fun m => m % 5 = 2)).card
          ≤ ((BadF5 W v₁).filter (fun m => m % 5 = 2)).card :=
        Finset.card_le_card
          (Finset.filter_subset_filter _ Finset.inter_subset_left)
      rw [class_count_eq_mul_pattern_of_dvd_five hW h5₁ 2, hpc1',
        Nat.mul_zero] at hle
      exact Nat.eq_zero_of_le_zero hle
    · have ht := deep_class_tiling hW h5W hWp he hfail c hc hc2
      have hcnt : ((BadF5 W v₁).filter (fun m => m % 5 = c)).card
          + ((BadF5 W v₂).filter (fun m => m % 5 = c)).card = W / 5 := by
        rw [class_count_eq_mul_pattern_of_dvd_five hW h5₁ c,
          class_count_eq_mul_pattern_of_dvd_five hW h5₂ c]
        have hE := heq c hc hc2
        have hW1 : W = (v₁.gcd W) * (W / v₁.gcd W) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₁ W)).symm
        have hW2 : W = (v₂.gcd W) * (W / v₂.gcd W) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₂ W)).symm
        have hW5 : W = 5 * (W / 5) := (Nat.mul_div_cancel' h5W).symm
        have e : (5 * ((v₁.gcd W) * pcnt (W / v₁.gcd W) (v₁ / v₁.gcd W) c
              + (v₂.gcd W) * pcnt (W / v₂.gcd W) (v₂ / v₂.gcd W) c))
            * ((W / v₁.gcd W) * (W / v₂.gcd W))
            = (5 * (W / 5)) * ((W / v₁.gcd W) * (W / v₂.gcd W)) := by
          have t1 : ((v₁.gcd W) * pcnt (W / v₁.gcd W) (v₁ / v₁.gcd W) c)
                * ((W / v₁.gcd W) * (W / v₂.gcd W))
              = W * ((W / v₂.gcd W)
                  * pcnt (W / v₁.gcd W) (v₁ / v₁.gcd W) c) := by
            have e : ((v₁.gcd W) * pcnt (W / v₁.gcd W) (v₁ / v₁.gcd W) c)
                  * ((W / v₁.gcd W) * (W / v₂.gcd W))
                = ((v₁.gcd W) * (W / v₁.gcd W))
                  * ((W / v₂.gcd W)
                    * pcnt (W / v₁.gcd W) (v₁ / v₁.gcd W) c) := by ring
            rw [e, ← hW1]
          have t2 : ((v₂.gcd W) * pcnt (W / v₂.gcd W) (v₂ / v₂.gcd W) c)
                * ((W / v₁.gcd W) * (W / v₂.gcd W))
              = W * ((W / v₁.gcd W)
                  * pcnt (W / v₂.gcd W) (v₂ / v₂.gcd W) c) := by
            have e : ((v₂.gcd W) * pcnt (W / v₂.gcd W) (v₂ / v₂.gcd W) c)
                  * ((W / v₁.gcd W) * (W / v₂.gcd W))
                = ((v₂.gcd W) * (W / v₂.gcd W))
                  * ((W / v₁.gcd W)
                    * pcnt (W / v₂.gcd W) (v₂ / v₂.gcd W) c) := by ring
            rw [e, ← hW2]
          calc (5 * ((v₁.gcd W) * pcnt (W / v₁.gcd W) (v₁ / v₁.gcd W) c
                  + (v₂.gcd W) * pcnt (W / v₂.gcd W) (v₂ / v₂.gcd W) c))
                * ((W / v₁.gcd W) * (W / v₂.gcd W))
              = 5 * (((v₁.gcd W)
                    * pcnt (W / v₁.gcd W) (v₁ / v₁.gcd W) c)
                  * ((W / v₁.gcd W) * (W / v₂.gcd W))
                + ((v₂.gcd W) * pcnt (W / v₂.gcd W) (v₂ / v₂.gcd W) c)
                  * ((W / v₁.gcd W) * (W / v₂.gcd W))) := by ring
            _ = 5 * (W * ((W / v₂.gcd W)
                    * pcnt (W / v₁.gcd W) (v₁ / v₁.gcd W) c)
                  + W * ((W / v₁.gcd W)
                    * pcnt (W / v₂.gcd W) (v₂ / v₂.gcd W) c)) := by
                  rw [t1, t2]
            _ = W * (5 * ((W / v₂.gcd W)
                    * pcnt (W / v₁.gcd W) (v₁ / v₁.gcd W) c
                  + (W / v₁.gcd W)
                    * pcnt (W / v₂.gcd W) (v₂ / v₂.gcd W) c)) := by ring
            _ = W * ((W / v₁.gcd W) * (W / v₂.gcd W)) := by rw [hE]
            _ = (5 * (W / 5)) * ((W / v₁.gcd W) * (W / v₂.gcd W)) := by
                  rw [← hW5]
        have hpos : 0 < (W / v₁.gcd W) * (W / v₂.gcd W) :=
          Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hW
            (Nat.gcd_dvd_right v₁ W)) (Nat.gcd_pos_of_pos_right v₁ hW))
            (Nat.div_pos (Nat.le_of_dvd hW
              (Nat.gcd_dvd_right v₂ W)) (Nat.gcd_pos_of_pos_right v₂ hW))
        have key := Nat.eq_of_mul_eq_mul_right hpos e
        exact Nat.mul_left_cancel (by norm_num : 0 < 5) key
      omega

/-- **(N,N) 公共因子**：深缺陷 + 双非均匀时四速度有公共因子
`d ∈ {W/5, W/10}` 且 `W ∈ {5d, 10d}`——与 `gcd = 1` 合成即
锚 `W ∈ {5, 10}`（h2 层缩放，见 K4V5）。 -/
theorem deep_nn_common_dvd {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5W : 5 ∣ W)
    (hWp : W / v₀.gcd W = 5) (he : e5Of W v₀ = -5)
    (hfail : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (h5₁ : 5 ∣ (W / v₁.gcd W)) (h5₂ : 5 ∣ (W / v₂.gcd W)) :
    ∃ d : ℕ, d ∣ W ∧ d ∣ v₀ ∧ d ∣ v₁ ∧ d ∣ v₂
      ∧ (W = 5 * d ∨ W = 10 * d) := by
  classical
  obtain ⟨-, -, -, hr₁, hr₂⟩ :=
    nn_classification hW h5W hWp he hfail h5₁ h5₂
  have hg₀ : v₀.gcd W = W / 5 := by
    have h1 : W = v₀.gcd W * (W / v₀.gcd W) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₀ W)).symm
    rw [hWp] at h1
    omega
  have key₁ : ∀ k : ℕ, W / v₁.gcd W = k → 0 < k →
      v₁.gcd W = W / k := by
    intro k hk hkpos
    have h1 : W = v₁.gcd W * (W / v₁.gcd W) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₁ W)).symm
    rw [hk] at h1
    conv_rhs => rw [h1]
    exact (Nat.mul_div_cancel _ hkpos).symm
  have key₂ : ∀ k : ℕ, W / v₂.gcd W = k → 0 < k →
      v₂.gcd W = W / k := by
    intro k hk hkpos
    have h1 : W = v₂.gcd W * (W / v₂.gcd W) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₂ W)).symm
    rw [hk] at h1
    conv_rhs => rw [h1]
    exact (Nat.mul_div_cancel _ hkpos).symm
  have hv₀ : W / 5 ∣ v₀ := by
    rw [← hg₀]
    exact Nat.gcd_dvd_left v₀ W
  rcases hr₁ with h₁ | h₁ <;> rcases hr₂ with h₂ | h₂
  · refine ⟨W / 5, ⟨5, (Nat.div_mul_cancel h5W).symm⟩, hv₀, ?_, ?_,
      Or.inl (Nat.mul_div_cancel' h5W).symm⟩
    · rw [← key₁ 5 h₁ (by norm_num)]
      exact Nat.gcd_dvd_left v₁ W
    · rw [← key₂ 5 h₂ (by norm_num)]
      exact Nat.gcd_dvd_left v₂ W
  · have h10dvd : 10 ∣ W := by
      refine ⟨v₂.gcd W, ?_⟩
      have h1 : W = v₂.gcd W * (W / v₂.gcd W) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₂ W)).symm
      rw [h₂] at h1
      omega
    have h10' : W = 10 * (W / 10) := (Nat.mul_div_cancel' h10dvd).symm
    have h5' : W / 5 = 2 * (W / 10) := by omega
    refine ⟨W / 10, ⟨10, (Nat.div_mul_cancel h10dvd).symm⟩, ?_, ?_, ?_,
      Or.inr h10'⟩
    · exact dvd_trans ⟨2, by omega⟩ hv₀
    · have hv₁ : W / 5 ∣ v₁ := by
        rw [← key₁ 5 h₁ (by norm_num)]
        exact Nat.gcd_dvd_left v₁ W
      exact dvd_trans ⟨2, by omega⟩ hv₁
    · rw [← key₂ 10 h₂ (by norm_num)]
      exact Nat.gcd_dvd_left v₂ W
  · have h10dvd : 10 ∣ W := by
      refine ⟨v₁.gcd W, ?_⟩
      have h1 : W = v₁.gcd W * (W / v₁.gcd W) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₁ W)).symm
      rw [h₁] at h1
      omega
    have h10' : W = 10 * (W / 10) := (Nat.mul_div_cancel' h10dvd).symm
    have h5' : W / 5 = 2 * (W / 10) := by omega
    refine ⟨W / 10, ⟨10, (Nat.div_mul_cancel h10dvd).symm⟩, ?_, ?_, ?_,
      Or.inr h10'⟩
    · exact dvd_trans ⟨2, by omega⟩ hv₀
    · rw [← key₁ 10 h₁ (by norm_num)]
      exact Nat.gcd_dvd_left v₁ W
    · have hv₂ : W / 5 ∣ v₂ := by
        rw [← key₂ 5 h₂ (by norm_num)]
        exact Nat.gcd_dvd_left v₂ W
      exact dvd_trans ⟨2, by omega⟩ hv₂
  · have h10dvd : 10 ∣ W := by
      refine ⟨v₁.gcd W, ?_⟩
      have h1 : W = v₁.gcd W * (W / v₁.gcd W) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₁ W)).symm
      rw [h₁] at h1
      omega
    have h10' : W = 10 * (W / 10) := (Nat.mul_div_cancel' h10dvd).symm
    have h5' : W / 5 = 2 * (W / 10) := by omega
    refine ⟨W / 10, ⟨10, (Nat.div_mul_cancel h10dvd).symm⟩, ?_, ?_, ?_,
      Or.inr h10'⟩
    · exact dvd_trans ⟨2, by omega⟩ hv₀
    · rw [← key₁ 10 h₁ (by norm_num)]
      exact Nat.gcd_dvd_left v₁ W
    · rw [← key₂ 10 h₂ (by norm_num)]
      exact Nat.gcd_dvd_left v₂ W

end LonelyRunner
