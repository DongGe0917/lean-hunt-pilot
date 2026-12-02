/-
# Lonely Runner — k=4 纤维层（里程碑 20：K4-1c 观察 O1 的机制分解）

对应进展-20.md：把观察 O1（对径失败 ⟹ 三重交集 `Ω₀₁₂ = 0`，
探针全量成立、机制未明，进展-09 断 5 立卡点 K4-1c）按杀手的
**纤维类型**分解。锚 `W`（`5 ∣ W`）的点集按步长 `W/5` 分成
`W/5` 条**纤维** `fiber5 W a = {a + k·(W/5) : k < 5}`：

- **FC 型**（`5 ∣ gcd(v, W)`）：坏集在每条纤维上恒常（全坏或全不坏），
  是整纤维之并（`badF5_fiber_const_of_fc`、
  `badF5_card_eq_five_mul_filter_of_fc`）；
- **F2 型**（`5 ∤ gcd(v, W)`）：每条纤维恰含 1 或 2 个坏点
  （`badF5_inter_fiber5_card_of_f2`；余集论证：纤维内五个候选剩余
  构成模 `2W/5` 的同一余集，坏弧至多含其中两个、恒含代表元 `ρ`）。

组装（本文件后半）：覆盖构型按 FC 杀手个数分情形——
0 个 FC：纤维鸽笼（每纤维关联数 `≤ 6 < 7`）给出 `Ω₀₁₂ = 0`
（`triple_card_eq_zero_of_no_fc`）；1 个 FC：根本不可能覆盖
（`not_cover_of_one_fc`）；2 个 FC：`Ω₀₁₂ = 0 ⟺ 两 FC 坏集不交`
（`triple_card_eq_zero_iff_of_two_fc`），且覆盖迫使
`g₀e₀ + g₁e₁ ≥ W`、不交时恰 `= W`、三重交集非空时 `≥ W + 25`
（`fc_pair_sum_ge_of_two_fc` 等）——O1 在此情形的剩余内容恰为
命名卡点 **K4-1c-F**（FC 对纤维提升不交性），见进展-20。
3 个 FC 在 `gcd = 1` 的 H2 语境下被整体 gcd 排除（报告层）。
-/

import LonelyRunner.K4Main

namespace LonelyRunner

open Finset

/-- 模 5 **纤维**：`{a + k·(W/5) : k < 5}`（`5 ∣ W` 时为 `range W`
的一个 5 元子集；全体纤维随 `a < W/5` 分划 `range W`）。 -/
def fiber5 (W a : ℕ) : Finset ℕ :=
  (Finset.range 5).image (fun k => a + k * (W / 5))

theorem mem_fiber5 {W a m : ℕ} :
    m ∈ fiber5 W a ↔ ∃ k < 5, m = a + k * (W / 5) := by
  simp only [fiber5, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, h.symm⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, h.symm⟩

theorem fiber5_card {W a : ℕ} (hq : 0 < W / 5) : (fiber5 W a).card = 5 := by
  have hinj : Set.InjOn (fun k => a + k * (W / 5)) (Finset.range 5) := by
    intro k _ k' _ h
    exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel h)
  rw [fiber5, Finset.card_image_of_injOn hinj, Finset.card_range]

theorem fiber5_subset_range {W a : ℕ} (h5 : 5 ∣ W) (ha : a < W / 5) :
    fiber5 W a ⊆ Finset.range W := by
  intro m hm
  obtain ⟨k, hk, rfl⟩ := mem_fiber5.mp hm
  rw [Finset.mem_range]
  have hW5 : W = 5 * (W / 5) := (Nat.mul_div_cancel' h5).symm
  have hmul : k * (W / 5) ≤ 4 * (W / 5) := Nat.mul_le_mul (by omega) (le_refl _)
  omega

theorem mem_fiber5_self {W m : ℕ} (h5 : 5 ∣ W) (hm : m < W) :
    m ∈ fiber5 W (m % (W / 5)) := by
  have hq : 0 < W / 5 := Nat.div_pos (Nat.le_of_dvd (by omega) h5) (by norm_num)
  have hW5 : W = 5 * (W / 5) := (Nat.mul_div_cancel' h5).symm
  refine mem_fiber5.mpr ⟨m / (W / 5), ?_, ?_⟩
  · by_contra hlt
    push_neg at hlt
    have hle := (Nat.le_div_iff_mul_le hq).mp hlt
    omega
  · have h := Nat.mod_add_div m (W / 5)
    rw [mul_comm (m / (W / 5)) (W / 5)]
    exact h.symm

/-! ## FC 型：坏集在纤维上恒常 -/

/-- **FC 恒常性**：`5 ∣ gcd(v, W)` 时杀手 `v` 的坏性在每条纤维上
恒定——纤维内每点与纤维基点 `a` 同坏同不坏。机制：`W' = W / gcd`
整除 `W/5`，坏性只依赖 `m % W'`（`mem_badF5_mod`），而纤维步长
`W/5` 是 `W'` 的倍数。 -/
theorem badF5_fiber_const_of_fc {W v : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hfc : 5 ∣ v.gcd W) {a : ℕ} (ha : a < W / 5) {m : ℕ} (hm : m ∈ fiber5 W a) :
    (m ∈ BadF5 W v ↔ a ∈ BadF5 W v) := by
  classical
  obtain ⟨k, hk, rfl⟩ := mem_fiber5.mp hm
  have hgpos : 0 < v.gcd W := Nat.gcd_pos_of_pos_right v hW
  have h5g : v.gcd W = 5 * (v.gcd W / 5) := (Nat.mul_div_cancel' hfc).symm
  have hWeq : W = v.gcd W * (W / v.gcd W) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)).symm
  have hW5 : W / 5 = (v.gcd W / 5) * (W / v.gcd W) := by
    have htmp : W = 5 * ((v.gcd W / 5) * (W / v.gcd W)) := by
      have e : (v.gcd W / 5) * (W / v.gcd W)
          = (W / v.gcd W) * (v.gcd W / 5) := by ring
      have e2 : 5 * ((W / v.gcd W) * (v.gcd W / 5))
          = (5 * (v.gcd W / 5)) * (W / v.gcd W) := by ring
      rw [e, e2, ← h5g]
      exact hWeq
    omega
  have hmod : (a + k * (W / 5)) % (W / v.gcd W) = a % (W / v.gcd W) := by
    have e : k * (W / 5) = (k * (v.gcd W / 5)) * (W / v.gcd W) := by
      rw [hW5]; ring
    rw [e, Nat.add_mul_mod_self_right]
  have hW5' : W = 5 * (W / 5) := (Nat.mul_div_cancel' h5).symm
  have hmul : k * (W / 5) ≤ 4 * (W / 5) := Nat.mul_le_mul (by omega) (le_refl _)
  have hlt1 : a + k * (W / 5) < W := by omega
  have hlt2 : a < W := by omega
  rw [mem_badF5_mod hW, mem_badF5_mod hW, hmod]
  constructor
  · intro h
    exact ⟨hlt2, h.2⟩
  · intro h
    exact ⟨hlt1, h.2⟩

/-- **FC 纤维计数**：FC 杀手的坏集是整纤维之并，故
`|BadF5 W v| = 5 · #{a < W/5 : a ∈ BadF5 W v}`。 -/
theorem badF5_card_eq_five_mul_filter_of_fc {W v : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hfc : 5 ∣ v.gcd W) :
    (BadF5 W v).card
      = 5 * ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v)).card := by
  classical
  have hq : 0 < W / 5 := Nat.div_pos (Nat.le_of_dvd hW h5) (by norm_num)
  have hset : BadF5 W v = ((Finset.range (W / 5)).filter
        (fun a => a ∈ BadF5 W v)).biUnion (fun a => fiber5 W a) := by
    ext m
    constructor
    · intro hm
      have hmW : m < W := (mem_badF5.mp hm).1
      refine Finset.mem_biUnion.mpr ⟨m % (W / 5), ?_, mem_fiber5_self h5 hmW⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq),
        (badF5_fiber_const_of_fc hW h5 hfc (Nat.mod_lt _ hq)
          (mem_fiber5_self h5 hmW)).mp hm⟩
    · intro hm
      obtain ⟨a, ha, hmfib⟩ := Finset.mem_biUnion.mp hm
      have ha2 := Finset.mem_filter.mp ha
      exact (badF5_fiber_const_of_fc hW h5 hfc (Finset.mem_range.mp ha2.1)
        hmfib).mpr ha2.2
  have hdisj : ∀ x ∈ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v)),
      ∀ y ∈ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v)),
      x ≠ y → Disjoint (fiber5 W x) (fiber5 W y) := by
    intro x hx y hy hne
    have hxlt : x < W / 5 := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hylt : y < W / 5 := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    rw [Finset.disjoint_left]
    intro z hzx hzy
    have hmod : ∀ {a : ℕ}, a < W / 5 → z ∈ fiber5 W a → z % (W / 5) = a := by
      intro a ha hz
      obtain ⟨k, -, rfl⟩ := mem_fiber5.mp hz
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    exact hne ((hmod hxlt hzx).symm.trans (hmod hylt hzy))
  have hsum : ∑ a ∈ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v)),
        (fiber5 W a).card
      = 5 * ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v)).card := by
    rw [Finset.sum_congr rfl (fun a _ => fiber5_card hq), Finset.sum_const,
      smul_eq_mul, mul_comm]
  calc (BadF5 W v).card
      = (((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v)).biUnion
          (fun a => fiber5 W a)).card := congrArg Finset.card hset
    _ = ∑ a ∈ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v)),
          (fiber5 W a).card := Finset.card_biUnion hdisj
    _ = 5 * ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v)).card := hsum

/-! ## F2 型：每纤维坏点数恰 1 或 2（余集论证） -/

/-- **F2 余集计数（核心）**：`5 ∤ v` 时，纤维 `a` 内五点的坏性由
剩余 `s_k = ((2(a + k·(W/5)) + 1)·v) % (2W)` 决定；`s_k` 两两不同、
同余于 `ρ = s₀ % (2W/5)`（模 `2W/5`），故 `{s_k}` 恰为余集
`{ρ + (2W/5)·t : t < 5}`，坏弧 `(-2W/5, 2W/5)` 至多含其中 `ρ` 与
`ρ + 8W/5` 两点、且恒含 `ρ`——坏点数 `= 1 + [ρ > 0] ∈ {1, 2}`。 -/
theorem filter_bad_card_f2 {W v a : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (h5v : ¬ 5 ∣ v) :
    ((Finset.range 5).filter (fun k => badCond5 (2 * W)
        (((2 * (a + k * (W / 5)) + 1) * v) % (2 * W)))).card = 1
    ∨ ((Finset.range 5).filter (fun k => badCond5 (2 * W)
        (((2 * (a + k * (W / 5)) + 1) * v) % (2 * W)))).card = 2 := by
  classical
  generalize hqdef : W / 5 = q
  have hWq : W = 5 * q := by
    rw [← hqdef]
    exact (Nat.mul_div_cancel' h5).symm
  have hq : 0 < q := by
    rw [← hqdef]
    exact Nat.div_pos (Nat.le_of_dvd hW h5) (by norm_num)
  have h2W : 2 * W = 5 * (2 * q) := by rw [hWq]; ring
  -- 注入性：`s_k` 两两不同（差被 `2W` 整除迫使 `5 ∣ (k' - k)·v`）
  have haux : ∀ k d' : ℕ,
      ((2 * (a + k * q) + 1) * v) % (2 * W)
        = ((2 * (a + (k + d') * q) + 1) * v) % (2 * W) → d' < 5 → d' = 0 := by
    intro k d' h hd'
    have hmodeq : (2 * (a + k * q) + 1) * v
        ≡ (2 * (a + (k + d') * q) + 1) * v [MOD 2 * W] := h
    have hle : (2 * (a + k * q) + 1) * v ≤ (2 * (a + (k + d') * q) + 1) * v := by
      have e1 : (k + d') * q = k * q + d' * q := Nat.add_mul k d' q
      have e2 : (2 * (a + (k + d') * q) + 1) * v
          = (2 * (a + k * q) + 1) * v + 2 * (d' * q) * v := by rw [e1]; ring
      omega
    have hdvd : 2 * W ∣ (2 * (a + (k + d') * q) + 1) * v
        - (2 * (a + k * q) + 1) * v := (Nat.modEq_iff_dvd' hle).mp hmodeq
    have hdiff : (2 * (a + (k + d') * q) + 1) * v - (2 * (a + k * q) + 1) * v
        = 2 * (d' * q) * v := by
      have e1 : (k + d') * q = k * q + d' * q := Nat.add_mul k d' q
      have e2 : (2 * (a + (k + d') * q) + 1) * v
          = (2 * (a + k * q) + 1) * v + 2 * (d' * q) * v := by rw [e1]; ring
      omega
    rw [hdiff] at hdvd
    have hT : 2 * (d' * q) * v = (2 * q) * (d' * v) := by ring
    rw [hT, hWq] at hdvd
    have h5dvd : (2 * q) * 5 ∣ (2 * q) * (d' * v) := by
      have e : (2 * q) * 5 = 2 * (5 * q) := by ring
      rw [e]
      exact hdvd
    have hdvd5 : 5 ∣ d' * v :=
      (mul_dvd_mul_iff_left (show (2 * q) ≠ 0 by omega)).mp h5dvd
    rcases (Nat.Prime.dvd_mul Nat.prime_five).mp hdvd5 with h | h
    · exact Nat.eq_zero_of_dvd_of_lt h hd'
    · exact absurd h h5v
  have hinj : ∀ k k' : ℕ, k < 5 → k' < 5 →
      ((2 * (a + k * q) + 1) * v) % (2 * W)
        = ((2 * (a + k' * q) + 1) * v) % (2 * W) → k = k' := by
    intro k k' hk hk' h
    rcases le_total k k' with hle | hle
    · obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le hle
      have h0 : d' = 0 := haux k d' (by rw [hd'] at h; exact h) (by omega)
      omega
    · obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le hle
      have h0 : d' = 0 := haux k' d' (by rw [hd'] at h; exact h.symm) (by omega)
      omega
  -- 余集同余：全部 `s_k ≡ ρ (mod 2q)`
  have hcong : ∀ k : ℕ, (((2 * (a + k * q) + 1) * v) % (2 * W)) % (2 * q)
      = ((2 * a + 1) * v) % (2 * q) := by
    intro k
    have hdvd2 : 2 * q ∣ 2 * W := ⟨5, by rw [hWq]; ring⟩
    rw [Nat.mod_mod_of_dvd _ hdvd2]
    have e : (2 * (a + k * q) + 1) * v
        = (2 * a + 1) * v + (k * v) * (2 * q) := by ring
    rw [e, Nat.add_mul_mod_self_right]
  set ρ := ((2 * a + 1) * v) % (2 * q) with hρdef
  have hρ : ρ < 2 * q := Nat.mod_lt _ (by omega)
  -- 像 = 余集
  have hST : (Finset.range 5).image
        (fun k => ((2 * (a + k * q) + 1) * v) % (2 * W))
      = (Finset.range 5).image (fun t => ρ + (2 * q) * t) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hk5 : k < 5 := Finset.mem_range.mp hk
      have hmod : (((2 * (a + k * q) + 1) * v) % (2 * W)) % (2 * q) = ρ := hcong k
      have hlt : ((2 * (a + k * q) + 1) * v) % (2 * W) < 5 * (2 * q) := by
        have h := Nat.mod_lt (((2 * (a + k * q) + 1) * v)) (show 0 < 2 * W by omega)
        omega
      refine Finset.mem_image.mpr
        ⟨(((2 * (a + k * q) + 1) * v) % (2 * W)) / (2 * q),
          Finset.mem_range.mpr ?_, ?_⟩
      · exact Nat.div_lt_of_lt_mul (by omega)
      · have hdm := Nat.div_add_mod (((2 * (a + k * q) + 1) * v) % (2 * W)) (2 * q)
        rw [hmod] at hdm
        omega
    · have hScard : ((Finset.range 5).image
          (fun k => ((2 * (a + k * q) + 1) * v) % (2 * W))).card = 5 := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro k hk k' hk' h
        exact hinj k k' (Finset.mem_range.mp (Finset.mem_coe.mp hk))
          (Finset.mem_range.mp (Finset.mem_coe.mp hk')) h
      have hTcard : ((Finset.range 5).image (fun t => ρ + (2 * q) * t)).card
          = 5 := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro t _ t' _ h
        have h1 : (2 * q) * t = (2 * q) * t' := Nat.add_left_cancel h
        exact Nat.mul_left_cancel (by omega) h1
      omega
  -- 坏条件在余集上的读法
  have hbad_iff : ∀ x : ℕ, x < 2 * W →
      (badCond5 (2 * W) x ↔ x < 2 * q ∨ 4 * (2 * q) < x) := by
    intro x hx
    unfold badCond5
    rw [h2W] at hx ⊢
    omega
  -- 计数转移：纤维坏点数 = 余集坏点数
  have htr : ((Finset.range 5).filter (fun k => badCond5 (2 * W)
        (((2 * (a + k * q) + 1) * v) % (2 * W)))).card
      = (((Finset.range 5).image (fun t => ρ + (2 * q) * t)).filter
          (badCond5 (2 * W))).card := by
    refine Finset.card_bij
      (i := fun k _ => ((2 * (a + k * q) + 1) * v) % (2 * W)) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      obtain ⟨hk5, hbad⟩ := hk
      refine ⟨?_, hbad⟩
      have hmem : ((2 * (a + k * q) + 1) * v) % (2 * W)
          ∈ (Finset.range 5).image
            (fun k => ((2 * (a + k * q) + 1) * v) % (2 * W)) :=
        Finset.mem_image.mpr ⟨k, hk5, rfl⟩
      rw [hST] at hmem
      exact hmem
    · intro k hk k' hk' h
      have hk5 : k < 5 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hk'5 : k' < 5 := Finset.mem_range.mp (Finset.mem_filter.mp hk').1
      exact hinj k k' hk5 hk'5 h
    · intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨hxT, hxbad⟩ := hx
      rw [← hST] at hxT
      obtain ⟨k, hk5, hkx⟩ := Finset.mem_image.mp hxT
      refine ⟨k, Finset.mem_filter.mpr ⟨hk5, ?_⟩, hkx⟩
      rw [hkx]
      exact hxbad
  rw [htr]
  -- 余集坏点计数 ∈ {1, 2}
  have hsub : ((Finset.range 5).image (fun t => ρ + (2 * q) * t)).filter
        (badCond5 (2 * W)) ⊆ {ρ, ρ + 4 * (2 * q)} := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxT, hxbad⟩ := hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hxT
    have ht5 : t < 5 := Finset.mem_range.mp ht
    have hxlt : ρ + (2 * q) * t < 2 * W := by
      have hmul : (2 * q) * t ≤ (2 * q) * 4 := Nat.mul_le_mul (le_refl _) (by omega)
      omega
    have hdisj := (hbad_iff _ hxlt).mp hxbad
    rw [Finset.mem_insert, Finset.mem_singleton]
    interval_cases t
    · exact Or.inl (by simp)
    · exfalso
      simp only [mul_one] at hdisj
      rcases hdisj with h | h <;> omega
    · exfalso
      rcases hdisj with h | h <;> omega
    · exfalso
      rcases hdisj with h | h <;> omega
    · exact Or.inr (by ring)
  have hge : 1 ≤ (((Finset.range 5).image (fun t => ρ + (2 * q) * t)).filter
      (badCond5 (2 * W))).card := by
    have hmem : ρ ∈ ((Finset.range 5).image (fun t => ρ + (2 * q) * t)).filter
        (badCond5 (2 * W)) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by norm_num),
        by simp⟩, ?_⟩
      exact (hbad_iff ρ (by omega)).mpr (Or.inl hρ)
    have := Finset.card_pos.mpr ⟨ρ, hmem⟩
    omega
  have hle : (((Finset.range 5).image (fun t => ρ + (2 * q) * t)).filter
      (badCond5 (2 * W))).card ≤ 2 := by
    calc (((Finset.range 5).image (fun t => ρ + (2 * q) * t)).filter
          (badCond5 (2 * W))).card
        ≤ ({ρ, ρ + 4 * (2 * q)} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ ({ρ + 4 * (2 * q)} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by rw [Finset.card_singleton]
  omega

/-- **F2 纤维计数**：`5 ∤ gcd(v, W)` 时杀手 `v` 在每条纤维中恰有
1 或 2 个坏点（点↔指标的双射 + `filter_bad_card_f2` 的余集计数）。 -/
theorem badF5_inter_fiber5_card_of_f2 {W v : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hf2 : ¬ 5 ∣ v.gcd W) {a : ℕ} (ha : a < W / 5) :
    (BadF5 W v ∩ fiber5 W a).card = 1 ∨ (BadF5 W v ∩ fiber5 W a).card = 2 := by
  classical
  have hq : 0 < W / 5 := Nat.div_pos (Nat.le_of_dvd hW h5) (by norm_num)
  have h5v : ¬ 5 ∣ v := fun h => hf2 (Nat.dvd_gcd h h5)
  have hidx : ∀ k : ℕ, (a + k * (W / 5) - a) / (W / 5) = k := by
    intro k
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hq]
  have htr : (BadF5 W v ∩ fiber5 W a).card
      = ((Finset.range 5).filter (fun k => badCond5 (2 * W)
          (((2 * (a + k * (W / 5)) + 1) * v) % (2 * W)))).card := by
    refine Finset.card_bij' (i := fun m _ => (m - a) / (W / 5))
      (j := fun k _ => a + k * (W / 5)) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_inter] at hm
      obtain ⟨k, hk5, rfl⟩ := mem_fiber5.mp hm.2
      have hbad := (mem_badF5.mp hm.1).2
      rw [Finset.mem_filter, hidx k]
      exact ⟨Finset.mem_range.mpr hk5, hbad⟩
    · intro k hk
      rw [Finset.mem_filter] at hk
      obtain ⟨hk5, hbad⟩ := hk
      have hk5 : k < 5 := Finset.mem_range.mp hk5
      rw [Finset.mem_inter]
      refine ⟨mem_badF5.mpr ⟨?_, hbad⟩, mem_fiber5.mpr ⟨k, hk5, rfl⟩⟩
      have h := fiber5_subset_range h5 ha (mem_fiber5.mpr ⟨k, hk5, rfl⟩)
      exact Finset.mem_range.mp h
    · intro m hm
      rw [Finset.mem_inter] at hm
      obtain ⟨k, hk5, rfl⟩ := mem_fiber5.mp hm.2
      rw [hidx k]
    · intro k _
      exact hidx k
  rw [htr]
  exact filter_bad_card_f2 hW h5 h5v

/-! ## 组装：纤维关联数恒等式与三情形定理 -/

/-- 纤维关联数：三杀手在纤维 `a` 上的坏点总数 = 纤维内逐点的
关联数（指示函数）之和。 -/
theorem sum_inter_fiber_card {W v₀ v₁ v₂ a : ℕ} :
    (BadF5 W v₀ ∩ fiber5 W a).card + (BadF5 W v₁ ∩ fiber5 W a).card
      + (BadF5 W v₂ ∩ fiber5 W a).card
    = ∑ x ∈ fiber5 W a, ((if x ∈ BadF5 W v₀ then 1 else 0)
        + (if x ∈ BadF5 W v₁ then 1 else 0)
        + (if x ∈ BadF5 W v₂ then 1 else 0)) := by
  classical
  have h : ∀ v : ℕ, (BadF5 W v ∩ fiber5 W a).card
      = ∑ x ∈ fiber5 W a, (if x ∈ BadF5 W v then 1 else 0) := by
    intro v
    rw [← Finset.card_filter]
    congr 1
    rw [Finset.filter_mem_eq_inter, Finset.inter_comm (BadF5 W v) (fiber5 W a)]
  rw [h v₀, h v₁, h v₂, Finset.sum_add_distrib, Finset.sum_add_distrib]

/-- **0-FC 情形（O1 的机制定理 I）**：覆盖且三个杀手全为 F2 型时，
三重交集为空。机制：三重交点所在纤维的关联数 `≥ 3 + 4 = 7`
（交点本身贡献 3、覆盖使纤维其余 4 点各贡献 ≥ 1），但 F2 纤维
计数使每纤维关联数 `≤ 2 + 2 + 2 = 6`——鸽笼矛盾。 -/
theorem triple_card_eq_zero_of_no_fc {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (h0 : ¬ 5 ∣ v₀.gcd W) (h1 : ¬ 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W) :
    (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card = 0 := by
  classical
  by_contra hne
  obtain ⟨m, hm⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  rw [Finset.mem_inter, Finset.mem_inter] at hm
  obtain ⟨⟨hm0, hm1⟩, hm2⟩ := hm
  have hmW : m < W := (mem_badF5.mp hm0).1
  have hq : 0 < W / 5 := Nat.div_pos (Nat.le_of_dvd hW h5) (by norm_num)
  set a := m % (W / 5) with ha_def
  have ha : a < W / 5 := Nat.mod_lt _ hq
  have hmfib : m ∈ fiber5 W a := mem_fiber5_self h5 hmW
  have hkm : (if m ∈ BadF5 W v₀ then (1 : ℕ) else 0)
      + (if m ∈ BadF5 W v₁ then 1 else 0) + (if m ∈ BadF5 W v₂ then 1 else 0)
      = 3 := by
    have e0 : (if m ∈ BadF5 W v₀ then (1 : ℕ) else 0) = 1 := if_pos hm0
    have e1 : (if m ∈ BadF5 W v₁ then (1 : ℕ) else 0) = 1 := if_pos hm1
    have e2 : (if m ∈ BadF5 W v₂ then (1 : ℕ) else 0) = 1 := if_pos hm2
    omega
  have h1x : ∀ x ∈ fiber5 W a, 1 ≤ (if x ∈ BadF5 W v₀ then (1 : ℕ) else 0)
      + (if x ∈ BadF5 W v₁ then 1 else 0)
      + (if x ∈ BadF5 W v₂ then 1 else 0) := by
    intro x hx
    have hxW : x < W := Finset.mem_range.mp (fiber5_subset_range h5 ha hx)
    have hxU : x ∈ BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ := by
      rw [hcov]
      exact Finset.mem_range.mpr hxW
    rw [Finset.mem_union, Finset.mem_union] at hxU
    have g0 : 0 ≤ (if x ∈ BadF5 W v₀ then (1 : ℕ) else 0) := Nat.zero_le _
    have g1 : 0 ≤ (if x ∈ BadF5 W v₁ then (1 : ℕ) else 0) := Nat.zero_le _
    have g2 : 0 ≤ (if x ∈ BadF5 W v₂ then (1 : ℕ) else 0) := Nat.zero_le _
    rcases hxU with (hx0 | hx1) | hx2
    · have e0 : (if x ∈ BadF5 W v₀ then (1 : ℕ) else 0) = 1 := if_pos hx0
      omega
    · have e1 : (if x ∈ BadF5 W v₁ then (1 : ℕ) else 0) = 1 := if_pos hx1
      omega
    · have e2 : (if x ∈ BadF5 W v₂ then (1 : ℕ) else 0) = 1 := if_pos hx2
      omega
  have hsumge : 7 ≤ ∑ x ∈ fiber5 W a, ((if x ∈ BadF5 W v₀ then (1 : ℕ) else 0)
      + (if x ∈ BadF5 W v₁ then 1 else 0)
      + (if x ∈ BadF5 W v₂ then 1 else 0)) := by
    have hsplit : (∑ x ∈ fiber5 W a, ((if x ∈ BadF5 W v₀ then (1 : ℕ) else 0)
          + (if x ∈ BadF5 W v₁ then 1 else 0)
          + (if x ∈ BadF5 W v₂ then 1 else 0)))
        = ((if m ∈ BadF5 W v₀ then (1 : ℕ) else 0)
          + (if m ∈ BadF5 W v₁ then 1 else 0)
          + (if m ∈ BadF5 W v₂ then 1 else 0))
        + ∑ x ∈ (fiber5 W a).erase m, ((if x ∈ BadF5 W v₀ then (1 : ℕ) else 0)
          + (if x ∈ BadF5 W v₁ then 1 else 0)
          + (if x ∈ BadF5 W v₂ then 1 else 0)) :=
      (Finset.add_sum_erase _ _ hmfib).symm
    have h3 : ∑ x ∈ (fiber5 W a).erase m, (1 : ℕ)
        ≤ ∑ x ∈ (fiber5 W a).erase m, ((if x ∈ BadF5 W v₀ then (1 : ℕ) else 0)
          + (if x ∈ BadF5 W v₁ then 1 else 0)
          + (if x ∈ BadF5 W v₂ then 1 else 0)) :=
      Finset.sum_le_sum (fun x hx => h1x x (Finset.mem_of_mem_erase hx))
    have h4 : ∑ x ∈ (fiber5 W a).erase m, (1 : ℕ) = 4 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem hmfib, fiber5_card hq,
        smul_eq_mul, mul_one]
    omega
  have hsumle : ∑ x ∈ fiber5 W a, ((if x ∈ BadF5 W v₀ then (1 : ℕ) else 0)
      + (if x ∈ BadF5 W v₁ then 1 else 0)
      + (if x ∈ BadF5 W v₂ then 1 else 0)) ≤ 6 := by
    rw [← sum_inter_fiber_card]
    have b0 := badF5_inter_fiber5_card_of_f2 hW h5 h0 ha
    have b1 := badF5_inter_fiber5_card_of_f2 hW h5 h1 ha
    have b2 := badF5_inter_fiber5_card_of_f2 hW h5 h2 ha
    omega
  omega

/-- **1-FC 情形（O1 的机制定理 II）**：恰一个 FC 杀手（且
`0 < v₀ < W`）加两个 F2 杀手时根本不可能覆盖——FC 坏集漏掉的
纤维在另两杀手处每点至多关联 2，而纤维有 5 点、覆盖要求全满。 -/
theorem not_cover_of_one_fc {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hfc : 5 ∣ v₀.gcd W) (hv0 : 0 < v₀) (hv0W : v₀ < W)
    (h1 : ¬ 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W) :
    BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ ≠ Finset.range W := by
  classical
  intro hcov
  have hq : 0 < W / 5 := Nat.div_pos (Nat.le_of_dvd hW h5) (by norm_num)
  have hgcdpos : 0 < v₀.gcd W := Nat.gcd_pos_of_pos_left W hv0
  have hg0lt : v₀.gcd W < W :=
    lt_of_le_of_lt (Nat.le_of_dvd hv0 (Nat.gcd_dvd_left v₀ W)) hv0W
  have hW'ge : 2 ≤ W / v₀.gcd W := by
    have h1' : 0 < W / v₀.gcd W :=
      Nat.div_pos (Nat.le_of_dvd hW (Nat.gcd_dvd_right v₀ W)) hgcdpos
    have h2' : W / v₀.gcd W ≠ 1 := by
      intro hEq
      have h3 : W = v₀.gcd W * (W / v₀.gcd W) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₀ W)).symm
      rw [hEq, mul_one] at h3
      omega
    omega
  have hg0 : 2 * (v₀.gcd W) ≤ W := by
    have h3 : W = v₀.gcd W * (W / v₀.gcd W) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₀ W)).symm
    have h4 : v₀.gcd W * 2 ≤ v₀.gcd W * (W / v₀.gcd W) :=
      Nat.mul_le_mul (le_refl _) hW'ge
    omega
  have hcard0 : (BadF5 W v₀).card < W := by
    have h5eq := five_mul_badF5_card (v := v₀) hW
    have hb := (e5Of_bounds (v := v₀) hW).2
    have hg0z : (2 : ℤ) * (v₀.gcd W : ℤ) ≤ (W : ℤ) := by exact_mod_cast hg0
    have hWz : (0 : ℤ) < (W : ℤ) := by exact_mod_cast hW
    have hge : (v₀.gcd W : ℤ) * e5Of W v₀ ≤ (v₀.gcd W : ℤ) * 4 :=
      mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg _)
    have hlt : ((BadF5 W v₀).card : ℤ) < (W : ℤ) := by omega
    exact_mod_cast hlt
  obtain ⟨m, hmW, hm0⟩ : ∃ m, m < W ∧ m ∉ BadF5 W v₀ := by
    by_contra hcon
    push Not at hcon
    have hsub : Finset.range W ⊆ BadF5 W v₀ := by
      intro x hx
      exact hcon x (Finset.mem_range.mp hx)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    omega
  set a := m % (W / 5) with ha_def
  have ha : a < W / 5 := Nat.mod_lt _ hq
  have hmfib : m ∈ fiber5 W a := mem_fiber5_self h5 hmW
  have hma : (m ∈ BadF5 W v₀ ↔ a ∈ BadF5 W v₀) :=
    badF5_fiber_const_of_fc hW h5 hfc ha hmfib
  have hsub : fiber5 W a ⊆ (BadF5 W v₁ ∩ fiber5 W a)
      ∪ (BadF5 W v₂ ∩ fiber5 W a) := by
    intro x hx
    have hxW : x < W := Finset.mem_range.mp (fiber5_subset_range h5 ha hx)
    have hxU : x ∈ BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ := by
      rw [hcov]
      exact Finset.mem_range.mpr hxW
    have hx0 : x ∉ BadF5 W v₀ := by
      have hxa : (x ∈ BadF5 W v₀ ↔ a ∈ BadF5 W v₀) :=
        badF5_fiber_const_of_fc hW h5 hfc ha hx
      intro hx0
      exact hm0 (hma.mpr (hxa.mp hx0))
    rw [Finset.mem_union, Finset.mem_union] at hxU
    rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter]
    rcases hxU with (h | h) | h
    · exact absurd h hx0
    · exact Or.inl ⟨h, hx⟩
    · exact Or.inr ⟨h, hx⟩
  have hcard := Finset.card_le_card hsub
  have hu := Finset.card_union_le (BadF5 W v₁ ∩ fiber5 W a)
    (BadF5 W v₂ ∩ fiber5 W a)
  rw [fiber5_card hq] at hcard
  have b1 := badF5_inter_fiber5_card_of_f2 hW h5 h1 ha
  have b2 := badF5_inter_fiber5_card_of_f2 hW h5 h2 ha
  omega

/-- **2-FC 纤维覆盖**：覆盖 + 两 FC + 一 F2 时，每个纤维基点
`a < W/5` 至少属于一个 FC 坏集（否则整条纤维只能由 F2 杀手
覆盖，而它每纤维至多 2 个坏点 `< 5`）。 -/
theorem fc_pair_fiber_cover_of_two_fc {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (h5 : 5 ∣ W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (hfc0 : 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W)
    {a : ℕ} (ha : a < W / 5) :
    a ∈ BadF5 W v₀ ∨ a ∈ BadF5 W v₁ := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hna0, hna1⟩ := hcon
  have hq : 0 < W / 5 := Nat.div_pos (Nat.le_of_dvd hW h5) (by norm_num)
  have hsub : fiber5 W a ⊆ BadF5 W v₂ := by
    intro x hx
    have hxW : x < W := Finset.mem_range.mp (fiber5_subset_range h5 ha hx)
    have hxU : x ∈ BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ := by
      rw [hcov]
      exact Finset.mem_range.mpr hxW
    have hx0 : x ∉ BadF5 W v₀ :=
      fun h => hna0 ((badF5_fiber_const_of_fc hW h5 hfc0 ha hx).mp h)
    have hx1 : x ∉ BadF5 W v₁ :=
      fun h => hna1 ((badF5_fiber_const_of_fc hW h5 hfc1 ha hx).mp h)
    rw [Finset.mem_union, Finset.mem_union] at hxU
    rcases hxU with (h | h) | h
    · exact absurd h hx0
    · exact absurd h hx1
    · exact h
  have hinter : BadF5 W v₂ ∩ fiber5 W a = fiber5 W a :=
    Finset.inter_eq_right.mpr hsub
  have b2 := badF5_inter_fiber5_card_of_f2 hW h5 h2 ha
  rw [hinter, fiber5_card hq] at b2
  omega

/-- **2-FC 情形（O1 的机制定理 III）**：覆盖 + 两 FC + 一 F2 时，
`Ω₀₁₂ = 0 ⟺ 两 FC 坏集不交`。⟸ 是子集论证；⟹：共享点纤维内
F2 杀手至少 1 个坏点，该点经 FC 恒常性同属两 FC 坏集——即为
三重交点。于是 O1 在此情形的全部剩余内容 = 两 FC 坏集不交。 -/
theorem triple_card_eq_zero_iff_of_two_fc {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (h5 : 5 ∣ W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (hfc0 : 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W) :
    (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card = 0
      ↔ (BadF5 W v₀ ∩ BadF5 W v₁).card = 0 := by
  classical
  have hq : 0 < W / 5 := Nat.div_pos (Nat.le_of_dvd hW h5) (by norm_num)
  constructor
  · intro htri
    by_contra hne
    obtain ⟨m, hm⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    have hm01 := Finset.mem_inter.mp hm
    have hmW : m < W := (mem_badF5.mp hm01.1).1
    set a := m % (W / 5) with ha_def
    have ha : a < W / 5 := Nat.mod_lt _ hq
    have hmfib : m ∈ fiber5 W a := mem_fiber5_self h5 hmW
    have ha01 : a ∈ BadF5 W v₀ ∧ a ∈ BadF5 W v₁ :=
      ⟨(badF5_fiber_const_of_fc hW h5 hfc0 ha hmfib).mp hm01.1,
        (badF5_fiber_const_of_fc hW h5 hfc1 ha hmfib).mp hm01.2⟩
    obtain ⟨x, hx⟩ : ∃ x, x ∈ BadF5 W v₂ ∩ fiber5 W a := by
      have b2 := badF5_inter_fiber5_card_of_f2 hW h5 h2 ha
      have hpos : 0 < (BadF5 W v₂ ∩ fiber5 W a).card := by omega
      exact Finset.card_pos.mp hpos
    have hx2 := Finset.mem_inter.mp hx
    have hx0 : x ∈ BadF5 W v₀ :=
      (badF5_fiber_const_of_fc hW h5 hfc0 ha hx2.2).mpr ha01.1
    have hx1 : x ∈ BadF5 W v₁ :=
      (badF5_fiber_const_of_fc hW h5 hfc1 ha hx2.2).mpr ha01.2
    have hxtri : x ∈ BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂ :=
      Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hx0, hx1⟩, hx2.1⟩
    have hpos : 0 < (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card :=
      Finset.card_pos.mpr ⟨x, hxtri⟩
    omega
  · intro hpair
    have hsub : BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂
        ⊆ BadF5 W v₀ ∩ BadF5 W v₁ := by
      intro x hx
      rw [Finset.mem_inter, Finset.mem_inter] at hx
      rw [Finset.mem_inter]
      exact ⟨hx.1.1, hx.1.2⟩
    have hle := Finset.card_le_card hsub
    rw [hpair] at hle
    exact Nat.eq_zero_of_le_zero hle

/-- FC 对纤维提升的并集基数下界（覆盖 + 两 FC + 一 F2）。 -/
theorem fc_pair_union_card_ge {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (hfc0 : 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W) :
    W / 5 ≤ (((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
      ∪ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁))).card := by
  classical
  have hsub : Finset.range (W / 5) ⊆ ((Finset.range (W / 5)).filter
        (fun a => a ∈ BadF5 W v₀))
      ∪ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁)) := by
    intro a ha
    have ha5 : a < W / 5 := Finset.mem_range.mp ha
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases fc_pair_fiber_cover_of_two_fc hW h5 hcov hfc0 hfc1 h2 ha5 with h | h
    · exact Or.inl ⟨ha, h⟩
    · exact Or.inr ⟨ha, h⟩
  have h := Finset.card_le_card hsub
  rwa [Finset.card_range] at h

/-- 计数→缺陷和（下界版）：纤维提升总和 `≥ W/5 + c` 蕴含
`g₀e₀ + g₁e₁ ≥ W + 25c`（经 `badF5_card_eq_five_mul_filter_of_fc`
与失败方程 `five_mul_badF5_card` 换算）。 -/
theorem fc_pair_sum_ge_of_cards {W v₀ v₁ c : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hfc0 : 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W)
    (hsum : W / 5 + c ≤ ((Finset.range (W / 5)).filter
        (fun a => a ∈ BadF5 W v₀)).card
      + ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁)).card) :
    (W : ℤ) + 25 * (c : ℤ)
      ≤ (v₀.gcd W : ℤ) * e5Of W v₀ + (v₁.gcd W : ℤ) * e5Of W v₁ := by
  have e0 := badF5_card_eq_five_mul_filter_of_fc hW h5 hfc0
  have e1 := badF5_card_eq_five_mul_filter_of_fc hW h5 hfc1
  have f0 := five_mul_badF5_card (v := v₀) hW
  have f1 := five_mul_badF5_card (v := v₁) hW
  have hW5 : W = 5 * (W / 5) := (Nat.mul_div_cancel' h5).symm
  have e0z : ((BadF5 W v₀).card : ℤ) = 5 * (((Finset.range (W / 5)).filter
      (fun a => a ∈ BadF5 W v₀)).card : ℤ) := by exact_mod_cast e0
  have e1z : ((BadF5 W v₁).card : ℤ) = 5 * (((Finset.range (W / 5)).filter
      (fun a => a ∈ BadF5 W v₁)).card : ℤ) := by exact_mod_cast e1
  have hsumz : ((W / 5 : ℕ) : ℤ) + (c : ℤ) ≤ (((Finset.range (W / 5)).filter
      (fun a => a ∈ BadF5 W v₀)).card : ℤ) + (((Finset.range (W / 5)).filter
      (fun a => a ∈ BadF5 W v₁)).card : ℤ) := by exact_mod_cast hsum
  have hW5z : (W : ℤ) = 5 * ((W / 5 : ℕ) : ℤ) := by exact_mod_cast hW5
  omega

/-- 计数→缺陷和（等号版）：纤维提升总和 `= W/5` 蕴含
`g₀e₀ + g₁e₁ = W`。 -/
theorem fc_pair_sum_eq_of_cards {W v₀ v₁ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hfc0 : 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W)
    (hsum : ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀)).card
      + ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁)).card
      = W / 5) :
    (v₀.gcd W : ℤ) * e5Of W v₀ + (v₁.gcd W : ℤ) * e5Of W v₁ = (W : ℤ) := by
  have e0 := badF5_card_eq_five_mul_filter_of_fc hW h5 hfc0
  have e1 := badF5_card_eq_five_mul_filter_of_fc hW h5 hfc1
  have f0 := five_mul_badF5_card (v := v₀) hW
  have f1 := five_mul_badF5_card (v := v₁) hW
  have hW5 : W = 5 * (W / 5) := (Nat.mul_div_cancel' h5).symm
  have e0z : ((BadF5 W v₀).card : ℤ) = 5 * (((Finset.range (W / 5)).filter
      (fun a => a ∈ BadF5 W v₀)).card : ℤ) := by exact_mod_cast e0
  have e1z : ((BadF5 W v₁).card : ℤ) = 5 * (((Finset.range (W / 5)).filter
      (fun a => a ∈ BadF5 W v₁)).card : ℤ) := by exact_mod_cast e1
  have hsumz : (((Finset.range (W / 5)).filter
      (fun a => a ∈ BadF5 W v₀)).card : ℤ) + (((Finset.range (W / 5)).filter
      (fun a => a ∈ BadF5 W v₁)).card : ℤ) = ((W / 5 : ℕ) : ℤ) := by
    exact_mod_cast hsum
  have hW5z : (W : ℤ) = 5 * ((W / 5 : ℕ) : ℤ) := by exact_mod_cast hW5
  omega

/-- **2-FC 覆盖 ⟹ `g₀e₀ + g₁e₁ ≥ W`**（纤维覆盖的计数形式；
失败方程只给 `≥ W` 的弱形式还需 F2 的 `g₂e₂ ≤ 0`——此处纯由
FC 对纤维论证得到，与失败方程无关）。 -/
theorem fc_pair_sum_ge_of_two_fc {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (hfc0 : 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W) :
    (W : ℤ) ≤ (v₀.gcd W : ℤ) * e5Of W v₀ + (v₁.gcd W : ℤ) * e5Of W v₁ := by
  have hunion := fc_pair_union_card_ge hW h5 hcov hfc0 hfc1 h2
  have hUI := Finset.card_union_add_card_inter
    ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
    ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁))
  have hsum : W / 5 + 0 ≤ ((Finset.range (W / 5)).filter
        (fun a => a ∈ BadF5 W v₀)).card
      + ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁)).card := by
    omega
  have h := fc_pair_sum_ge_of_cards hW h5 hfc0 hfc1 hsum
  simpa using h

/-- **2-FC + O1 ⟹ `g₀e₀ + g₁e₁ = W`**：O1（三重交集空）⟺ FC 对
不交（`triple_card_eq_zero_iff_of_two_fc`），不交 + 纤维覆盖
⟹ 提升总和恰 `W/5` ⟹ 缺陷和恰 `W`。即：2-FC 覆盖构型满足 O1
当且仅当它是「精确纤维平铺 + F2 填充」。 -/
theorem fc_pair_sum_eq_of_two_fc_o1 {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (hfc0 : 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W)
    (htri : (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card = 0) :
    (v₀.gcd W : ℤ) * e5Of W v₀ + (v₁.gcd W : ℤ) * e5Of W v₁ = (W : ℤ) := by
  classical
  have hpair : (BadF5 W v₀ ∩ BadF5 W v₁).card = 0 :=
    (triple_card_eq_zero_iff_of_two_fc hW h5 hcov hfc0 hfc1 h2).mp htri
  have hdisjA : Disjoint ((Finset.range (W / 5)).filter
        (fun a => a ∈ BadF5 W v₀))
      ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁)) := by
    rw [Finset.disjoint_left]
    intro a ha0 ha1
    have ha0' := (Finset.mem_filter.mp ha0).2
    have ha1' := (Finset.mem_filter.mp ha1).2
    have hmem : a ∈ BadF5 W v₀ ∩ BadF5 W v₁ :=
      Finset.mem_inter.mpr ⟨ha0', ha1'⟩
    have hpos : 0 < (BadF5 W v₀ ∩ BadF5 W v₁).card :=
      Finset.card_pos.mpr ⟨a, hmem⟩
    omega
  have hge2 := fc_pair_union_card_ge hW h5 hcov hfc0 hfc1 h2
  rw [Finset.card_union_of_disjoint hdisjA] at hge2
  have hsub2 : ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
      ∪ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁))
      ⊆ Finset.range (W / 5) := by
    intro a ha
    simp only [Finset.mem_union, Finset.mem_filter] at ha
    rcases ha with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
  have hle2 := Finset.card_le_card hsub2
  rw [Finset.card_range, Finset.card_union_of_disjoint hdisjA] at hle2
  exact fc_pair_sum_eq_of_cards hW h5 hfc0 hfc1 (le_antisymm hle2 hge2)

/-- **2-FC + 三重交集非空 ⟹ `g₀e₀ + g₁e₁ ≥ W + 25`**：三重交点
的纤维是两 FC 提升的公共纤维（交集基数 ≥ 1），与纤维覆盖联立
得提升总和 `≥ W/5 + 1`。与等号版对照：2-FC 覆盖构型的缺陷和
要么恰 `W`（O1 成立），要么 `≥ W + 25`（O1 失败）——无中间地带。 -/
theorem fc_pair_sum_ge25_of_two_fc_triple_pos {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (h5 : 5 ∣ W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (hfc0 : 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W)
    (htri : 0 < (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card) :
    (W : ℤ) + 25 ≤ (v₀.gcd W : ℤ) * e5Of W v₀
      + (v₁.gcd W : ℤ) * e5Of W v₁ := by
  classical
  have hq : 0 < W / 5 := Nat.div_pos (Nat.le_of_dvd hW h5) (by norm_num)
  obtain ⟨m, hm⟩ := Finset.card_pos.mp htri
  rw [Finset.mem_inter, Finset.mem_inter] at hm
  obtain ⟨⟨hm0, hm1⟩, -⟩ := hm
  have hmW : m < W := (mem_badF5.mp hm0).1
  set a := m % (W / 5) with ha_def
  have ha : a < W / 5 := Nat.mod_lt _ hq
  have hmfib : m ∈ fiber5 W a := mem_fiber5_self h5 hmW
  have ha0 : a ∈ BadF5 W v₀ :=
    (badF5_fiber_const_of_fc hW h5 hfc0 ha hmfib).mp hm0
  have ha1 : a ∈ BadF5 W v₁ :=
    (badF5_fiber_const_of_fc hW h5 hfc1 ha hmfib).mp hm1
  have hinter : 1 ≤ (((Finset.range (W / 5)).filter
        (fun a => a ∈ BadF5 W v₀))
      ∩ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁))).card := by
    have hmem : a ∈ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
        ∩ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁)) :=
      Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, ha0⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, ha1⟩⟩
    have hpos := Finset.card_pos.mpr ⟨a, hmem⟩
    omega
  have hunion := fc_pair_union_card_ge hW h5 hcov hfc0 hfc1 h2
  have hUI := Finset.card_union_add_card_inter
    ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
    ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁))
  have hsum : W / 5 + 1 ≤ ((Finset.range (W / 5)).filter
        (fun a => a ∈ BadF5 W v₀)).card
      + ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁)).card := by
    omega
  have h := fc_pair_sum_ge_of_cards hW h5 hfc0 hfc1 hsum
  simpa using h
