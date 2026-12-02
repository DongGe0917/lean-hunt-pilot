/-
# Lonely Runner — k=4 支 (ii) 的 2-FC 层：缺陷恒等式、mod 4 同余层与 ×2 下降（里程碑 28）

支 (ii) 在 FC0（M25/M26）与 1-FC（M27）关闭后，前沿只剩
**2-FC 层**：覆盖 + 两 FC + 一 F2 时 (★) ⟺ `4 ∣ t + |Bad₂|`
（M24 `two_fc_four_dvd_iff`），残余 = 在 gcd=1 + 非退化 + 互异
下证此式。本文件把三条路线的可形式化层全部落地：

- **路线 (2) 钉死**：缺陷和与 `t` 的精确关系
  `g₀e₀ + g₁e₁ = W + 25t`（`fc_pair_defect_sum_eq`)——M20
  台阶定理（`= W` 或 `≥ W + 25`）的恒等式化；随之
  `t ≡ g₀e₀ + g₁e₁ − W (mod 4)`（`two_fc_t_mod_four`、
  `four_dvd_t_iff_four_dvd_defect`)。
- **路线 (1) 算术层**：`|BadF5 W v| ≡ 2W + g·e5Of (mod 4)`
  （`badF5_card_sub_mod_four`，由 `5|Bad| = 2W + g·e5Of`
  与 `5 ≡ 1 (mod 4)`)；与缩放恒等式 `badF5_card_eq`
  （`|Bad₂| = g₂·|Bset5 W'₂ v'₂|`，K4 已有）合并得
  **(★) 的类型和形**：`4 ∣ R ⟺ 4 ∣ W + Σᵢ gᵢeᵢ`
  （`two_fc_four_dvd_iff_type_sum`)。
- **下降引理**：`m ∈ BadF5 (2W) (2v) ⟺ m % W ∈ BadF5 W v`
  （`mem_badF5_two_mul`)，基数倍增 `badF5_card_two_mul`
  与覆盖下降 `cover_two_mul_iff`——全偶构型的半化保持
  覆盖（探针 Part D：1,104 例全量验证的定理形）。

**未关闭（如实记录）**：残余的两个子命题仍是模式层问题——
探针（`notes/probe_m28*.py`，W ≤ 90 裸普查 2,976 个 2-FC
覆盖 + H2 人群 310 例）显示 `4 ∣ t` 与 `4 ∣ |Bad₂|` 在
原始（gcd=1）覆盖中**分别**成立，但纯类型影子（Part E：
类型 + 原始性影子仍有 701,440 个违例组合）与并覆盖对偶
（Part T2）都不足以强制，须点级覆盖输入；详见进展-28 的
残余命名 **K4-1d-T** / **K4-1d-B**。主定理维持 v12，
假设 (ii) 全程未使用。
-/

import LonelyRunner.K4Even
import LonelyRunner.K4Sect
import LonelyRunner.Counting

namespace LonelyRunner

/-- **2-FC 缺陷和恒等式（等号版）**：覆盖 + 两 FC + 一 F2 时
`g₀e₀ + g₁e₁ = W + 25t`，`t = |Ã₀ ∩ Ã₁|`。纤维覆盖给出
`|Ã₀| + |Ã₁| = W/5 + t`（并集恰为 `range (W/5)`），再经
`badF5_card_eq_five_mul_filter_of_fc` 与 `five_mul_badF5_card`
换算。M20 台阶定理由此精确化为以 `t` 为步长的恒等式。 -/
theorem fc_pair_defect_sum_eq {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (hfc0 : 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W) :
    (v₀.gcd W : ℤ) * e5Of W v₀ + (v₁.gcd W : ℤ) * e5Of W v₁
      = (W : ℤ) + 25 * ((((Finset.range (W / 5)).filter
          (fun a => a ∈ BadF5 W v₀))
        ∩ ((Finset.range (W / 5)).filter
          (fun a => a ∈ BadF5 W v₁))).card : ℤ) := by
  classical
  have hge := fc_pair_union_card_ge hW h5 hcov hfc0 hfc1 h2
  have hsub : ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
        ∪ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁))
      ⊆ Finset.range (W / 5) := by
    intro a ha
    simp only [Finset.mem_union, Finset.mem_filter] at ha
    rcases ha with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
  have hle := Finset.card_le_card hsub
  rw [Finset.card_range] at hle
  have hunion : (((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
        ∪ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁))).card
      = W / 5 := le_antisymm hle hge
  have hUI := Finset.card_union_add_card_inter
    ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
    ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁))
  rw [hunion] at hUI
  have e0 := badF5_card_eq_five_mul_filter_of_fc hW h5 hfc0
  have e1 := badF5_card_eq_five_mul_filter_of_fc hW h5 hfc1
  have f0 := five_mul_badF5_card (v := v₀) hW
  have f1 := five_mul_badF5_card (v := v₁) hW
  have hW5 : W = 5 * (W / 5) := (Nat.mul_div_cancel' h5).symm
  have e0z : ((BadF5 W v₀).card : ℤ) = 5 * (((Finset.range (W / 5)).filter
      (fun a => a ∈ BadF5 W v₀)).card : ℤ) := by exact_mod_cast e0
  have e1z : ((BadF5 W v₁).card : ℤ) = 5 * (((Finset.range (W / 5)).filter
      (fun a => a ∈ BadF5 W v₁)).card : ℤ) := by exact_mod_cast e1
  have hUIz : ((W / 5 : ℕ) : ℤ) + ((((Finset.range (W / 5)).filter
        (fun a => a ∈ BadF5 W v₀))
      ∩ ((Finset.range (W / 5)).filter
        (fun a => a ∈ BadF5 W v₁))).card : ℤ)
      = (((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀)).card : ℤ)
        + (((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁)).card : ℤ) := by
    exact_mod_cast hUI
  have hW5z : (W : ℤ) = 5 * ((W / 5 : ℕ) : ℤ) := by exact_mod_cast hW5
  omega

/-- **t 的 mod 4 同余（缺陷形）**：`t ≡ g₀e₀ + g₁e₁ − W (mod 4)`
（由缺陷恒等式 `25t = Σge − W` 与 `25 ≡ 1 (mod 4)`）。 -/
theorem two_fc_t_mod_four {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (hfc0 : 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W) :
    (4 : ℤ) ∣ ((((Finset.range (W / 5)).filter
          (fun a => a ∈ BadF5 W v₀))
        ∩ ((Finset.range (W / 5)).filter
          (fun a => a ∈ BadF5 W v₁))).card : ℤ)
      - ((v₀.gcd W : ℤ) * e5Of W v₀ + (v₁.gcd W : ℤ) * e5Of W v₁
          - (W : ℤ)) := by
  have h := fc_pair_defect_sum_eq hW h5 hcov hfc0 hfc1 h2
  exact ⟨-6 * ((((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
    ∩ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁))).card : ℤ),
    by omega⟩

/-- **`4 ∣ t` 的缺陷判据**：`4 ∣ t ⟺ 4 ∣ g₀e₀ + g₁e₁ − W`
（`25t` 与 `t` 在 mod 4 下同余）。K4-1d-T 的算术等价形。 -/
theorem four_dvd_t_iff_four_dvd_defect {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (h5 : 5 ∣ W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (hfc0 : 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W) :
    (4 : ℤ) ∣ ((((Finset.range (W / 5)).filter
          (fun a => a ∈ BadF5 W v₀))
        ∩ ((Finset.range (W / 5)).filter
          (fun a => a ∈ BadF5 W v₁))).card : ℤ)
      ↔ (4 : ℤ) ∣ ((v₀.gcd W : ℤ) * e5Of W v₀
          + (v₁.gcd W : ℤ) * e5Of W v₁ - (W : ℤ)) := by
  have h := fc_pair_defect_sum_eq hW h5 hcov hfc0 hfc1 h2
  have h25 : (v₀.gcd W : ℤ) * e5Of W v₀ + (v₁.gcd W : ℤ) * e5Of W v₁
      - (W : ℤ)
      = 25 * ((((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
          ∩ ((Finset.range (W / 5)).filter
            (fun a => a ∈ BadF5 W v₁))).card : ℤ) := by omega
  constructor
  · intro hT
    obtain ⟨k, hk⟩ := hT
    rw [h25]
    exact ⟨25 * k, by rw [hk]; ring⟩
  · intro hD
    obtain ⟨k, hk⟩ := hD
    rw [h25] at hk
    exact ⟨k - 6 * ((((Finset.range (W / 5)).filter
        (fun a => a ∈ BadF5 W v₀))
      ∩ ((Finset.range (W / 5)).filter
        (fun a => a ∈ BadF5 W v₁))).card : ℤ), by omega⟩

/-- **坏集基数的 mod 4 算术影子**：`|BadF5 W v| ≡ 2W + g·e5Of
(mod 4)`（由 `5|Bad| = 2W + g·e5Of` 与 `5 ≡ 1 (mod 4)`：
`|Bad| − (2W + g·e5Of) = −4|Bad|`）。 -/
theorem badF5_card_sub_mod_four {W v : ℕ} (hW : 0 < W) :
    (4 : ℤ) ∣ ((BadF5 W v).card : ℤ)
      - (2 * (W : ℤ) + (v.gcd W : ℤ) * e5Of W v) := by
  have h := five_mul_badF5_card (v := v) hW
  exact ⟨-((BadF5 W v).card : ℤ), by omega⟩

/-- **2-FC 层 (★) 的类型和形**：覆盖 + 两 FC + 一 F2 时
`4 ∣ R ⟺ 4 ∣ W + Σᵢ gᵢeᵢ`——(★) 的 mod 4 分量在 2-FC 层
恰等于三杀手 e-型和的同余（经缺陷恒等式与坏集 mod 4 影子）。
与 `two_fc_four_dvd_iff` 的几何形 `4 ∣ t + |Bad₂|` 并列：
两形等价，剩余内容是纯粹的型实现问题（见进展-28）。 -/
theorem two_fc_four_dvd_iff_type_sum {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (h5 : 5 ∣ W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (hfc0 : 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W) :
    (4 : ℤ) ∣ R5 W v₀ v₁ v₂
      ↔ (4 : ℤ) ∣ ((W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
          + (v₁.gcd W : ℤ) * e5Of W v₁
          + (v₂.gcd W : ℤ) * e5Of W v₂) := by
  rw [two_fc_R5_eq hW h5 hcov hfc0 hfc1 h2]
  have h1 := fc_pair_defect_sum_eq hW h5 hcov hfc0 hfc1 h2
  have h2' := five_mul_badF5_card (v := v₂) hW
  omega

/-- **坏性 ×2 缩放（剩余层）**：`2W` 层 `(2v)` 的坏性
⟺ `W` 层在 `m % W` 处的坏性（经 `badCond5_p_mul` 的
`p = 2` 缩放 + `2m+1 ≡ 2(m % W)+1 (mod 2W)` 的同余）。 -/
theorem badCond5_double_iff {W v : ℕ} (hW : 0 < W) (m : ℕ) :
    badCond5 (2 * (2 * W)) (((2 * m + 1) * (2 * v)) % (2 * (2 * W)))
      ↔ badCond5 (2 * W) (((2 * (m % W) + 1) * v) % (2 * W)) := by
  have hmod : ((2 * m + 1) * v) % (2 * W)
      = ((2 * (m % W) + 1) * v) % (2 * W) := by
    have hdecomp : 2 * m + 1
        = (2 * (m % W) + 1) + (2 * W) * (m / W) := by
      conv_lhs => rw [← Nat.div_add_mod m W]
      ring
    have e1 : (2 * m + 1) * v
        = (2 * (m % W) + 1) * v + (2 * W) * ((m / W) * v) := by
      rw [hdecomp]; ring
    rw [e1, Nat.add_mul_mod_self_left]
  have e2 : (2 * m + 1) * (2 * v) = (2 * (2 * m + 1)) * v := by ring
  rw [e2]
  have h := badCond5_p_mul (p := 2) (W := 2 * W) (s := 2 * m + 1) (v := v)
    (by norm_num) (by omega) ⟨W, rfl⟩
  have hW2 : (2 * W) / 2 = W := by omega
  rw [hW2] at h
  rwa [hmod] at h

/-- **坏集 ×2 缩放（成员层）**：`m ∈ BadF5 (2W) (2v)`
⟺ `m % W ∈ BadF5 W v`（`m < 2W`)。 -/
theorem mem_badF5_two_mul {W v : ℕ} (hW : 0 < W) {m : ℕ} (hm : m < 2 * W) :
    m ∈ BadF5 (2 * W) (2 * v) ↔ m % W ∈ BadF5 W v := by
  rw [mem_badF5, mem_badF5]
  exact ⟨fun h => ⟨Nat.mod_lt m hW, (badCond5_double_iff hW m).mp h.2⟩,
    fun h => ⟨hm, (badCond5_double_iff hW m).mpr h.2⟩⟩

/-- **坏集 ×2 缩放（基数层）**：`|BadF5 (2W) (2v)| = 2·|BadF5 W v|`
（每条 `W`-纤维恰复制两份，`card_filter_mod_fiber`)。 -/
theorem badF5_card_two_mul {W v : ℕ} (hW : 0 < W) :
    (BadF5 (2 * W) (2 * v)).card = 2 * (BadF5 W v).card := by
  classical
  have hset : BadF5 (2 * W) (2 * v)
      = (Finset.range (2 * W)).filter
          (fun m => badCond5 (2 * W) (((2 * (m % W) + 1) * v) % (2 * W))) := by
    ext m
    simp only [mem_badF5, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hm, hb⟩
      exact ⟨hm, (badCond5_double_iff hW m).mp hb⟩
    · rintro ⟨hm, hb⟩
      exact ⟨hm, (badCond5_double_iff hW m).mpr hb⟩
  calc (BadF5 (2 * W) (2 * v)).card
      = ((Finset.range (2 * W)).filter
          (fun m => badCond5 (2 * W)
            (((2 * (m % W) + 1) * v) % (2 * W)))).card := by rw [hset]
    _ = 2 * ((Finset.range W).filter
          (fun r => badCond5 (2 * W)
            (((2 * r + 1) * v) % (2 * W)))).card :=
        card_filter_mod_fiber
          (P := fun σ => badCond5 (2 * W) ((σ * v) % (2 * W))) hW 2
    _ = 2 * (BadF5 W v).card := rfl

/-- **覆盖的 ×2 下降/提升**：三元组在 `2W` 处覆盖 ⟺ 在 `W`
处覆盖。全偶构型的半化保持覆盖、且基数层 `t`、`|Bad₂|`
同步倍增（`badF5_card_two_mul`)——探针 Part D（1,104 例）
的定理形；¬(★) 的全偶逃逸口由此与低层失败逐级对应。 -/
theorem cover_two_mul_iff {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) :
    (BadF5 (2 * W) (2 * v₀) ∪ BadF5 (2 * W) (2 * v₁)
        ∪ BadF5 (2 * W) (2 * v₂) = Finset.range (2 * W))
      ↔ (BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W) := by
  classical
  constructor
  · intro h
    ext x
    simp only [Finset.mem_union, Finset.mem_range]
    constructor
    · rintro ((h0 | h1) | h2)
      · exact (mem_badF5.mp h0).1
      · exact (mem_badF5.mp h1).1
      · exact (mem_badF5.mp h2).1
    · intro hx
      have hx2 : x < 2 * W := by omega
      have hmem : x ∈ BadF5 (2 * W) (2 * v₀) ∪ BadF5 (2 * W) (2 * v₁)
          ∪ BadF5 (2 * W) (2 * v₂) := by
        rw [h]; exact Finset.mem_range.mpr hx2
      simp only [Finset.mem_union] at hmem
      rcases hmem with ((h0 | h1) | h2)
      · have h0' : x ∈ BadF5 W v₀ := by
          have h0'' := (mem_badF5_two_mul hW hx2).mp h0
          rwa [Nat.mod_eq_of_lt hx] at h0''
        exact Or.inl (Or.inl h0')
      · have h1' : x ∈ BadF5 W v₁ := by
          have h1'' := (mem_badF5_two_mul hW hx2).mp h1
          rwa [Nat.mod_eq_of_lt hx] at h1''
        exact Or.inl (Or.inr h1')
      · have h2' : x ∈ BadF5 W v₂ := by
          have h2'' := (mem_badF5_two_mul hW hx2).mp h2
          rwa [Nat.mod_eq_of_lt hx] at h2''
        exact Or.inr h2'
  · intro h
    ext m
    simp only [Finset.mem_union, Finset.mem_range]
    constructor
    · rintro ((h0 | h1) | h2)
      · exact (mem_badF5.mp h0).1
      · exact (mem_badF5.mp h1).1
      · exact (mem_badF5.mp h2).1
    · intro hm
      have hmem : m % W ∈ BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ := by
        rw [h]; exact Finset.mem_range.mpr (Nat.mod_lt m hW)
      simp only [Finset.mem_union] at hmem
      rcases hmem with ((h0 | h1) | h2)
      · exact Or.inl (Or.inl ((mem_badF5_two_mul hW hm).mpr h0))
      · exact Or.inl (Or.inr ((mem_badF5_two_mul hW hm).mpr h1))
      · exact Or.inr ((mem_badF5_two_mul hW hm).mpr h2)

end LonelyRunner
