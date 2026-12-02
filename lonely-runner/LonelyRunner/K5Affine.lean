/-
# Lonely Runner — k=5：仿射计数关闭 + S' 重叠约化（里程碑 46）

对应进展-46.md。承接进展-45 §3/§5 的约化链：

1. **`K5AffineCount6` 关闭**（`k5AffineCount6_holds`）：仿射命中
   计数 `#{j < 6 : (q + j·v) % 6 = c}` = `gcd(v, 6)`（可解时）
   或 0。机制：像在 `Z/6` 上是陪集——周期 `p = 6 / gcd(v,6)`、
   周期内单射（互素约化）、`6 = d·p` 分块双射计数。
2. **纤维基数闭式**（`fiberBadAll6_card_formula`）：经
   `fiberBadAll6_card_decomp` + 仿射计数，每条纤维的杀手坏集
   基数 = 两个 `β`-命中的闭式。
3. **对径点精确一杀手**（`antipodal_*`）：`u = 6m + 3` 的坏性
   ⟺ `m ∈ BadF6 W v`（桥）；不交 + 覆盖 ⟹ 每个对径点恰被
   一名杀手杀死（仅用不交失败假设，不用乘积/极大性）。
4. **裕量恒等式与重叠约化**：`|∪badG6| + Σ_overlap = Σᵢ|badG6 vᵢ|`
   （纤维求和恒等式）；逐字登记新残差 `K5FiberOverlapS`
   （跨纤维重叠总量下界），并证 `K5FiberGapS` 与 `K5RescueS'`
   对它约化（`K5FiberGapS_of_overlap`、`K5RescueS'_of_overlap`、
   `s_type_lonely_of_K5FiberOverlapS`）。S 族放电链由此只剩
   `K5FiberOverlapS` 一环——其内容是纤维对
   `(⌊s₀vᵢ/W⌋ mod 6)` 的联合分布（等分布级），见进展-46 §3。
-/

import LonelyRunner.K5RescueAudit

namespace LonelyRunner

open Finset

/-! ## §1 仿射计数 -/

/-- **仿射计数辅助引理（参数化版）**：设 `p * d = 6`、`d ∣ v`、
`p * v = 6 * (v / d)`、`(v / d)` 与 `p` 互素，则仿射命中集
`#{j < 6 : (q + j * v) % 6 = c}` 在可解时恰为 `d`、不可解时
为 `0`。`K5AffineCount6` 是其 `d = Nat.gcd v 6`、
`p = 6 / Nat.gcd v 6` 的实例。 -/
private theorem affine_count_aux (q v c d p : ℕ) (hdpos : 0 < d)
    (hpd : p * d = 6) (hdv : d ∣ v) (hpv : p * v = 6 * (v / d))
    (hcop : Nat.Coprime (v / d) p) :
    ((∃ j : ℕ, j < 6 ∧ (q + j * v) % 6 = c) →
        ((Finset.range 6).filter (fun j => (q + j * v) % 6 = c)).card = d)
    ∧ ((¬ ∃ j : ℕ, j < 6 ∧ (q + j * v) % 6 = c) →
        ((Finset.range 6).filter (fun j => (q + j * v) % 6 = c)).card = 0) := by
  classical
  have hppos : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · exfalso; rw [h] at hpd; simp at hpd
    · exact h
  -- 约化除数：`v = d * a`，`a = v / d`
  obtain ⟨a, ha⟩ := hdv
  have ha' : v / d = a := by
    rw [ha]
    exact Nat.mul_div_cancel_left a hdpos
  rw [ha'] at hcop hpv
  -- 一步周期性：指标平移 `p` 不改变命中值
  have hper : ∀ j k : ℕ, (q + (j + k * p) * v) % 6 = (q + j * v) % 6 := by
    intro j k
    have e : (j + k * p) * v = j * v + (k * a) * 6 := by
      calc (j + k * p) * v = j * v + k * (p * v) := by ring
        _ = j * v + k * (6 * a) := by rw [hpv]
        _ = j * v + (k * a) * 6 := by ring
    rw [e, ← Nat.add_assoc, Nat.add_mul_mod_self_right]
  -- 关键单射：`[0, p)` 上命中值互不相同
  have key : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ < p →
      (q + j₁ * v) % 6 = (q + j₂ * v) % 6 → j₁ = j₂ := by
    intro j₁ j₂ hle h2 heq
    obtain ⟨t, ht⟩ : ∃ t, j₂ = j₁ + t := ⟨j₂ - j₁, by omega⟩
    have htlt : t < p := by omega
    have hmod : ((q + j₁ * v) + t * v) % 6 = (q + j₁ * v) % 6 := by
      have e : q + j₂ * v = (q + j₁ * v) + t * v := by
        conv_lhs => rw [ht]
        ring
      rw [← e]
      exact heq.symm
    have h0 : (t * v) % 6 = 0 := by omega
    have hdvd6 : 6 ∣ t * v := Nat.dvd_of_mod_eq_zero h0
    rw [ha] at hdvd6
    have h6_eq : (6 : ℕ) = d * p := by
      rw [← hpd, Nat.mul_comm]
    have e2 : t * (d * a) = d * (t * a) := by ring
    rw [h6_eq, e2] at hdvd6
    have hpdvd : p ∣ t * a := Nat.dvd_of_mul_dvd_mul_left hdpos hdvd6
    have hpt : p ∣ t := hcop.symm.dvd_of_dvd_mul_right hpdvd
    have ht0 : t = 0 := by
      by_contra hne
      have hle2 : p ≤ t := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hpt
      omega
    omega
  have hinj : ∀ j₁ j₂ : ℕ, j₁ < p → j₂ < p →
      (q + j₁ * v) % 6 = (q + j₂ * v) % 6 → j₁ = j₂ := by
    intro j₁ j₂ h1 h2 heq
    rcases le_total j₁ j₂ with hle | hle
    · exact key j₁ j₂ hle h2 heq
    · exact (key j₂ j₁ hle h1 heq.symm).symm
  -- 块双射计数：`[0, 6)` 按模 `p` 分解为 `d` 个平移块
  set S : Finset ℕ := (Finset.range 6).filter (fun j => (q + j * v) % 6 = c)
    with hS
  set S₀ : Finset ℕ := (Finset.range p).filter (fun j => (q + j * v) % 6 = c)
    with hS₀
  have hbij : S.card = (Finset.range d ×ˢ S₀).card := by
    refine Finset.card_bij' (i := fun j _ => (j / p, j % p))
      (j := fun x _ => x.2 + x.1 * p) (hi := ?_) (hj := ?_)
      (left_inv := ?_) (right_inv := ?_)
    · intro j hj
      rw [hS] at hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨hj6, hjc⟩ := hj
      show (j / p, j % p) ∈ Finset.range d ×ˢ S₀
      rw [Finset.mem_product, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · show j / p < d
        have hdp : d * p = 6 := by rw [Nat.mul_comm]; exact hpd
        rw [Nat.div_lt_iff_lt_mul hppos, hdp]
        exact hj6
      · rw [hS₀]
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ hppos, ?_⟩
        have hde : j = j % p + (j / p) * p := by
          rw [Nat.mul_comm (j / p) p]
          exact (Nat.mod_add_div j p).symm
        have h := hper (j % p) (j / p)
        rw [← hde] at h
        rw [hjc] at h
        exact h.symm
    · intro x hx
      rw [Finset.mem_product, Finset.mem_range] at hx
      obtain ⟨hxd, hxS₀⟩ := hx
      rw [hS₀] at hxS₀
      simp only [Finset.mem_filter, Finset.mem_range] at hxS₀
      obtain ⟨hx2p, hxc⟩ := hxS₀
      show x.2 + x.1 * p ∈ S
      rw [hS]
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have hp6 : p ≤ 6 := by
          have hple : p * 1 ≤ p * d :=
            Nat.mul_le_mul_left p (show 1 ≤ d by omega)
          omega
        have h1 : x.2 ≤ p - 1 := by omega
        have h2 : x.1 * p ≤ (d - 1) * p :=
          Nat.mul_le_mul_right p (by omega)
        have h3 : (d - 1) * p = 6 - p := by
          cases d with
          | zero => omega
          | succ d' =>
            simp only [Nat.add_sub_cancel]
            have hpd' : (d' + 1) * p = 6 := by
              rw [Nat.mul_comm]; exact hpd
            have e : (d' + 1) * p = d' * p + p := by ring
            omega
        omega
      · have h := hper x.2 x.1
        rw [h]
        exact hxc
    · intro j _
      show j % p + (j / p) * p = j
      rw [Nat.mul_comm (j / p) p]
      exact Nat.mod_add_div j p
    · intro x hx
      rw [Finset.mem_product, Finset.mem_range] at hx
      obtain ⟨hxd, hxS₀⟩ := hx
      rw [hS₀] at hxS₀
      simp only [Finset.mem_filter, Finset.mem_range] at hxS₀
      have hx2p : x.2 < p := hxS₀.1
      have hdiv : (x.2 + x.1 * p) / p = x.1 := by
        have e : x.2 + x.1 * p = x.2 + p * x.1 := by
          rw [Nat.mul_comm x.1 p]
        rw [e, Nat.add_mul_div_left _ _ hppos, Nat.div_eq_of_lt hx2p,
          Nat.zero_add]
      have hmod : (x.2 + x.1 * p) % p = x.2 := by
        have e : x.2 + x.1 * p = x.2 + p * x.1 := by
          rw [Nat.mul_comm x.1 p]
        rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx2p]
      show ((x.2 + x.1 * p) / p, (x.2 + x.1 * p) % p) = x
      exact Prod.ext hdiv hmod
  have hcard : S.card = d * S₀.card := by
    rw [hbij, Finset.card_product, Finset.card_range]
  constructor
  · intro hex
    obtain ⟨j₀, hj₀6, hj₀c⟩ := hex
    have hne : S₀.Nonempty := by
      refine ⟨j₀ % p, ?_⟩
      rw [hS₀]
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ hppos, ?_⟩
      have hde : j₀ = j₀ % p + (j₀ / p) * p := by
        rw [Nat.mul_comm (j₀ / p) p]
        exact (Nat.mod_add_div j₀ p).symm
      have h := hper (j₀ % p) (j₀ / p)
      rw [← hde] at h
      rw [hj₀c] at h
      exact h.symm
    have hle1 : S₀.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [hS₀] at ha hb
      simp only [Finset.mem_filter, Finset.mem_range] at ha hb
      exact hinj a b ha.1 hb.1 (ha.2.trans hb.2.symm)
    have hpos : 0 < S₀.card := Finset.card_pos.mpr hne
    have hS₀card : S₀.card = 1 := by omega
    rw [hcard, hS₀card, Nat.mul_one]
  · intro hnex
    have hSempty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      rw [hS] at hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact hnex ⟨j, hj.1, hj.2⟩
    rw [hSempty]
    exact Finset.card_empty

/-- **仿射计数（M45 登记残差 `K5AffineCount6` 的证明，陈述零改动）**：
`#{j < 6 : (q + j * v) % 6 = c}` 可解时恰为 `Nat.gcd v 6`、
不可解时为 `0`。 -/
theorem k5AffineCount6_holds : K5AffineCount6 := by
  intro q v c
  set g := Nat.gcd v 6 with hg
  have hdpos : 0 < g := by
    rw [hg]
    exact Nat.gcd_pos_of_pos_right v (by norm_num)
  have hpd : (6 / g) * g = 6 := Nat.div_mul_cancel (Nat.gcd_dvd_right v 6)
  have hdv : g ∣ v := Nat.gcd_dvd_left v 6
  have hpv : (6 / g) * v = 6 * (v / g) := by
    obtain ⟨a, ha⟩ := Nat.gcd_dvd_left v 6
    obtain ⟨b, hb⟩ := Nat.gcd_dvd_right v 6
    rw [← hg] at ha hb
    have h6d : 6 / g = b := by
      have h : g * b = 6 := hb.symm
      conv_lhs => rw [← h]
      exact Nat.mul_div_cancel_left b hdpos
    have hvd : v / g = a := by
      have h : g * a = v := ha.symm
      conv_lhs => rw [← h]
      exact Nat.mul_div_cancel_left a hdpos
    rw [h6d, hvd, ha, hb]
    ring
  have hcop : Nat.Coprime (v / g) (6 / g) :=
    Nat.coprime_div_gcd_div_gcd hdpos
  exact affine_count_aux q v c g (6 / g) hdpos hpd hdv hpv hcop

/-! ## §2 纤维基数闭式 -/

/-- **纤维基数闭式**：纤维 `s₀` 的（全指标）坏集基数 = 仿射计数
在 `β = 0` 处的取值 +（`σ > 0` 时）`β = 5` 处的取值；两处取值
经 `k5AffineCount6_holds` 均为「可解时 `Nat.gcd v 6`、不可解
时 `0`」。这是纤维层计数路线的数值核心——但注意（进展-46 §1
探针结论）：把它对纤维求和只给出平凡界 `≤ 5W`，S' 的严格界
来自纤维内重叠，见 §4。 -/
theorem fiberBadAll6_card_formula {W v s₀ : ℕ} (hW : 0 < W) (hs₀ : s₀ < W) :
    (fiberBadAll6 W v s₀).card
      = (if ∃ j : ℕ, j < 6 ∧ ((s₀ * v) / W + j * v) % 6 = 0
          then Nat.gcd v 6 else 0)
        + (if (s₀ * v) % W = 0 then 0
          else if ∃ j : ℕ, j < 6 ∧ ((s₀ * v) / W + j * v) % 6 = 5
            then Nat.gcd v 6 else 0) := by
  have hA := k5AffineCount6_holds ((s₀ * v) / W) v
  have hf0 : ((Finset.range 6).filter
        (fun j => ((s₀ * v) / W + j * v) % 6 = 0)).card
      = if ∃ j : ℕ, j < 6 ∧ ((s₀ * v) / W + j * v) % 6 = 0
          then Nat.gcd v 6 else 0 := by
    by_cases hex : ∃ j : ℕ, j < 6 ∧ ((s₀ * v) / W + j * v) % 6 = 0
    · rw [if_pos hex]; exact (hA 0).1 hex
    · rw [if_neg hex]; exact (hA 0).2 hex
  have hf5 : ((Finset.range 6).filter
        (fun j => ((s₀ * v) / W + j * v) % 6 = 5)).card
      = if ∃ j : ℕ, j < 6 ∧ ((s₀ * v) / W + j * v) % 6 = 5
          then Nat.gcd v 6 else 0 := by
    by_cases hex : ∃ j : ℕ, j < 6 ∧ ((s₀ * v) / W + j * v) % 6 = 5
    · rw [if_pos hex]; exact (hA 5).1 hex
    · rw [if_neg hex]; exact (hA 5).2 hex
  rw [fiberBadAll6_card_decomp hW hs₀, hf0]
  by_cases hσ : (s₀ * v) % W = 0
  · rw [if_pos hσ, if_pos hσ]
  · rw [if_neg hσ, if_neg hσ, hf5]

/-! ## §3 对径点 -/

/-- **对径恒等式**：`6m + 3 ∈ badG6 W v ↔ m ∈ BadF6 W v`。
机制：`(6m + 3) * v % (6W) = 3 * (((2m + 1) * v) % (2W))`，
`min` 同步缩放 3 倍，`badCond6` 的阈值随之对应。不需要
`6 ∣ W`。 -/
theorem mem_badG6_antipodal {W v m : ℕ} (hW : 0 < W) (hm : m < W) :
    (6 * m + 3) ∈ badG6 W v ↔ m ∈ BadF6 W v := by
  have h6m : ¬ 6 ∣ (6 * m + 3) := by
    rintro ⟨a, ha⟩
    have h3 : (6 : ℕ) ∣ 3 := ⟨a - m, by omega⟩
    exact absurd h3 (by decide)
  rw [mem_badG6, mem_badF6]
  have hmod : ((6 * m + 3) * v) % (6 * W)
      = 3 * (((2 * m + 1) * v) % (2 * W)) := by
    have e1 : (6 * m + 3) * v = 3 * ((2 * m + 1) * v) := by ring
    have e2 : (6 : ℕ) * W = 3 * (2 * W) := by ring
    rw [e1, e2, Nat.mul_mod_mul_left]
  have hmin : min (3 * (((2 * m + 1) * v) % (2 * W)))
        (6 * W - 3 * (((2 * m + 1) * v) % (2 * W)))
      = 3 * min (((2 * m + 1) * v) % (2 * W))
          (2 * W - ((2 * m + 1) * v) % (2 * W)) := by
    have hr : ((2 * m + 1) * v) % (2 * W) ≤ 2 * W :=
      Nat.le_of_lt (Nat.mod_lt _ (by omega))
    have hsub : 6 * W - 3 * (((2 * m + 1) * v) % (2 * W))
        = 3 * (2 * W - ((2 * m + 1) * v) % (2 * W)) := by omega
    rw [hsub, Nat.mul_min_mul_left]
  constructor
  · rintro ⟨-, -, hbad⟩
    rw [hmod, hmin] at hbad
    refine ⟨hm, ?_⟩
    unfold badCond6
    omega
  · rintro ⟨-, hcond⟩
    refine ⟨by omega, h6m, ?_⟩
    rw [hmod, hmin]
    unfold badCond6 at hcond
    omega

/-- **对径恰一杀手**：在不交 + 覆盖（S' 假设面的一部分）下，
每个对径点 `6m + 3` 恰被四杀手之一在 G6 意义下击杀。
仅用 `hfail` 与六个不交假设，不用乘积条件与极大性。 -/
theorem antipodal_exactly_one {W v₀ v₁ v₂ v₃ m : ℕ} (hW : 0 < W)
    (hm : m < W)
    (hfail : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃
      = Finset.range W)
    (h01 : (BadF6 W v₀ ∩ BadF6 W v₁).card = 0)
    (h02 : (BadF6 W v₀ ∩ BadF6 W v₂).card = 0)
    (h03 : (BadF6 W v₀ ∩ BadF6 W v₃).card = 0)
    (h12 : (BadF6 W v₁ ∩ BadF6 W v₂).card = 0)
    (h13 : (BadF6 W v₁ ∩ BadF6 W v₃).card = 0)
    (h23 : (BadF6 W v₂ ∩ BadF6 W v₃).card = 0) :
    ((6 * m + 3 ∈ badG6 W v₀) ∧ 6 * m + 3 ∉ badG6 W v₁
      ∧ 6 * m + 3 ∉ badG6 W v₂ ∧ 6 * m + 3 ∉ badG6 W v₃)
    ∨ ((6 * m + 3 ∈ badG6 W v₁) ∧ 6 * m + 3 ∉ badG6 W v₀
      ∧ 6 * m + 3 ∉ badG6 W v₂ ∧ 6 * m + 3 ∉ badG6 W v₃)
    ∨ ((6 * m + 3 ∈ badG6 W v₂) ∧ 6 * m + 3 ∉ badG6 W v₀
      ∧ 6 * m + 3 ∉ badG6 W v₁ ∧ 6 * m + 3 ∉ badG6 W v₃)
    ∨ ((6 * m + 3 ∈ badG6 W v₃) ∧ 6 * m + 3 ∉ badG6 W v₀
      ∧ 6 * m + 3 ∉ badG6 W v₁ ∧ 6 * m + 3 ∉ badG6 W v₂) := by
  have hmF : m ∈ BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ := by
    rw [hfail]
    exact Finset.mem_range.mpr hm
  simp only [Finset.mem_union] at hmF
  have key : ∀ {a b : ℕ}, (BadF6 W a ∩ BadF6 W b).card = 0 →
      m ∈ BadF6 W a → m ∉ BadF6 W b := by
    intro a b hcard ha hb
    have hmem : m ∈ BadF6 W a ∩ BadF6 W b :=
      Finset.mem_inter.mpr ⟨ha, hb⟩
    rw [Finset.card_eq_zero] at hcard
    rw [hcard] at hmem
    exact Finset.notMem_empty m hmem
  have hA : ∀ v : ℕ, m ∈ BadF6 W v → 6 * m + 3 ∈ badG6 W v :=
    fun v hv => (mem_badG6_antipodal hW hm).mpr hv
  have hB : ∀ v : ℕ, 6 * m + 3 ∈ badG6 W v → m ∈ BadF6 W v :=
    fun v hv => (mem_badG6_antipodal hW hm).mp hv
  rcases hmF with ((h | h) | h) | h
  · exact Or.inl ⟨hA v₀ h, fun hb => key h01 h (hB v₁ hb),
      fun hb => key h02 h (hB v₂ hb), fun hb => key h03 h (hB v₃ hb)⟩
  · exact Or.inr (Or.inl ⟨hA v₁ h, fun hb => key h01 (hB v₀ hb) h,
      fun hb => key h12 h (hB v₂ hb), fun hb => key h13 h (hB v₃ hb)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hA v₂ h,
      fun hb => key h02 (hB v₀ hb) h, fun hb => key h12 (hB v₁ hb) h,
      fun hb => key h23 h (hB v₃ hb)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hA v₃ h,
      fun hb => key h03 (hB v₀ hb) h, fun hb => key h13 (hB v₁ hb) h,
      fun hb => key h23 (hB v₂ hb) h⟩))

/-! ## §4 重叠恒等式与 S' 重叠残差 -/

/-- 纤维并集坏集：纤维 `s₀` 内四杀手 G6 坏指标的并集
（过滤形式，与 `fiber_union_badG6` 的左端逐字同款）。 -/
def fiberUnionBad6 (W v₀ v₁ v₂ v₃ s₀ : ℕ) : Finset ℕ :=
  (Finset.range 6).filter
    (fun j => s₀ + j * W ∈ badG6 W v₀ ∪ badG6 W v₁
      ∪ badG6 W v₂ ∪ badG6 W v₃)

/-- **纤维重叠量**：四杀手纤维坏集基数之和减去纤维并集基数。
逐纤维恒 ≥ 0（并集基数 ≤ 基数和）；`K5FiberOverlapS` 断言
的正是这些重叠在全部纤维上的总量下界。 -/
def overlap6 (W v₀ v₁ v₂ v₃ s₀ : ℕ) : ℕ :=
  (fiberBad6 W v₀ s₀).card + (fiberBad6 W v₁ s₀).card
    + (fiberBad6 W v₂ s₀).card + (fiberBad6 W v₃ s₀).card
    - (fiberUnionBad6 W v₀ v₁ v₂ v₃ s₀).card

/-- 纤维并集基数 ≤ 四杀手纤维基数之和（逐纤维）。 -/
theorem fiberUnionBad6_card_le {W v₀ v₁ v₂ v₃ s₀ : ℕ} :
    (fiberUnionBad6 W v₀ v₁ v₂ v₃ s₀).card
      ≤ (fiberBad6 W v₀ s₀).card + (fiberBad6 W v₁ s₀).card
        + (fiberBad6 W v₂ s₀).card + (fiberBad6 W v₃ s₀).card := by
  show ((Finset.range 6).filter
      (fun j => s₀ + j * W ∈ badG6 W v₀ ∪ badG6 W v₁
        ∪ badG6 W v₂ ∪ badG6 W v₃)).card
    ≤ (fiberBad6 W v₀ s₀).card + (fiberBad6 W v₁ s₀).card
      + (fiberBad6 W v₂ s₀).card + (fiberBad6 W v₃ s₀).card
  rw [fiber_union_badG6]
  have h1 := Finset.card_union_le
    (fiberBad6 W v₀ s₀ ∪ fiberBad6 W v₁ s₀ ∪ fiberBad6 W v₂ s₀)
    (fiberBad6 W v₃ s₀)
  have h2 := Finset.card_union_le
    (fiberBad6 W v₀ s₀ ∪ fiberBad6 W v₁ s₀) (fiberBad6 W v₂ s₀)
  have h3 := Finset.card_union_le
    (fiberBad6 W v₀ s₀) (fiberBad6 W v₁ s₀)
  omega

/-- 单杀手 G6 坏集基数的纤维分解。 -/
theorem card_badG6_eq_sum_fiber {W v : ℕ} (hW : 0 < W) :
    (badG6 W v).card
      = ∑ s₀ ∈ Finset.range W, (fiberBad6 W v s₀).card :=
  card_eq_sum_fiber6 W hW (badG6 W v)
    (fun u hu => (mem_badG6.mp hu).1)

/-- 四杀手 G6 坏并集基数的纤维分解。 -/
theorem card_union_badG6_eq_sum_fiber {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W) :
    (badG6 W v₀ ∪ badG6 W v₁ ∪ badG6 W v₂ ∪ badG6 W v₃).card
      = ∑ s₀ ∈ Finset.range W,
          (fiberUnionBad6 W v₀ v₁ v₂ v₃ s₀).card := by
  have hsub : ∀ u ∈ badG6 W v₀ ∪ badG6 W v₁ ∪ badG6 W v₂ ∪ badG6 W v₃,
      u < 6 * W := by
    intro u hu
    simp only [Finset.mem_union] at hu
    rcases hu with ((h0 | h1) | h2) | h3
    · exact (mem_badG6.mp h0).1
    · exact (mem_badG6.mp h1).1
    · exact (mem_badG6.mp h2).1
    · exact (mem_badG6.mp h3).1
  exact card_eq_sum_fiber6 W hW _ hsub

/-- **裕量—重叠恒等式**：四杀手单坏集基数之和 = 坏并集基数
+ 全部纤维的重叠总量。即 `5W − |∪badG6|`（S' 裕量）与
`5W − Σᵢ|badG6 vᵢ|`（计数裕量，探针证明恒为负）之差恰为
重叠总量——S' 的缺口是纯粹的重叠陈述。 -/
theorem sum_card_badG6_eq (W v₀ v₁ v₂ v₃ : ℕ) (hW : 0 < W) :
    (badG6 W v₀).card + (badG6 W v₁).card + (badG6 W v₂).card
      + (badG6 W v₃).card
      = (badG6 W v₀ ∪ badG6 W v₁ ∪ badG6 W v₂ ∪ badG6 W v₃).card
        + ∑ s₀ ∈ Finset.range W, overlap6 W v₀ v₁ v₂ v₃ s₀ := by
  calc (badG6 W v₀).card + (badG6 W v₁).card + (badG6 W v₂).card
        + (badG6 W v₃).card
      = (∑ s₀ ∈ Finset.range W, (fiberBad6 W v₀ s₀).card)
        + (∑ s₀ ∈ Finset.range W, (fiberBad6 W v₁ s₀).card)
        + (∑ s₀ ∈ Finset.range W, (fiberBad6 W v₂ s₀).card)
        + (∑ s₀ ∈ Finset.range W, (fiberBad6 W v₃ s₀).card) := by
        rw [card_badG6_eq_sum_fiber hW, card_badG6_eq_sum_fiber hW,
          card_badG6_eq_sum_fiber hW, card_badG6_eq_sum_fiber hW]
    _ = ∑ s₀ ∈ Finset.range W, ((fiberBad6 W v₀ s₀).card
          + (fiberBad6 W v₁ s₀).card + (fiberBad6 W v₂ s₀).card
          + (fiberBad6 W v₃ s₀).card) := by
        simp only [← Finset.sum_add_distrib]
    _ = (badG6 W v₀ ∪ badG6 W v₁ ∪ badG6 W v₂ ∪ badG6 W v₃).card
          + ∑ s₀ ∈ Finset.range W, overlap6 W v₀ v₁ v₂ v₃ s₀ := by
        rw [card_union_badG6_eq_sum_fiber hW, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro s₀ _
        have hle := fiberUnionBad6_card_le (W := W) (v₀ := v₀)
          (v₁ := v₁) (v₂ := v₂) (v₃ := v₃) (s₀ := s₀)
        unfold overlap6
        omega

/-- **S' 重叠残差（M46 逐字登记，未证）**：在 `K5FiberGapS`
的假设面（与 `K5RescueS'` 逐字同款）上，四杀手单坏集基数
之和加上 1 不超过 `5W` 加全部纤维的重叠总量。经裕量—重叠
恒等式 `sum_card_badG6_eq`，本残差与 `K5FiberGapS` 等价
（约化 `K5FiberGapS_of_overlap` 已证）。探针口径
（probe_m46，W ∈ {6,12,18,24} 剩余类完备）：单坏集基数和
恒为 `5W + W` 或 `5W + 4W/3`，故本残差等价于重叠总量
≥ `W + 1` 或 ≥ `4W/3 + 1`——内容是纤维对
`(⌊s₀vᵢ/W⌋ mod 6)` 的联合分布，非逐纤维计数可达
（与 k=4 的 `K4_2b_R2` 同族墙）。 -/
def K5FiberOverlapS : Prop :=
  ∀ {W v₀ v₁ v₂ v₃ : ℕ}, 0 < W → 6 ∣ W →
    0 < v₀ → 0 < v₁ → 0 < v₂ → 0 < v₃ →
    (6 ∣ v₀ → v₀ < W) → (6 ∣ v₁ → v₁ < W) →
    (6 ∣ v₂ → v₂ < W) → (6 ∣ v₃ → v₃ < W) →
    BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W →
    (BadF6 W v₀ ∩ BadF6 W v₁).card = 0 →
    (BadF6 W v₀ ∩ BadF6 W v₂).card = 0 →
    (BadF6 W v₀ ∩ BadF6 W v₃).card = 0 →
    (BadF6 W v₁ ∩ BadF6 W v₂).card = 0 →
    (BadF6 W v₁ ∩ BadF6 W v₃).card = 0 →
    (BadF6 W v₂ ∩ BadF6 W v₃).card = 0 →
    (v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ) →
    (v₁.gcd W : ℤ) * e6Of W v₁ = 0 →
    (v₂.gcd W : ℤ) * e6Of W v₂ = 0 →
    (v₃.gcd W : ℤ) * e6Of W v₃ = 0 →
    (badG6 W v₀).card + (badG6 W v₁).card + (badG6 W v₂).card
      + (badG6 W v₃).card + 1
      ≤ 5 * W + ∑ s₀ ∈ Finset.range W, overlap6 W v₀ v₁ v₂ v₃ s₀

/-- **重叠残差 ⟹ 纤维缺口**：经裕量—重叠恒等式，
`|∪badG6| + 1 ≤ 5W`；若无活点在并集外，则并集 = 活点全集
（基数 `5W`，`card_g6_index`），矛盾。 -/
theorem K5FiberGapS_of_overlap (hO : K5FiberOverlapS) : K5FiberGapS := by
  intro W v₀ v₁ v₂ v₃ hW h6W hv0 hv1 hv2 hv3 hmax0 hmax1 hmax2 hmax3
    hfail h01 h02 h03 h12 h13 h23 hp0 hp1 hp2 hp3
  have hbound := hO hW h6W hv0 hv1 hv2 hv3 hmax0 hmax1 hmax2 hmax3
    hfail h01 h02 h03 h12 h13 h23 hp0 hp1 hp2 hp3
  have hid := sum_card_badG6_eq W v₀ v₁ v₂ v₃ hW
  have hlt : (badG6 W v₀ ∪ badG6 W v₁ ∪ badG6 W v₂ ∪ badG6 W v₃).card
      < 5 * W := by omega
  have hsub : badG6 W v₀ ∪ badG6 W v₁ ∪ badG6 W v₂ ∪ badG6 W v₃
      ⊆ (Finset.range (6 * W)).filter (fun u => ¬ 6 ∣ u) := by
    intro x hx
    simp only [Finset.mem_union] at hx
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hx with ((h0 | h1) | h2) | h3
    · rw [mem_badG6] at h0; exact ⟨h0.1, h0.2.1⟩
    · rw [mem_badG6] at h1; exact ⟨h1.1, h1.2.1⟩
    · rw [mem_badG6] at h2; exact ⟨h2.1, h2.2.1⟩
    · rw [mem_badG6] at h3; exact ⟨h3.1, h3.2.1⟩
  by_contra hcon
  push_neg at hcon
  have heq : (Finset.range (6 * W)).filter (fun u => ¬ 6 ∣ u)
      = badG6 W v₀ ∪ badG6 W v₁ ∪ badG6 W v₂ ∪ badG6 W v₃ := by
    apply Finset.Subset.antisymm _ hsub
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    exact hcon x hx.1 hx.2
  have hcard : ((Finset.range (6 * W)).filter (fun u => ¬ 6 ∣ u)).card
      = 5 * W := card_g6_index W hW
  rw [heq] at hcard
  omega

/-- **重叠残差 ⟹ S' 修正版残差**（经 `K5FiberGapS` 约化）。 -/
theorem K5RescueS'_of_overlap (hO : K5FiberOverlapS) : K5RescueS' :=
  K5RescueS'_of_fiberGap (K5FiberGapS_of_overlap hO)

/-- **S 型放电接线（重叠版）**：重叠残差 `K5FiberOverlapS`
一旦成立，S 型不交失败构型即放电为孤独时刻——S 族放电链
只剩 `K5FiberOverlapS` 一环（其余环节：仿射计数 §1、纤维
闭式 §2、约化与恒等式 §4 均已无条件证明）。 -/
theorem s_type_lonely_of_K5FiberOverlapS (hO : K5FiberOverlapS)
    {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W) (h6W : 6 ∣ W)
    (hv0 : 0 < v₀) (hv1 : 0 < v₁) (hv2 : 0 < v₂) (hv3 : 0 < v₃)
    (hmax0 : 6 ∣ v₀ → v₀ < W) (hmax1 : 6 ∣ v₁ → v₁ < W)
    (hmax2 : 6 ∣ v₂ → v₂ < W) (hmax3 : 6 ∣ v₃ → v₃ < W)
    (hfail : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃
      = Finset.range W)
    (h01 : (BadF6 W v₀ ∩ BadF6 W v₁).card = 0)
    (h02 : (BadF6 W v₀ ∩ BadF6 W v₂).card = 0)
    (h03 : (BadF6 W v₀ ∩ BadF6 W v₃).card = 0)
    (h12 : (BadF6 W v₁ ∩ BadF6 W v₂).card = 0)
    (h13 : (BadF6 W v₁ ∩ BadF6 W v₃).card = 0)
    (h23 : (BadF6 W v₂ ∩ BadF6 W v₃).card = 0)
    (hp0 : (v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ))
    (hp1 : (v₁.gcd W : ℤ) * e6Of W v₁ = 0)
    (hp2 : (v₂.gcd W : ℤ) * e6Of W v₂ = 0)
    (hp3 : (v₃.gcd W : ℤ) * e6Of W v₃ = 0) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) :=
  s_type_lonely_of_K5RescueS' (K5RescueS'_of_overlap hO)
    hW h6W hv0 hv1 hv2 hv3 hmax0 hmax1 hmax2 hmax3
    hfail h01 h02 h03 h12 h13 h23 hp0 hp1 hp2 hp3

end LonelyRunner
