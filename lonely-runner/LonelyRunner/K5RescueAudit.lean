/-
# Lonely Runner — k=5 果实 8：D/M/N/T 四族残差复核 + S' 纤维缺口（里程碑 45）

对应进展-45.md。承接进展-44 §2.4 的连带警告：M43 登记的
`K5RescueD/M/N/T`（`K5Disj.lean`）与已被证伪的 `K5RescueS` 一样
未带装配语境的极大性假设。本期逐族复核（探针完备口径
`probe_m45`：W ∈ {6,12,18,24} 剩余类全量扫描，双跑一致）：

- **T 族逐字为假**：反例族 `(3W, 3W, 3W, 6W)`（`6 ∣ W`）——三载体
  坏集为空、`6W` 杀手乘积 `4W` 且其 badG6 = 全部活点，裕量恰 0。
  本文件以 W=6 实例 `(18, 18, 18, 36)` 内核 `decide` 证伪
  （`not_K5RescueT`）。
- **D 族逐字为假**：W=12 实例 `(30, 36, 3, 33)`（乘积
  `(−24, −24, 12, 12)`，裕量 0）`decide` 证伪（`not_K5RescueD`）。
- **M 族逐字为假**：W=24 实例 `(72, 6, 39, 33)`（乘积
  `(−48, 24, −12, −12)`，裕量 0）`decide` 证伪（`not_K5RescueM`）。
- **N 族逐字未被证伪**：完备口径扫描内 N 构型仅见于 W=18, 24
  （各 1,296 例），最小裕量 8 / 18 恒正；且装配口径（极大性 +
  gcd=1）下 N 人口为空（M43 §1.4：N 实现全体非本原）。本期只
  登记修正版 `K5RescueN'`，不冒充证伪或证明。
- **修正版** `K5RescueD'/M'/N'/T'`：与 `K5RescueS'` 同款补
  `6 ∣ W` + 正性 + 锚极大性。其中 **T' 可直接证明**
  （`K5RescueT'_holds`）：`4W` 杀手被 `ge6Of_eq_four_mul_cases`
  钉死 `gcd = W`，与极大性引理 `gcd_ne_W_of_maximal` 矛盾，
  假设面为空——装配口径下 T 族放电完成（空虚放电）。
  D'/M' 在扫描范围内的人口最小裕量为 6（D'@W=12）/ 16（M'@W=24），
  仍未证，逐字登记。
- **S' 纤维缺口**：`K5FiberGapS`（逐字残差）+ 约化定理
  `K5RescueS'_of_fiberGap`——S' 归约为「S' 构型必有活点不在
  四杀手 badG6 并集内」，与 `K5G6Fib.union_badG6_le_five_mul`
  的平凡界 `≤ 5W` 之间恰差此缺口（平行于 K4 的 `K4_2b_R`）。
- **仿射计数残差** `K5AffineCount6`（逐字登记，未证）：纤维
  基数分解（`K5G6Fib.fiberBadAll6_card_decomp`）中两个
  `β`-计数的值；探针 `probe_m45c` 对 7,776 组参数全量验真。
-/

import LonelyRunner.K5Rescue
import LonelyRunner.K5G6Fib

namespace LonelyRunner

open Finset

/-! ## T 族证伪 -/

/-- **原 T 族残差 `K5RescueT` 为假**：W=6、杀手 `(18, 18, 18, 36)`
满足其全部假设（三载体乘积 `−12`、`36` 的乘积 `24 = 4W`、
不交失败），但 G6 并集基数恰 30 = 5W（`36` 的 badG6 是全部
活点），并集界不成立。全部事实由内核 `decide` 判定。
病因与 S 同：`4W` 杀手 `36 = 6W` 本身是被 6 整除且大于锚的
速度，装配语境中锚取最大 6 倍数速度，此构型不会出现。 -/
theorem not_K5RescueT : ¬ K5RescueT := by
  intro h
  have hub := h (W := 6) (v₀ := 18) (v₁ := 18) (v₂ := 18) (v₃ := 36)
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hnb : ¬ K5UnionBound 6 18 18 18 36 := by
    unfold K5UnionBound
    decide
  exact hnb hub

/-! ## D 族证伪 -/

set_option maxRecDepth 8192 in
/-- **原 D 族残差 `K5RescueD` 为假**：W=12、杀手 `(30, 36, 3, 33)`
满足其全部假设（双载体乘积 `−24`、双正乘积 `12`、不交失败），
但 G6 并集基数恰 60 = 5W，裕量 0（探针 `probe_m45` 完备口径
W=12 全量扫描中的裕量 0 例）。全部事实由内核 `decide` 判定。
病因：载体 `36 = 3W` 与 `30`（`6 ∣ 30` 且 `30 > W`）均违反
锚极大性——装配语境不会出现。 -/
theorem not_K5RescueD : ¬ K5RescueD := by
  intro h
  have hub := h (W := 12) (v₀ := 30) (v₁ := 36) (v₂ := 3) (v₃ := 33)
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hnb : ¬ K5UnionBound 12 30 36 3 33 := by
    unfold K5UnionBound
    decide
  exact hnb hub

/-! ## M 族证伪 -/

set_option maxRecDepth 8192 in
/-- **原 M 族残差 `K5RescueM` 为假**：W=24、杀手 `(72, 6, 39, 33)`
满足其全部假设（载体乘积 `−48`、余三乘积 `(24, −12, −12)`
和为 0 且不全零、不交失败），但 G6 并集基数恰 120 = 5W，
裕量 0（探针 `probe_m45` 完备口径 W=24 全量扫描中的裕量 0 例；
M 构型在 W ∈ {6,12,18} 不存在）。全部事实由内核 `decide`
判定。病因：载体 `72 = 3W` 违反锚极大性。 -/
theorem not_K5RescueM : ¬ K5RescueM := by
  intro h
  have hub := h (W := 24) (v₀ := 72) (v₁ := 6) (v₂ := 39) (v₃ := 33)
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have hnb : ¬ K5UnionBound 24 72 6 39 33 := by
    unfold K5UnionBound
    decide
  exact hnb hub

/-! ## 修正版残差（与 `K5RescueS'` 同款：+ `6 ∣ W` + 正性 + 锚极大性） -/

/-- **修正版 D 族救援残差（逐字登记，未证）**：原 `K5RescueD`
假设面 + `6 ∣ W` + 正性 + 锚极大性。探针口径：装配过滤后
D 人口仅见于 W=12（1,512 例），最小裕量 6。 -/
def K5RescueD' : Prop :=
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
    (v₁.gcd W : ℤ) * e6Of W v₁ = -2 * (W : ℤ) →
    0 < (v₂.gcd W : ℤ) * e6Of W v₂ →
    0 < (v₃.gcd W : ℤ) * e6Of W v₃ →
    K5UnionBound W v₀ v₁ v₂ v₃

/-- **修正版 M 族救援残差（逐字登记，未证）**：原 `K5RescueM`
假设面 + `6 ∣ W` + 正性 + 锚极大性。探针口径：装配过滤后
M 人口见于 W=24（432 例），最小裕量 16。 -/
def K5RescueM' : Prop :=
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
    (v₁.gcd W : ℤ) * e6Of W v₁ + (v₂.gcd W : ℤ) * e6Of W v₂
      + (v₃.gcd W : ℤ) * e6Of W v₃ = 0 →
    ((v₁.gcd W : ℤ) * e6Of W v₁ ≠ 0 ∨ (v₂.gcd W : ℤ) * e6Of W v₂ ≠ 0
      ∨ (v₃.gcd W : ℤ) * e6Of W v₃ ≠ 0) →
    K5UnionBound W v₀ v₁ v₂ v₃

/-- **修正版 N 族救援残差（逐字登记，未证）**：原 `K5RescueN`
假设面 + `6 ∣ W` + 正性 + 锚极大性。注：原残差在本期完备
口径扫描（W ∈ {6,12,18,24}）内**未被证伪**（N 人口最小裕量
8 / 18 恒正），且装配口径（再加整体 gcd=1）下 N 人口为空
——本修正版是为口径统一而登记，其在扫描范围内的人口
已被 gcd 滤网清空（M43 §1.4），一般 W 的空虚性未证。 -/
def K5RescueN' : Prop :=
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
    -2 * (W : ℤ) < (v₀.gcd W : ℤ) * e6Of W v₀ →
    -2 * (W : ℤ) < (v₁.gcd W : ℤ) * e6Of W v₁ →
    -2 * (W : ℤ) < (v₂.gcd W : ℤ) * e6Of W v₂ →
    -2 * (W : ℤ) < (v₃.gcd W : ℤ) * e6Of W v₃ →
    K5UnionBound W v₀ v₁ v₂ v₃

/-- **修正版 T 族救援残差（逐字登记）**：原 `K5RescueT`
假设面 + `6 ∣ W` + 正性 + 锚极大性。与 D'/M'/N' 不同，
本残差**可直接证明**（`K5RescueT'_holds`）：假设面为空。 -/
def K5RescueT' : Prop :=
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
    (v₁.gcd W : ℤ) * e6Of W v₁ = -2 * (W : ℤ) →
    (v₂.gcd W : ℤ) * e6Of W v₂ = -2 * (W : ℤ) →
    (v₃.gcd W : ℤ) * e6Of W v₃ = 4 * (W : ℤ) →
    K5UnionBound W v₀ v₁ v₂ v₃

/-- **T' 成立（空虚放电）**：`4W` 乘积杀手由
`ge6Of_eq_four_mul_cases` 钉死 `gcd(v₃, W) = W`，而极大性
引理 `gcd_ne_W_of_maximal`（`6 ∣ W` + 正性 + 极大性）给出
`gcd(v₃, W) ≠ W`——假设面为空，T' 空虚成立。即装配口径下
T 族放电完成（形式化了 M43 §4 的报告级论证）。 -/
theorem K5RescueT'_holds : K5RescueT' := by
  intro W v₀ v₁ v₂ v₃ hW h6W _hv0 _hv1 _hv2 hv3
    _hmax0 _hmax1 _hmax2 hmax3 _hfail _h01 _h02 _h03 _h12 _h13 _h23
    _hp0 _hp1 _hp2 hp3
  exfalso
  have hg : v₃.gcd W = W := (ge6Of_eq_four_mul_cases hW hp3).1
  exact gcd_ne_W_of_maximal hW h6W hv3 hmax3 hg

/-! ## 修正版放电接线（D'/M'/N' 与 S' 同款） -/

/-- **D 型放电接线（修正版）**：`K5RescueD'` 一旦成立，D 型
不交失败构型（指标 0、1 为载体代表，假设面与 `K5RescueD'`
逐字同款）即经 M43 救援接线放电为孤独时刻。 -/
theorem d_type_lonely_of_K5RescueD' (hD' : K5RescueD')
    {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W) (h6W : 6 ∣ W)
    (hv0 : 0 < v₀) (hv1 : 0 < v₁) (hv2 : 0 < v₂) (hv3 : 0 < v₃)
    (hmax0 : 6 ∣ v₀ → v₀ < W) (hmax1 : 6 ∣ v₁ → v₁ < W)
    (hmax2 : 6 ∣ v₂ → v₂ < W) (hmax3 : 6 ∣ v₃ → v₃ < W)
    (hfail : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W)
    (h01 : (BadF6 W v₀ ∩ BadF6 W v₁).card = 0)
    (h02 : (BadF6 W v₀ ∩ BadF6 W v₂).card = 0)
    (h03 : (BadF6 W v₀ ∩ BadF6 W v₃).card = 0)
    (h12 : (BadF6 W v₁ ∩ BadF6 W v₂).card = 0)
    (h13 : (BadF6 W v₁ ∩ BadF6 W v₃).card = 0)
    (h23 : (BadF6 W v₂ ∩ BadF6 W v₃).card = 0)
    (hp0 : (v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ))
    (hp1 : (v₁.gcd W : ℤ) * e6Of W v₁ = -2 * (W : ℤ))
    (hp2 : 0 < (v₂.gcd W : ℤ) * e6Of W v₂)
    (hp3 : 0 < (v₃.gcd W : ℤ) * e6Of W v₃) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) :=
  lonely_of_union_bound hW
    (hD' hW h6W hv0 hv1 hv2 hv3 hmax0 hmax1 hmax2 hmax3
      hfail h01 h02 h03 h12 h13 h23 hp0 hp1 hp2 hp3)

/-- **M 型放电接线（修正版）**：`K5RescueM'` 一旦成立，M 型
不交失败构型即放电为孤独时刻（假设面与 `K5RescueM'` 逐字同款）。 -/
theorem m_type_lonely_of_K5RescueM' (hM' : K5RescueM')
    {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W) (h6W : 6 ∣ W)
    (hv0 : 0 < v₀) (hv1 : 0 < v₁) (hv2 : 0 < v₂) (hv3 : 0 < v₃)
    (hmax0 : 6 ∣ v₀ → v₀ < W) (hmax1 : 6 ∣ v₁ → v₁ < W)
    (hmax2 : 6 ∣ v₂ → v₂ < W) (hmax3 : 6 ∣ v₃ → v₃ < W)
    (hfail : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W)
    (h01 : (BadF6 W v₀ ∩ BadF6 W v₁).card = 0)
    (h02 : (BadF6 W v₀ ∩ BadF6 W v₂).card = 0)
    (h03 : (BadF6 W v₀ ∩ BadF6 W v₃).card = 0)
    (h12 : (BadF6 W v₁ ∩ BadF6 W v₂).card = 0)
    (h13 : (BadF6 W v₁ ∩ BadF6 W v₃).card = 0)
    (h23 : (BadF6 W v₂ ∩ BadF6 W v₃).card = 0)
    (hp0 : (v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ))
    (hsum : (v₁.gcd W : ℤ) * e6Of W v₁ + (v₂.gcd W : ℤ) * e6Of W v₂
      + (v₃.gcd W : ℤ) * e6Of W v₃ = 0)
    (hne : (v₁.gcd W : ℤ) * e6Of W v₁ ≠ 0 ∨ (v₂.gcd W : ℤ) * e6Of W v₂ ≠ 0
      ∨ (v₃.gcd W : ℤ) * e6Of W v₃ ≠ 0) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) :=
  lonely_of_union_bound hW
    (hM' hW h6W hv0 hv1 hv2 hv3 hmax0 hmax1 hmax2 hmax3
      hfail h01 h02 h03 h12 h13 h23 hp0 hsum hne)

/-- **N 型放电接线（修正版）**：`K5RescueN'` 一旦成立，N 型
不交失败构型即放电为孤独时刻（假设面与 `K5RescueN'` 逐字同款）。 -/
theorem n_type_lonely_of_K5RescueN' (hN' : K5RescueN')
    {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W) (h6W : 6 ∣ W)
    (hv0 : 0 < v₀) (hv1 : 0 < v₁) (hv2 : 0 < v₂) (hv3 : 0 < v₃)
    (hmax0 : 6 ∣ v₀ → v₀ < W) (hmax1 : 6 ∣ v₁ → v₁ < W)
    (hmax2 : 6 ∣ v₂ → v₂ < W) (hmax3 : 6 ∣ v₃ → v₃ < W)
    (hfail : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W)
    (h01 : (BadF6 W v₀ ∩ BadF6 W v₁).card = 0)
    (h02 : (BadF6 W v₀ ∩ BadF6 W v₂).card = 0)
    (h03 : (BadF6 W v₀ ∩ BadF6 W v₃).card = 0)
    (h12 : (BadF6 W v₁ ∩ BadF6 W v₂).card = 0)
    (h13 : (BadF6 W v₁ ∩ BadF6 W v₃).card = 0)
    (h23 : (BadF6 W v₂ ∩ BadF6 W v₃).card = 0)
    (hp0 : -2 * (W : ℤ) < (v₀.gcd W : ℤ) * e6Of W v₀)
    (hp1 : -2 * (W : ℤ) < (v₁.gcd W : ℤ) * e6Of W v₁)
    (hp2 : -2 * (W : ℤ) < (v₂.gcd W : ℤ) * e6Of W v₂)
    (hp3 : -2 * (W : ℤ) < (v₃.gcd W : ℤ) * e6Of W v₃) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) :=
  lonely_of_union_bound hW
    (hN' hW h6W hv0 hv1 hv2 hv3 hmax0 hmax1 hmax2 hmax3
      hfail h01 h02 h03 h12 h13 h23 hp0 hp1 hp2 hp3)

/-- **T 型放电（修正版，已无条件）**：T 型不交失败构型在
`6 ∣ W` + 正性 + 锚极大性下不存在（`K5RescueT'_holds` 的假设面
为空），故孤独时刻空虚成立——装配口径下 T 族彻底关闭。 -/
theorem t_type_lonely_of_maximal
    {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W) (h6W : 6 ∣ W)
    (hv0 : 0 < v₀) (hv1 : 0 < v₁) (hv2 : 0 < v₂) (hv3 : 0 < v₃)
    (hmax0 : 6 ∣ v₀ → v₀ < W) (hmax1 : 6 ∣ v₁ → v₁ < W)
    (hmax2 : 6 ∣ v₂ → v₂ < W) (hmax3 : 6 ∣ v₃ → v₃ < W)
    (hfail : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W)
    (h01 : (BadF6 W v₀ ∩ BadF6 W v₁).card = 0)
    (h02 : (BadF6 W v₀ ∩ BadF6 W v₂).card = 0)
    (h03 : (BadF6 W v₀ ∩ BadF6 W v₃).card = 0)
    (h12 : (BadF6 W v₁ ∩ BadF6 W v₂).card = 0)
    (h13 : (BadF6 W v₁ ∩ BadF6 W v₃).card = 0)
    (h23 : (BadF6 W v₂ ∩ BadF6 W v₃).card = 0)
    (hp0 : (v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ))
    (hp1 : (v₁.gcd W : ℤ) * e6Of W v₁ = -2 * (W : ℤ))
    (hp2 : (v₂.gcd W : ℤ) * e6Of W v₂ = -2 * (W : ℤ))
    (hp3 : (v₃.gcd W : ℤ) * e6Of W v₃ = 4 * (W : ℤ)) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) :=
  lonely_of_union_bound hW
    (K5RescueT'_holds hW h6W hv0 hv1 hv2 hv3 hmax0 hmax1 hmax2 hmax3
      hfail h01 h02 h03 h12 h13 h23 hp0 hp1 hp2 hp3)

/-! ## S' 纤维缺口残差与约化 -/

/-- **S' 纤维缺口残差（逐字登记，未证）**：`K5RescueS'` 假设面
的每个构型都存在活点 `u`（`u < 6W`、`6 ∤ u`）不在四杀手
badG6 并集内。探针口径（`probe_m45b`，W ∈ {6,12,18,24}
完备口径）：成立且裕量恰 `W/3`；但每个构型都存在被四杀手
全覆盖的 active 纤维——缺口是纤维间的全局计数陈述，
不是单纤维陈述。与 K4 的 `K4_2b_R` 平行。 -/
def K5FiberGapS : Prop :=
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
    ∃ u : ℕ, u < 6 * W ∧ ¬ 6 ∣ u ∧
      u ∉ badG6 W v₀ ∪ badG6 W v₁ ∪ badG6 W v₂ ∪ badG6 W v₃

/-- **S' 约化**：纤维缺口残差 `K5FiberGapS` ⟹ `K5RescueS'`。
活点不在并集内 ⟹ 并集是活点集（基数 `5W`，`card_g6_index`）
的真子集 ⟹ 基数 `< 5W`。故 S' 的全部剩余内容 = `K5FiberGapS`。 -/
theorem K5RescueS'_of_fiberGap (hG : K5FiberGapS) : K5RescueS' := by
  intro W v₀ v₁ v₂ v₃ hW h6W hv0 hv1 hv2 hv3 hmax0 hmax1 hmax2 hmax3
    hfail h01 h02 h03 h12 h13 h23 hp0 hp1 hp2 hp3
  obtain ⟨u, hu6W, hu6, huU⟩ := hG hW h6W hv0 hv1 hv2 hv3
    hmax0 hmax1 hmax2 hmax3 hfail h01 h02 h03 h12 h13 h23
    hp0 hp1 hp2 hp3
  unfold K5UnionBound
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
  have humem : u ∈ (Finset.range (6 * W)).filter (fun u => ¬ 6 ∣ u) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hu6W, hu6⟩
  have hss : badG6 W v₀ ∪ badG6 W v₁ ∪ badG6 W v₂ ∪ badG6 W v₃
      ⊂ (Finset.range (6 * W)).filter (fun u => ¬ 6 ∣ u) :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun h => huU (h ▸ humem)⟩
  have hlt := Finset.card_lt_card hss
  rw [card_g6_index W hW] at hlt
  exact hlt

/-! ## 仿射计数残差（纤维基数公式的数值核心） -/

/-- **仿射计数残差（逐字登记，未证）**：对一切 `q v c : ℕ`，
`#{j < 6 : (q + j·v) % 6 = c}` 在同余可解
（`Nat.gcd v 6 ∣ (c + 6 - q % 6) % 6` 的等价整数条件，
此处以 `∃ j, (q + j * v) % 6 = c` 表述）时恰为 `Nat.gcd v 6`，
不可解时为 0。探针 `probe_m45c` 对 `q, v < 36`、`c < 6`
共 7,776 组全量验真、违例 0。经
`K5G6Fib.fiberBadAll6_card_decomp`，本残差给出每条纤维的
杀手坏集基数闭式（`β = 0` 与 `β = 5` 两计数），是纤维层
计数路线的数值核心。 -/
def K5AffineCount6 : Prop :=
  ∀ q v c : ℕ,
    ((∃ j : ℕ, j < 6 ∧ (q + j * v) % 6 = c) →
      ((Finset.range 6).filter (fun j => (q + j * v) % 6 = c)).card
        = Nat.gcd v 6)
    ∧ ((¬ ∃ j : ℕ, j < 6 ∧ (q + j * v) % 6 = c) →
      ((Finset.range 6).filter (fun j => (q + j * v) % 6 = c)).card = 0)

end LonelyRunner
