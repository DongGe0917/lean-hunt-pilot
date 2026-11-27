import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# 等关联经典二量子比特态族的 Gram 矩阵谱 (有限代数核心)

背景 (见 `../进展-03.md`): 等关联族 `p_ij = (1 + t*(-1)^{i+j})/4` 的单副本
EoP (依赖 NBK26 定理 1) 由 Gram 矩阵
`G = [[1/2, s/2], [s/2, 1/2]]`, `s = sqrt(1 - t^2)`, 的谱给出;
两副本典范纯化的 `rho_AA'` 非零谱是 `G ⊗ G` 的谱。
本文件形式化这组谱的有限代数核心: 对一般实数 `s`, 给出 `G` 与 `G ⊗ G`
(以显式 4x4 矩阵写出) 的特征对恒等式, 以及特征向量的两两正交性与非零性。
由此 (数学上) 四个两两正交的非零特征向量构成特征基, 谱被完全确定;
von Neumann 熵本身不在 Mathlib 的可用范围内, 不在此形式化 (见进展-03)。
-/

open Matrix

namespace EopGram

/-- 单副本 Gram 矩阵 `G(s) = (1/2) [[1, s], [s, 1]]`。 -/
noncomputable def gram (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2, s / 2; s / 2, 1 / 2]

/-- 两副本 Gram 矩阵 `G(s) ⊗ G(s)` 的显式 4x4 形式
(指标序 `(i1,i2) ↦ 2*i1+i2`, 即 `(0,0),(0,1),(1,0),(1,1)`)。 -/
noncomputable def gram2 (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 4, s / 4, s / 4, s ^ 2 / 4;
     s / 4, 1 / 4, s ^ 2 / 4, s / 4;
     s / 4, s ^ 2 / 4, 1 / 4, s / 4;
     s ^ 2 / 4, s / 4, s / 4, 1 / 4]

/-- `G(s)` 的迹为 1 (它是密度矩阵)。 -/
theorem gram_trace (s : ℝ) : (gram s).trace = 1 := by
  simp [gram, Matrix.trace, Fin.sum_univ_two]
  ring

/-- `G(s)` 的行列式为 `(1 - s^2)/4 = λ+ * λ-`。 -/
theorem gram_det (s : ℝ) : (gram s).det = (1 - s ^ 2) / 4 := by
  simp [gram, Matrix.det_fin_two]
  ring

/-- 特征对: `G(s) *ᵥ (1,1) = ((1+s)/2) • (1,1)`。 -/
theorem gram_mulVec_plus (s : ℝ) :
    gram s *ᵥ ![1, 1] = ((1 + s) / 2) • ![1, 1] := by
  ext i
  fin_cases i <;> simp [gram, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- 特征对: `G(s) *ᵥ (1,-1) = ((1-s)/2) • (1,-1)`。 -/
theorem gram_mulVec_minus (s : ℝ) :
    gram s *ᵥ ![1, -1] = ((1 - s) / 2) • ![1, -1] := by
  ext i
  fin_cases i <;> simp [gram, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- 特征对 (两副本): `v++ = (1,1,1,1)`, 特征值 `((1+s)/2)^2 = λ+^2`。 -/
theorem gram2_mulVec_pp (s : ℝ) :
    gram2 s *ᵥ ![1, 1, 1, 1] = (((1 + s) / 2) ^ 2) • ![1, 1, 1, 1] := by
  ext i
  fin_cases i <;> simp [gram2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- 特征对 (两副本): `v+- = (1,-1,1,-1)`, 特征值 `(1-s^2)/4 = λ+ * λ-`。 -/
theorem gram2_mulVec_pm (s : ℝ) :
    gram2 s *ᵥ ![1, -1, 1, -1] = ((1 - s ^ 2) / 4) • ![1, -1, 1, -1] := by
  ext i
  fin_cases i <;> simp [gram2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- 特征对 (两副本): `v-+ = (1,1,-1,-1)`, 特征值 `(1-s^2)/4 = λ- * λ+`。 -/
theorem gram2_mulVec_mp (s : ℝ) :
    gram2 s *ᵥ ![1, 1, -1, -1] = ((1 - s ^ 2) / 4) • ![1, 1, -1, -1] := by
  ext i
  fin_cases i <;> simp [gram2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- 特征对 (两副本): `v-- = (1,-1,-1,1)`, 特征值 `((1-s)/2)^2 = λ-^2`。 -/
theorem gram2_mulVec_mm (s : ℝ) :
    gram2 s *ᵥ ![1, -1, -1, 1] = (((1 - s) / 2) ^ 2) • ![1, -1, -1, 1] := by
  ext i
  fin_cases i <;> simp [gram2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- 四个两副本特征向量两两正交 (点积为零), 且均非零;
数学上由此它们线性无关, 构成 `Fin 4 → ℝ` 的特征基, 谱被完全确定。 -/
theorem gram2_eigenvec_orthogonal :
    (![1, 1, 1, 1] : Fin 4 → ℝ) ⬝ᵥ ![1, -1, 1, -1] = 0 ∧
    (![1, 1, 1, 1] : Fin 4 → ℝ) ⬝ᵥ ![1, 1, -1, -1] = 0 ∧
    (![1, 1, 1, 1] : Fin 4 → ℝ) ⬝ᵥ ![1, -1, -1, 1] = 0 ∧
    (![1, -1, 1, -1] : Fin 4 → ℝ) ⬝ᵥ ![1, 1, -1, -1] = 0 ∧
    (![1, -1, 1, -1] : Fin 4 → ℝ) ⬝ᵥ ![1, -1, -1, 1] = 0 ∧
    (![1, 1, -1, -1] : Fin 4 → ℝ) ⬝ᵥ ![1, -1, -1, 1] = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [dotProduct, Fin.sum_univ_four]

theorem gram2_eigenvec_ne_zero :
    (![1, 1, 1, 1] : Fin 4 → ℝ) ≠ 0 ∧ (![1, -1, 1, -1] : Fin 4 → ℝ) ≠ 0 ∧
    (![1, 1, -1, -1] : Fin 4 → ℝ) ≠ 0 ∧ (![1, -1, -1, 1] : Fin 4 → ℝ) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
    have := congrFun h 0 <;> simp at this

/-- 有理点 `s = 4/5` (即 `t = 3/5`) 的单副本特征值: `9/10` 与 `1/10`。 -/
theorem gram_point45_eigenvalues :
    gram (4 / 5) *ᵥ ![1, 1] = (9 / 10 : ℝ) • ![1, 1] ∧
    gram (4 / 5) *ᵥ ![1, -1] = (1 / 10 : ℝ) • ![1, -1] := by
  constructor
  · have h := gram_mulVec_plus (4 / 5 : ℝ)
    norm_num at h ⊢
    exact h
  · have h := gram_mulVec_minus (4 / 5 : ℝ)
    norm_num at h ⊢
    exact h

/-- 有理点 `s = 4/5` 的两副本谱: `81/100, 9/100, 9/100, 1/100`。 -/
theorem gram2_point45_eigenvalues :
    gram2 (4 / 5) *ᵥ ![1, 1, 1, 1] = (81 / 100 : ℝ) • ![1, 1, 1, 1] ∧
    gram2 (4 / 5) *ᵥ ![1, -1, 1, -1] = (9 / 100 : ℝ) • ![1, -1, 1, -1] ∧
    gram2 (4 / 5) *ᵥ ![1, 1, -1, -1] = (9 / 100 : ℝ) • ![1, 1, -1, -1] ∧
    gram2 (4 / 5) *ᵥ ![1, -1, -1, 1] = (1 / 100 : ℝ) • ![1, -1, -1, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := gram2_mulVec_pp (4 / 5 : ℝ); norm_num at h ⊢; exact h
  · have h := gram2_mulVec_pm (4 / 5 : ℝ); norm_num at h ⊢; exact h
  · have h := gram2_mulVec_mp (4 / 5 : ℝ); norm_num at h ⊢; exact h
  · have h := gram2_mulVec_mm (4 / 5 : ℝ); norm_num at h ⊢; exact h

end EopGram

#print axioms EopGram.gram_mulVec_plus
#print axioms EopGram.gram2_mulVec_pm
#print axioms EopGram.gram2_point45_eigenvalues
