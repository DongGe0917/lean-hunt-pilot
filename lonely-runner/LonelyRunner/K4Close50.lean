/-
# Lonely Runner — k=4 原始不交覆盖 W₀ = 50 的 decide 关闭尝试（里程碑 30）——**未完成**

本文件是 P-C 硬核层 W₀ = 50 的 `wCheckB` 全量核查尝试：
2026-12-01 在 insta-dgnew（8 GiB）上以内核 `decide` 构建，
进程在 219 s 后被 OOM 杀（exit 137），核查未完成。**该层
仍开放**（见 进展-30.md §6 残余 K4-4c-P-C-H50）；本文件未登记
进 LonelyRunner.lean / AxiomsCheck.lean，保留作尝试记录，
待类型路线或更大内存机器续作。


import LonelyRunner.K4Sect

namespace LonelyRunner

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- W₀ = 50 代表元全量 Bool 核查（内核 `decide`）。 -/
theorem w50_checkB : wCheckB 50 = true := by decide

/-- **W₀ = 50 层**：原始不交覆盖在 W₀ = 50 不存在。 -/
theorem no_primitive_disjoint_cover_50 {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd 50 (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 50 v₀ ∩ BadF5 50 v₁).card = 0)
    (h02 : (BadF5 50 v₀ ∩ BadF5 50 v₂).card = 0)
    (h12 : (BadF5 50 v₁ ∩ BadF5 50 v₂).card = 0)
    (hcover : BadF5 50 v₀ ∪ BadF5 50 v₁ ∪ BadF5 50 v₂ = Finset.range 50) :
    False :=
  no_primitive_disjoint_cover_of_check (by norm_num)
    (check_of_wCheckB w50_checkB) hprim h01 h02 h12 hcover

end LonelyRunner
