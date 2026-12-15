module

public import Arithmetic.CoreLib.ModP.DistPushforwardDefLeDist

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone

variable {K : Type} [Field K] {M : FinSystem.{0} K} {ι : Type} [Fintype ι]

theorem ptMatrix_onePoint_eq_one (a : K) : ProjLine.ptMatrix (a : OnePoint K) = !![1, -a; 0, 1] := rfl
theorem ptMatrix_onePoint_det_ne (a : K) : (ProjLine.ptMatrix (a : OnePoint K)).det ≠ 0 := by simp [ptMatrix_onePoint_eq_one]
theorem pairwise_eq_gt_ptMatrix {k : ℕ} {c : Fin k → K} (h : Function.Injective c) : Pairwise fun v w =>
    ProjLine.ptMatrix (c v : OnePoint K) 0 0 * ProjLine.ptMatrix (c w : OnePoint K) 0 1 ≠
      ProjLine.ptMatrix (c v : OnePoint K) 0 1 * ProjLine.ptMatrix (c w : OnePoint K) 0 0 := fun v w hvw => by
  simpa [ptMatrix_onePoint_eq_one] using (h.ne hvw).symm
theorem integralIn_indic_one (U : M.Sub Unit) : ProjLine.IntegralIn (RFiltration.indic U : M.F) 1 := by
  refine ⟨fun a => ?_, RFiltration.indic_step_eq_top U (by norm_num), RFiltration.indic_step_eq_bot U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [RFiltration.indic_step_eq_le, h₀, h₁]
def eqPtMatrixOnePoint {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (U : Fin k → M.Sub Unit) : ProjLine.Data2 M k where
  g v := ProjLine.ptMatrix (c v : OnePoint K)
  det v := ptMatrix_onePoint_det_ne (c v)
  field16 := pairwise_eq_gt_ptMatrix h
  z v := RFiltration.indic (U v)
  R _ := 1
  int v := integralIn_indic_one (U v)
def stepAddOne (ϑ : ℝ) (r : ℕ) (z : M.F) (v : Fin (2 * r)) : M.Sub Unit := z.step (((v : ℕ) + 1 - r) * ϑ)
variable [Infinite K]
open Classical in
def injectiveCompSmul (hM : M.totalOf = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (s : K) : M.F :=
  if h : Function.Injective (ν ∘ σ) then
    (ϑ • ((eqPtMatrixOnePoint (ν ∘ σ) h fun v => stepAddOne ϑ r (z (σ v)) v).h hM).eq20 (s, 1)).aux30 (-(r * ϑ))
  else 0
open Classical in
def injectiveCompPow (hM : M.totalOf = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  if h : Function.Injective (ν ∘ σ) then
    ϑ ^ 2 * ((eqPtMatrixOnePoint (ν ∘ σ) h fun v => stepAddOne ϑ r (z (σ v)) v).h hM).fn179
  else 0

end CoreLib.ModP
