module

public import Arithmetic.CoreLib.ProjLine.AntiAntitoneEqGtStep
public import Arithmetic.CoreLib.LatticeSystem.MemOneComapIffExists

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity LatticeSystem LatticeSystem.Sub
namespace ProjLine.NSEqGenAdd
variable {K : Type} [Field K] {M : FinSystem.{0} K}

theorem ptMatrix_det_ne_zero (s : OnePoint K) : (ptMatrix s).det ≠ 0 := by rw [ptMatrix_det_eq_one]; exact one_ne_zero

theorem smul_eq_ge_zero_smul (c : OppositePair M) (n : ℕ) : (c.smul n).z = (n : ℝ≥0) • c.z := rfl
theorem smul_eq_ge_zero (c : OppositePair M) (n : ℕ) : (c.smul n).z' = (n : ℝ≥0) • c.z' := rfl

theorem smul_aux_eq_smul_aux {n : ℕ} (hn : n ≠ 0) (x : M.F) (a : ℝ) :
    (n : ℝ≥0) • x.aux30 a = ((n : ℝ≥0) • x).aux30 (n * a) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hn'' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  ext b
  rw [RFiltration.smul_step_step hn', RFiltration.aux_step_eq_step_sub, RFiltration.aux_step_eq_step_sub, RFiltration.smul_step_step hn', NNReal.coe_natCast, sub_div,
    mul_div_cancel_left₀ a hn'']

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SatIsSaturatedNamespace M) {c c' : OppositePair M}
include hg

theorem eq325 (hz : c'.z = c.z) (hz' : c'.z' = c.z') : 𝔟.fn275 g c' = 𝔟.fn275 g c :=
  𝔟.eq542 hg c hg (one_smul K _).symm c' 0 (by simpa using hz) (by simpa using hz')

omit hg in
theorem eq531 [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) (c : OppositePair M) :
    (𝔟.fn217 γ).fn275 (ptMatrix s) c = 𝔟.fn275 (ptMatrix (γ • s)) c := by
  have det : (ptMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (ptMatrix_det_ne_zero _) γ.det_ne_zero
  obtain ⟨u, -, hu⟩ := ne_zero_and_zero γ s
  have zero := (ptMatrix_zero_mul_pointOf (γ • s) (γ • s)).2 rfl
  have memPowDvdElimEq : (ptMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 0 * (pointOf s).1 +
      (ptMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 1 * (pointOf s).2 = 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have h₁ := congrArg Prod.fst hu
    have h₂ := congrArg Prod.snd hu
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
    linear_combination ptMatrix (γ • s) 0 0 * h₁ + ptMatrix (γ • s) 0 1 * h₂ + u * zero
  obtain ⟨a, ha⟩ : ∃ a : K, (ptMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 = a • ptMatrix s 0 := by
    generalize ptMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K) = t at memPowDvdElimEq
    cases s with
    | infty => exact ⟨t 0 1, funext (Fin.forall_fin_two.2 ⟨by simpa [pointOf, ptMatrix] using memPowDvdElimEq, by simp [ptMatrix]⟩)⟩
    | coe b =>
      refine ⟨t 0 0, funext (Fin.forall_fin_two.2 ⟨by simp [ptMatrix], ?_⟩)⟩
      simpa [pointOf, ptMatrix] using eq_neg_of_add_eq_zero_right memPowDvdElimEq
  rw [← 𝔟.eq531 (ptMatrix_det_ne_zero _) c γ]
  exact ((𝔟.fn217 γ).eq542 (ptMatrix_det_ne_zero s) c det ha c 0 (by simp) (by simp)).symm

end ProjLine.NSEqGenAdd
end CoreLib
