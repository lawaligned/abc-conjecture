import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa6
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumberKappa
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open _root_.NumberField

theorem kappa32_le_kappa3 (d : ℕ) : kappa32 d ≤ kappa3 d := by
  unfold kappa32 kappa3
  nlinarith

theorem fieldNumber23 : FieldNumberFieldFinrank18 := by
  intro d F _ _ hd x
  obtain ⟨a, ha, x2⟩ := fieldNumber_kappa32 d F hd
    (fun w => w.embedding x) (fun w hw => by
      rw [← InfinitePlace.embedding_of_isReal_apply hw, Complex.ofReal_im])
  refine ⟨⟨a, ha⟩, fun w => ?_⟩
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have h6 : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have := Real.log_nonneg hD
    linarith
  have hC : (kappa32 d : ℝ) ≤ kappa3 d := by exact_mod_cast kappa32_le_kappa3 d
  calc w (x - ((⟨a, ha⟩ : 𝓞 F) : F))
      = ‖w.embedding x - w.embedding a‖ := by
        rw [← InfinitePlace.norm_embedding_eq, map_sub]
    _ ≤ Real.exp (kappa32 d * (1 + Real.log |(discr F : ℝ)|)) := x2 w
    _ ≤ Real.exp (kappa3MulOne F d) := by
        rw [Real.exp_le_exp, kappa3MulOne]
        exact mul_le_mul_of_nonneg_right hC h6

end ExplicitBounds2.SubspaceTheorem2
