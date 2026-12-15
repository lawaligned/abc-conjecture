module

public import Arithmetic.CoreLib.GaussianRealRealIciEq
public import Arithmetic.CoreLib.RFiltration.InnerConstEqMul

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace CoreLib
open MetricCone

theorem gaussianReal_eq_gaussianReal2 {p q r p' q' r' : ℝ} (h₁ : p ^ 2 = p' ^ 2) (h₂ : p * q = p' * q')
    (h₃ : q ^ 2 + r ^ 2 = q' ^ 2 + r' ^ 2) (a b : ℝ) : gaussianRealZeroOne p q r a b = gaussianRealZeroOne p' q' r' a b := by
  have law : gaussianRealZeroOneProdGaussianReal p q r = gaussianRealZeroOneProdGaussianReal p' q' r' := by
    refine eq92 (integrableEq_gaussianReal _ _ _) (integrableEq_gaussianReal _ _ _) fun s _ t _ => ?_
    rw [integralExp_gaussianReal_eq_exp, integralExp_gaussianReal_eq_exp]
    congr 2
    linear_combination s ^ 2 * h₁ + 2 * s * t * h₂ + t ^ 2 * h₃
  rw [← gaussianReal_real_ici_eq, law, gaussianReal_real_ici_eq]

theorem integral_one_pow_gaussianReal (p q r : ℝ) : ∫ z, z.1 ^ 2 ∂gaussianRealZeroOneProdGaussianReal p q r = p ^ 2 := by
  have h := integral_one_sub_pow p 0 0
  rw [integral_gaussianReal_eq_integral_mul_one_mul _ _ _ (by fun_prop)] at h ⊢
  simpa using h

theorem integral_pow_gaussianReal_eq (p q r : ℝ) : ∫ z, z.2 ^ 2 ∂gaussianRealZeroOneProdGaussianReal p q r = q ^ 2 + r ^ 2 := by
  have h := integral_one_sub_pow 0 q r
  rw [integral_gaussianReal_eq_integral_mul_one_mul _ _ _ (by fun_prop)] at h ⊢
  simpa only [zero_mul, zero_sub, neg_sq] using h

theorem RFiltration.nrm_pow_eq_pow_and_inner__eq {L : Type*} [ValLattice L] {x y : RFiltration L} {p q r : ℝ}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = gaussianRealZeroOne p q r a b) :
    nrm x ^ 2 = p ^ 2 ∧ inner_ x y = p * q ∧ nrm y ^ 2 = q ^ 2 + r ^ 2 := by
  have law : RFiltration.joint x y = gaussianRealZeroOneProdGaussianReal p q r :=
    RFiltration.joint_eq _ _ fun a b => (gaussianReal_real_ici_eq p q r a b).trans (h a b).symm
  have fst : nrm x ^ 2 = p ^ 2 := by
    rw [RFiltration.nrm_pow_eq_integral, ← RFiltration.joint_map_eq_lawOn2 x y, integral_map (by fun_prop) (by fun_prop), law,
      integral_one_pow_gaussianReal]
  have snd : nrm y ^ 2 = q ^ 2 + r ^ 2 := by
    rw [RFiltration.nrm_pow_eq_integral, ← RFiltration.joint_map_eq_lawOn x y, integral_map (by fun_prop) (by fun_prop), law,
      integral_pow_gaussianReal_eq]
  refine ⟨fst, ?_, snd⟩
  rw [inner_, fst, snd, RFiltration.dist_pow_eq_integral_pow, law, integral_one_sub_pow]
  ring

end CoreLib
