import Arithmetic.ExplicitBounds.RothTheorem.RenameEqInclOfDefMapFbarOnePowMul
import Arithmetic.ExplicitBounds.RothTheorem.InclOfFinEqGtFbarZeroMul

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

theorem zero_le_log2 (F : MvPolynomial (Fin 2) ℤ) : 0 ≤ Real.log (fn205 F) := by
  rcases F.support.eq_empty_or_nonempty with h | ⟨m, hm⟩
  · simp [fn205, h]
  · refine Real.log_nonneg ?_
    have hc : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
      have := mem_support_iff.1 hm
      exact_mod_cast Int.one_le_abs this
    exact hc.trans
        (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

theorem mvPolynomial23 : MvPolynomialImpFactPrime := by
  unfold MvPolynomialImpFactPrime
  intro x2 x3 x4 x5 x6 x7 x8 x9 n d k K h e t₀ ν κ hd hκ hA x10
  obtain ⟨hn, ht₀, x11, hh, x12, h6⟩ := hA
  intro F hF ha
  obtain ⟨D, hD0, h8, x13⟩ := x2 d F (by omega) hF ha
  refine ⟨D, hD0, ?_, ?_⟩
  · refine h8.trans (mul_le_mul_of_nonneg_right ?_ (by linarith [zero_le_log2 F]))
    exact_mod_cast h6
  intro x y hx hy hxy hF0 p hp hkp x14 lam s τ isHomogeneousSubOne2 hs x15 x16 hτ1 x17 hτ2 x18
  have h9 : ¬ (p : ℤ) ∣ D := fun h' => x14 (dvd_mul_of_dvd_right h' _)
  have hpxy : ¬ (p : ℤ) ∣ x * y := fun h' => x14 (dvd_mul_of_dvd_left h' _)
  obtain ⟨ha0, hsq⟩ := x13 p h9
  obtain ⟨α, β, x19, hprim, hind⟩ := x3 p n d F (by omega) hF.1 ha0 hsq
  obtain ⟨Q, x20, hQ, x21⟩ := x10 p α β hprim
  obtain ⟨f, δ, x22, hfh, hδ, x23⟩ := x6 n e p hn (by omega) (ModP.Fbar p) Q e x20 hQ le_rfl
  refine ⟨inclOf p _ _ (X 0 * X 1) ^ (2 * h), ?_, x9 p n h F x y hn hpxy⟩
  refine inclOf_fin_eq_gt_fbar_zero_mul x7 hn x22 hfh (by omega) x12 hQ x23 (fun I hI => ?_) x16 x17
  refine renameEq_inclOf_defMap_fbar_one_pow_mul x8 x4 x5 hn (by omega) hF.1 x19 hprim hind hQ x21 x11
      (by omega) hκ isHomogeneousSubOne2 hs
    x15 x16 hτ1 x17 hτ2 x18 I ?_
  have h4 : (t₀ : ℝ) + 4 * n ≤ ν + 1 := by exact_mod_cast ht₀
  linarith

end ExplicitBounds2.RothTheorem2
