import Arithmetic.Roth.Subspace.Kappa2
import Arithmetic.ExplicitBounds.NSEq.NullLeNullEq
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial _root_.NumberField Arithmetic2

theorem fintypeZero : FintypeZeroLtImpFieldCriterion := by
  intro d ι κ _ _ n s k J₀ Q hk h F _ _ hd J z ρ u g τ γ M tendstoAtTop hD hz hρ hu hM h6
  have h8 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h9 : (k : ℝ) ≠ 0 := by positivity
  have hc : (0 : ℝ) < 5 * k := by positivity
  have h10 : 0 ≤ J := (Nat.cast_nonneg J₀).trans tendstoAtTop
  have h11 : k ≤ 5 * k ^ 2 := by nlinarith
  have h14 : J ≤ 5 * k * J := by nlinarith
  obtain ⟨p, hp, σ, h15, hkp, hσ, hG⟩ := h F hd (5 * k * J) z ρ u g (fun l => τ l / (5 * k))
    (fun j => γ j / (5 * k)) M (tendstoAtTop.trans h14) (hD.trans h14)
    (fun l => ⟨(hz l).1.trans_eq (by field_simp), by rw [div_le_iff₀ hc]; linarith [(hz l).2]⟩)
    (fun i => ⟨(hρ i).1.trans h11, fun a => ((hρ i).2.1 a).trans h14, (hρ i).2.2⟩)
    (fun j hj => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hu j hj
      refine ⟨h₁.trans h11, by linarith, div_nonneg h₃ hc.le, ?_⟩
      have e₁ : γ j / (5 * k) + 1 / ((5 * k ^ 2 : ℕ) : ℝ) = (γ j + 1 / k) / (5 * k) := by
        push_cast
        field_simp
      have e₂ : (g j : ℝ) * (Arithmetic2.logPlus (Algebra.norm ℤ (z (u j))) / (5 * k * J)) =
          (g j : ℝ) * (Arithmetic2.logPlus (Algebra.norm ℤ (z (u j))) / J) / (5 * k) := by
        rw [mul_comm (5 * (k : ℝ)) J, ← div_div, mul_div_assoc]
      rw [e₁, e₂]
      exact div_le_div_of_nonneg_right h₄ hc.le)
    hM (h6.trans (mul_le_mul (Nat.cast_le.2 h11) h14 h10 (Nat.cast_nonneg _)))
  exact ⟨p, hp, σ, h15, h11.trans_lt hkp, hσ, fun G hG' =>
    hG G (NSEq.null_le_null_eq p _ n h11 hc _ (fun q : ι × Fin d => τ q.1) γ _ s hG')⟩

end ExplicitBounds2.SubspaceTheorem2
