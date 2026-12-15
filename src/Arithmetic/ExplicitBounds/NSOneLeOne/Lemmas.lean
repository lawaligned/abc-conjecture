import Arithmetic.ExplicitBounds.NSOneLeOne.FinrankEqFinrankEq
import Arithmetic.ExplicitBounds.NSOneLeOne.FinrankEq
import Arithmetic.ExplicitBounds.NSOneLeOne.EvalEqNormSum
import Arithmetic.ExplicitBounds.NSOneLeOne.MvPolynomialFinTotalDegreeLe
import Arithmetic.ExplicitBounds.NSOneLeOne.RingHomWittVectorFbarProd
import Arithmetic.ExplicitBounds.NSOneLeOne.NormEqPowFinrank
import Arithmetic.ExplicitBounds.NSOneLeOne.MemNull
import Arithmetic.ZeroLeLogarithmicRadical

section

noncomputable section

namespace ExplicitBounds2.NSOneLeOne


theorem powLe_mulAdd : Arithmetic2.PowLeAnd mulAddOne10 := by
  refine ⟨pow_le_mulAdd, ?_⟩
  intro d ι κ _ _ n s k J₀ Q _ _ hdk x2 hnk _ hC F _ _ hF J z ρ u g τ γ M hJ₀ tendstoAtTop hz hρ hu hM x3
  classical
  obtain ⟨θ, f, Δ, co, hT⟩ := finrankEq2 F d hF
  obtain ⟨Nf, x4, x5, x6⟩ := eval_eq_norm_sum hT
  have hQ : (0 : ℝ) < ((Q + 1) * mulAddOne10 k : ℕ) := by
    have : 0 < mulAddOne10 k := by
      unfold mulAddOne10 mulAddOnePowDef; positivity
    positivity
  obtain ⟨ρ', x7, x8, x9⟩ :=
    mvPolynomial_fin_totalDegree_le hT k ρ (J / ((Q + 1) * mulAddOne10 k : ℕ))
      (fun i => (hρ i).1) (fun i a => (le_div_iff₀' hQ).2 ((hρ i).2.1 a))
  obtain ⟨p, hp, x10, hkp, x11⟩ := not_dvd_mul_and F d ι κ n s k J₀ Q θ f Δ co
    Nf ρ' J z ρ u g τ γ M hT hdk x2 hnk x4 x5 x6 x7 x8 x9 hC hJ₀ tendstoAtTop hz hρ hu
    hM x3
  have h6 : ¬ (p : ℤ) ∣ Δ := fun h => x10 (dvd_mul_of_dvd_right h M)
  obtain ⟨σ, hσ⟩ := ringHom_wittVector_fbar_prod hT p h6
  refine ⟨p, hp, σ, fun h => x10 (dvd_mul_of_dvd_left h Δ), ?_, hσ,
    memNull hT x6 (fun i => (hρ i).1) x9 h6 hσ x11⟩
  exact (Nat.le_self_pow two_ne_zero k).trans (pow_le_mulAdd k) |>.trans_lt hkp

end ExplicitBounds2.NSOneLeOne
