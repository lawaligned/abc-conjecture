import Support.NSAux.Eq.TeichmullerMulCoeffEqPowMulCoeff

section

noncomputable section

namespace ExplicitBounds2.NS393.NS36

namespace NSEqGtLt

open MvPolynomial NSAux32

section Sec73

def eqGtLtZeroTermination_by {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then eqGtLtZeroTermination_by step k else 0) j
termination_by j

theorem eqGt_eq_eqGt3 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (h6 : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    eqGtLtZeroTermination_by step j = step (eqGtLtZeroTermination_by step) j := by
  rw [eqGtLtZeroTermination_by]
  exact h6 _ _ _ fun k hk => by simp [hk]

end Sec73

section Degree

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem pderiv_totalDegree_le_totalDegree {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

end Degree

section Basic

theorem translate_coeff_eq_le {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (Eq2.translate j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

end NSEqGtLt

end ExplicitBounds2.NS393.NS36
