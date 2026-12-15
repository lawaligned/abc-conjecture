import Arithmetic.ExplicitBounds.Zero.ElimEqGt

section

namespace ExplicitBounds2.NS393.Zero4
open MvPolynomial NSAux32 CoreLib.JetTheory.Jet
open Fintype (card)

theorem factPrime105 : FactPrimeImpFactPrime2 := by
  intro hU x2 x3 x4 h6 hch x5 hinv p _ K σ ν _ _ _ _ _ _ ρ g δ l y hν hg hρ hp hy
  set e := Fintype.equivFin (σ ⊕ ν)
  have hf : ∀ i, (elimEqGt3 e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold elimEqGt3
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  obtain ⟨η, x6, x7⟩ := hinv p K (card (σ ⊕ ν)) (2 ^ l) (2 ^ δ) (elimEqGt3 e ρ) hf
  obtain ⟨q, x8, hc, ht, hw, x9, hk⟩ :=
    hU p K σ ν ρ g δ l y e (hch p K).1 x5 η x6 hν hg hρ hp hy
  have ht' : ∀ b ∈ q.support, ∀ i, Finsupp.weight (NSEq.oneEqPowOne p i) b ≤ (l + 10 * g + 10)
      * p ^ 2 ^ l :=
    fun b hb i => (ht b hb i).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨sumMemSupportRenameEq p K e (2 ^ l) (l + 10 * g + 10) q, x3 p K _ _ e _ _ q ht' x8,
    x2 p K _ _ e _ _ q hc ht', x4 p K σ ν ρ l y _ _ e η x7 q ht' hw hk, ?_⟩
  exact h6 p K ⟨(hch p K).2.1, (hch p K).2.2.1, (hch p K).2.2.2⟩ _ e l g _ _ _ q hg (by omega)
    (le_trans hg (by rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)))
    hc ht' hw x9

end ExplicitBounds2.NS393.Zero4
