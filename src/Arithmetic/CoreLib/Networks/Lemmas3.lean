module

public import Arithmetic.CoreLib.Networks.ImpImpFintypeZero
import Arithmetic.CoreLib.Networks.CarrierEqAbsOneSum
import Arithmetic.CoreLib.Networks.CarrierEqAbsExistsFintypeDecidable
import Arithmetic.CoreLib.Networks.MonoPrimeEpsilonZero

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks

open NSAux6 in
theorem aux330 (I : Finset BitIdx) (E : Finset ℝ) (J : ImpImpImpStructure BitIdx) (f3 : FintypeDecidableEqFintype18 I E J)
    (hdiag : FintypeDecidableEqImpVarPathBitIdx I E J) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) (q : ℕ → ImpImpImpStructure BitIdx)
    (hq : ∀ ℓ ∈ P, MonoPrimeMove I E (q ℓ) J ℓ ∧ FintypeDecidableEqFintype19 I E (q ℓ) ∧ FintypeDecidableEqFintype13 I E (q ℓ)) (f4 : FintypeDecidableEqFintype15 I E J P q) :
    ∃ Δ : ℕ → ImpImpImpStructure BitIdx, (∀ ℓ ∈ P, MonoPrimeMove I E (Δ ℓ) J ℓ ∧ FintypeDecidableEqFintype18 I E (Δ ℓ) ∧ FintypeDecidableEqImpVarPathBitIdx I E (Δ ℓ)) ∧
      FintypeDecidableEqFintype15 I E J P Δ := by
  classical
  have hw : ∀ ℓ : P, 0 < Real.log (ℓ : ℕ) := fun ℓ => Real.log_pos (by exact_mod_cast (hP ℓ ℓ.2).one_lt)
  have hW : ∑ ℓ : P, Real.log (ℓ : ℕ) = ∑ ℓ ∈ P, Real.log ℓ := sum_coe_sort P fun ℓ => Real.log ℓ
  have hmono : ∀ ℓ : P, FintypeDecidableEqFintype11 I E (q ℓ) := fun ℓ => (hq ℓ ℓ.2).1.mono
  have h6 : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x : ρ → VarPath BitIdx} (hx : ∀ j, Local2 I E (x j)) (β : ρ → ℝ),
      (NSAux6.eqEq6 (andAnd hx β), (∑ ℓ : P, Real.log (ℓ : ℕ)) * ∑ j, β j) ∈
        carrierEqAbsExistsFintypeDecidable f3 hdiag (∑ ℓ ∈ P, Real.log ℓ) ∧ ∀ ℓ : P, q ℓ (ImpImp4.fn264 x β) ≤ ∑ j, β j := fun hx β =>
    ⟨⟨⟨andAnd hx β⟩, rfl, hW ▸ pred_mul_sum hdiag hx β⟩,
      fun ℓ => ((hq ℓ ℓ.2).1.le _ (andAnd hx β)).trans_eq (hdiag _ β hx)⟩
  obtain ⟨D, hrel, hB⟩ := add_addLe_imp_le (B := carrierEqAbsExistsFintypeDecidable f3 hdiag (∑ ℓ ∈ P, Real.log ℓ)) hw
    (fun ℓ => outTheoremFintype (q ℓ))
    (fun ℓ a b => a.indic fun hs => b.indic fun ht => by
      rw [eqEq_add_eqEq_eq, outTheorem_eqEq_eq (hmono ℓ), outTheorem_eqEq_eq (hmono ℓ), outTheorem_eqEq_eq (hmono ℓ)]
      exact (hq ℓ ℓ.2).2.1 _ _ hs ht)
    (fun ℓ a => a.indic fun hs => by
      rw [eqEq_add_eqEq_eq, outTheorem_eqEq_eq (hmono ℓ), outTheorem_eqEq_eq (hmono ℓ)]
      exact (hq ℓ ℓ.2).2.2 _ hs)
    (fun a => a.indic fun hs => by
      obtain ⟨x, β, hx, h⟩ := NSAux6.of_exists8 hs
      exact ⟨_, _, (h6 hx β).1, fun ℓ => (outTheorem_eqEq_eq (hmono ℓ) _).trans_le ((h6 hx β).2 ℓ),
        fun ℓ => h _ (hmono ℓ)⟩)
    (by
      rintro ⟨_, r⟩ ⟨a, rfl, h⟩
      refine (le_sum_mem_log.1 f4 _ a.valid r h).trans_eq ?_
      rw [← sum_coe_sort P]
      exact sum_congr rfl fun ℓ _ => by rw [outTheorem_eqEq_eq (hmono ℓ)])
  let D' : ℕ → And4 I E →+ ℝ := fun ℓ => if h : ℓ ∈ P then D ⟨ℓ, h⟩ else 0
  have hD : ∀ ℓ : P, D' ℓ = D ℓ := fun ℓ => dite_eq_left ℓ.2
  refine ⟨fun ℓ => epsilonZeroEq (D' ℓ), fun ℓ hℓ => ?_, le_sum_mem_log.2 fun s hs r hr => ?_⟩
  · beta_reduce
    rw [hD ⟨ℓ, hℓ⟩]
    refine ⟨monoPrime_epsilonZero (hrel _) (hq ℓ hℓ).1 (hq ℓ hℓ).2.1, fintypeDecidable_epsilonZero _, fun x β hx => ?_⟩
    refine (epsilonZero_eq_eqEq _ (andAnd hx β)).trans (eq158 hw (fun ℓ => ?_) (hB _ (h6 hx β).1) _)
    rw [← epsilonZero_eq_eqEq (D ℓ) (andAnd hx β)]
    exact (epsilonZero_le (hrel ℓ) (hmono ℓ) (hq ℓ ℓ.2).2.1 (andAnd hx β)).trans ((h6 hx β).2 ℓ)
  · refine (hB (NSAux6.eqEq6 hs, r) ⟨⟨hs⟩, rfl, hr⟩).trans_eq ?_
    rw [← sum_coe_sort P]
    exact sum_congr rfl fun ℓ _ => by rw [hD, epsilonZero_eq_eqEq _ hs]

end CoreLib.Networks
