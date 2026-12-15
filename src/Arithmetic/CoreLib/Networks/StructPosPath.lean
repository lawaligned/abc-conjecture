module

public import Arithmetic.CoreLib.Networks.ImpImpFintypeZero
import Arithmetic.CoreLib.FiniteEqEqGt
import Arithmetic.CoreLib.Networks.AverageEqZero
import Arithmetic.CoreLib.Networks.NamesFilterSubset

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks

theorem FinSystemZeroMassTotalOfEq.finiteEq_finiteEq_finiteEq {F : Flat} (Z : FinSystemZeroMassTotalOfEq F) (I : Finset BitIdx) (E : Finset ℝ) :
    FintypeDecidableEqFintype18 I E (finiteEqOfFinite Z.F) := fun s s' hs hs' => CoreLib.finiteEq_finiteEq_finiteEq Z.mass _ Z.F s s' hs hs'

theorem FinSystemZeroMassTotalOfEq.fintypeDecidable_finiteEq {F : Flat} (Z : FinSystemZeroMassTotalOfEq F) (I : Finset BitIdx) (E : Finset ℝ) :
    FintypeDecidableEqImpVarPathBitIdx I E (finiteEqOfFinite Z.F) := fun x β hx => by
  refine (finiteEq_eq_gt Z.F _).trans ((one_matrix_eq_sum Z.mass (fun j => Z.F (x j)) β).trans (sum_congr rfl fun j _ => ?_))
  rw [NSNamesFilterSubset.average_eq_zero2 Z.normal (hx j).1 (hx j).2.1, zero_add]

theorem struct_posPath (J : ImpImpImpStructure BitIdx)
    (h : ∀ (I : Finset BitIdx) (E : Finset ℝ) (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∃ Δ : ℕ → ImpImpImpStructure BitIdx,
      (∀ ℓ ∈ P, MonoPrimeMove I E (Δ ℓ) J ℓ ∧ FintypeDecidableEqFintype18 I E (Δ ℓ) ∧ FintypeDecidableEqImpVarPathBitIdx I E (Δ ℓ)) ∧ FintypeDecidableEqFintype15 I E J P Δ) :
    ∃ Δ, Struct16 VarPath.PosPath J Δ := by
  let U : Ultrafilter (Finset BitIdx × Finset ℝ × Finset ℕ) := Ultrafilter.of atTop
  have h6 : ∀ a₀, ∀ᶠ a in U.toFilter, a₀ ≤ a := fun a₀ =>
    (eventually_ge_atTop a₀).filter_mono (Ultrafilter.of_le _)
  have ex : NSNamesFilterSubset.NamesFilterSubset U (fun a => a.1) fun a => a.2.1.filter (0 < ·) :=
    { names := fun I₀ => (h6 (I₀, ∅, ∅)).mono fun _ le => le.1
      levels := fun E₀ pos => (h6 (∅, E₀, ∅)).mono fun _ le e he => mem_filter.2 ⟨le.2.1 he, pos e he⟩
      pos := fun _ _ he => (mem_filter.1 he).2 }
  choose Δ eq9 star using fun a : Finset BitIdx × Finset ℝ × Finset ℕ =>
    h a.1 (a.2.1.filter (0 < ·)) (a.2.2.filter Nat.Prime) fun _ hℓ => (mem_filter.1 hℓ).2
  exact ⟨_, NSNamesFilterSubset.struct_posPath_eq_gt ex (fun ℓ hℓ => (h6 (∅, ∅, {ℓ})).mono fun _ le =>
    mem_filter.2 ⟨le.2.2 (mem_singleton_self ℓ), hℓ⟩) eq9 star⟩

end CoreLib.Networks
