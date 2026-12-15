import Arithmetic.Roth.Subspace.Kappa3
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem eqZero_eq_zero_or (n : ℕ) (r : Fin (n + 1)) (j : Fin n) :
    eqZeroOrEqSucc (K := K) n r j = 0 ∨ eqZeroOrEqSucc (K := K) n r j = 1 := by
  unfold eqZeroOrEqSucc
  split_ifs <;> simp

omit [NumberField K] in
private theorem infiniteNorm2_cons_one_fin (w : InfinitePlace K) {m : ℕ} (y : Fin m → K)
    (hy : ∀ j, y j = 0 ∨ y j = 1) : infiniteNorm2 w (Fin.cons 1 y : Fin (m + 1) → K) = 1 := by
  unfold infiniteNorm2
  refine le_antisymm (ciSup_le fun i => ?_)
    (Finite.le_ciSup_of_le (f := fun i => w ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp))
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rcases hy k with h | h <;> simp [h]

private theorem finiteNorm2_cons_one_fin (v : FinitePlace K) {m : ℕ} (y : Fin m → K)
    (hy : ∀ j, y j = 0 ∨ y j = 1) : finiteNorm2 v (Fin.cons 1 y : Fin (m + 1) → K) = 1 := by
  unfold finiteNorm2
  refine le_antisymm (ciSup_le fun i => ?_)
    (Finite.le_ciSup_of_le (f := fun i => v ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp))
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rcases hy k with h | h <;> simp [h]

private theorem formHeight2_eqZero_eq_zero (n : ℕ) (r : Fin (n + 1)) : formHeight2 (eqZeroOrEqSucc (K := K) n r) = 0 := by
  unfold formHeight2 affineHeight2 relativeLogHeight2
  simp [infiniteNorm2_cons_one_fin _ _ (eqZero_eq_zero_or (K := K) n r),
    finiteNorm2_cons_one_fin _ _ (eqZero_eq_zero_or (K := K) n r)]

theorem fieldNumber59 : FieldNumberFieldEqZero := by
  intro K _ _ n
  have h : listHeight2 (eqZeroOrEqSucc (K := K) n) = 0 := by
    unfold listHeight2
    simp [formHeight2_eqZero_eq_zero]
  unfold oneAddListHeight2_2
  rw [h, add_zero]

end ExplicitBounds2.SubspaceTheorem2
