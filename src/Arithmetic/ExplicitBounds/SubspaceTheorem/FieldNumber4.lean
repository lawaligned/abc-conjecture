import Arithmetic.Roth.Subspace.MaxMulAdd
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem zero_le_finiteNorm2_2 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finiteNorm2 v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

private theorem le_finiteNorm2_2 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (i : Fin n) :
    v (x i) ≤ finiteNorm2 v x :=
  le_ciSup (Set.finite_range fun i => v (x i)).bddAbove i

private theorem le_mul14 {n : ℕ} (v : FinitePlace K) (y x : Fin n → K) :
    v (y ⬝ᵥ x) ≤ finiteNorm2 v x * finiteNorm2 v y := by
  unfold dotProduct
  refine Finset.sum_induction _ (fun z => v z ≤ finiteNorm2 v x * finiteNorm2 v y)
    (fun a b ha hb => (v.add_le a b).trans (max_le ha hb))
    (by simpa using mul_nonneg (zero_le_finiteNorm2_2 v x) (zero_le_finiteNorm2_2 v y)) fun i _ => ?_
  rw [map_mul, mul_comm]
  exact mul_le_mul (le_finiteNorm2_2 v x i) (le_finiteNorm2_2 v y i) (apply_nonneg v _) (zero_le_finiteNorm2_2 v x)

private theorem zero_le_log_finiteNorm2 {n : ℕ} (v : FinitePlace K) (y x : Fin n → K) :
    0 ≤ Real.log (finiteNorm2 v x * finiteNorm2 v y / v (y ⬝ᵥ x)) := by
  rcases (apply_nonneg v (y ⬝ᵥ x)).eq_or_lt with h | h
  · rw [← h, div_zero, Real.log_zero]
  · exact Real.log_nonneg ((one_le_div h).2 (le_mul14 v y x))

theorem fieldNumber14 : FieldNumberFieldFin8 := by
  intro K _ _ n q L x
  unfold sumFinitePlaceMin
  refine div_nonneg (finsum_nonneg fun v => le_min ?_ ?_) (Nat.cast_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  · exact Finset.sum_nonneg fun j _ => zero_le_log_finiteNorm2 v (L j) x

end ExplicitBounds2.SubspaceTheorem2
