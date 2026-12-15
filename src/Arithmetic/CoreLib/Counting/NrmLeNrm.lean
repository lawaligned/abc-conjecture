module

public import Arithmetic.CoreLib.Counting.NrmMulLeNrm

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open Fintype (card)
noncomputable section

lemma nrm_le_nrm3 {D D' : ℕ} (h0 : 0 < D) (h : D ≤ D') (w : GroupRing) : nrm D' w ≤ nrm D w := by
  unfold nrm Finsupp.sum
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (abs_nonneg _)
  have : (0 : ℝ) < D := by exact_mod_cast h0
  gcongr
lemma Struct6.aux139 {D D' i : ℕ} {p : AbbrevTriEq} {I : Prop} {g : Tri → GroupRing} (H : Struct6 D i p I g) (h0 : 0 < D) (h : D ≤ D') :
    Struct6 D' i p I g := ⟨H.f670928, H.sum, H.small, H.pole, H.div, fun s => (nrm_le_nrm3 h0 h _).trans (H.norm s)⟩

end
end CoreLib.Counting
