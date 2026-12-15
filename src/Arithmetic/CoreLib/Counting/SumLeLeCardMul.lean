module

public import Arithmetic.CoreLib.Counting.MulCardAddOneEqGtIndic

@[expose] public section

namespace CoreLib.Counting.NSImpImp3
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
noncomputable section
variable {G C : Type} [Fintype G] [Fintype C] {r D : ℕ} {H : ℕ → ℕ}

def sumLeDef (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) : ℕ := ∑ g, ∑ c with vr c ≤ j, n g c

def zero2 (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : Prop := ∀ j,
  sumLeDef vr (fun (_ : G) _ => D) j < H 0 + sumLeDef vr n j ∧ H 0 + sumLeDef vr n j ≤ H j + sumLeDef vr (fun (_ : G) _ => D) j

def fn73 (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) : ℤ :=
  if zero2 H D vr n then 2 ^ (sumLeDef vr (fun (_ : G) _ => D) (.last r) - sumLeDef vr n (.last r)) else 0

lemma sumLe_le_card_mul (vr : C → Fin r) {n : G → C → ℕ} {m : ℕ} (h : ∀ g c, n g c ≤ m) (j : Fin r) :
    sumLeDef vr n j ≤ card G * (card C * m) :=
  sum_le_card_nsmul _ _ _ fun g _ => (sum_le_card_nsmul _ _ m fun c _ => h g c).trans
    (Nat.mul_le_mul_right m (card_le_univ _))

def fn141 (h D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : fn292 :=
  Finsupp.single 0 (h : ℤ) + ∑ g, ∑ c, Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)

lemma sum_mem_range_add_one_eq_add (h : ℕ) (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) :
    ∑ k ∈ range (j + 1), fn141 h D vr n k = h + sumLeDef vr n j - sumLeDef vr (fun (_ : G) _ => D) j := by
  have one : ∀ (i : ℕ) (a : ℤ), ∑ k ∈ range (j + 1), Finsupp.single i a k = if i ≤ j then a else 0 :=
    fun i a => by simp [Finsupp.single_apply]
  simp only [fn141, Finsupp.add_apply, sum_add_distrib, Finsupp.finsetSum_apply]
  rw [one, ite_eq_left (Nat.zero_le _), sum_comm, add_sub_assoc]
  congr 1
  simp only [sumLeDef, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm, sum_filter]
  exact sum_congr rfl fun c _ => by rw [one]; rfl

lemma eq_add_sumLe_last (h : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) :
    fn149 (fn141 h D vr n) = h + sumLeDef vr n (.last r) - sumLeDef vr (fun (_ : G) _ => D) (.last r) := by
  rw [← sum_mem_range_add_one_eq_add, fn149]
  refine Finsupp.sum_of_support_subset _ (fun k hk => ?_) _ fun _ _ => rfl
  by_contra hk'
  have h6 : r + 1 ≤ k := by simpa using hk'
  have : ∀ c, (vr c : ℕ) ≠ k := fun c => ((vr c).2.trans_le h6).ne
  have h0 : 0 ≠ k := by omega
  simp [fn141, this, h0] at hk

lemma ltZero_zero_iff_zero (vr : C → Fin r) (n : G → C → ℕ) : LtZeroLt H r (fn141 (H 0) D vr n) ↔ zero2 H D vr n := by
  refine ⟨fun h j => ?_, fun h j hj => ?_⟩
  · have := h j j.2
    rw [sum_mem_range_add_one_eq_add] at this; omega
  · have := h ⟨j, hj⟩
    have e := sum_mem_range_add_one_eq_add (D := D) (H 0) vr n ⟨j, hj⟩
    simp only at this e
    rw [e]; omega

lemma prod_mem_single_groupRing {X : Type} (S : Finset X) (e : X → fn292) (z : X → ℤ) :
    ∏ x ∈ S, (AddMonoidAlgebra.single (e x) (z x) : GroupRing) = AddMonoidAlgebra.single (∑ x ∈ S, e x) (∏ x ∈ S, z x) := by
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [prod_insert ha, sum_insert ha, prod_insert ha, ih, AddMonoidAlgebra.single_mul_single]

lemma pow_zero_mul_aux (hH : H r = H 0) (vr : C → Fin (r + 1)) (n : G → C → ℕ) (z : G → C → ℤ) :
    2 ^ H 0 * aux25 H (r + 1) (fn200 (Finsupp.single 0 (H 0)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c)) =
      (((∏ g, ∏ c, z g c) * fn73 H D vr n : ℤ) : ℚ) := by
  simp only [prod_mem_single_groupRing, fn200, AddMonoidAlgebra.single_mul_single, one_mul]
  rw [aux25, sumEq_single_eq_mul]
  change _ * (if LtZeroLt H (r + 1) (fn141 (H 0) D vr n) then _ * (2 : ℚ) ^ (-fn149 (fn141 (H 0) D vr n)) else 0) = _
  rw [ltZero_zero_iff_zero, fn73, eq_add_sumLe_last]
  split_ifs with hw
  · have := (hw (.last r)).2
    rw [Fin.val_last, hH] at this
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_add_le_add_left this)
    rw [hq, Nat.add_sub_cancel_left, mul_left_comm, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    push_cast
    rw [← zpow_natCast]
    congr 2; ring
  · simp

end
end CoreLib.Counting.NSImpImp3
