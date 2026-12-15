module

public import Arithmetic.CoreLib.NSEq.TopVarTMoveEq
public import Arithmetic.CoreLib.ImpAbbrevAbbrevAux.EqSumSubLogPrOfEqGt

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib.NSEq6
open NeZeroImp

section Finite
variable {A B α β : Type*} [Fintype A] [Fintype B]

private theorem zero_lt_prOf {p : A → Prop} {a : A} (h : p a) : 0 < ImpAbbrevAbbrevAux.prOf p := by
  unfold ImpAbbrevAbbrevAux.prOf
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, by simpa using h⟩)) ?_
  exact Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)

private theorem zero_lt_prOf_eq_gt_eq (f : A → α) (a : A) : 0 < ImpAbbrevAbbrevAux.prOf fun u => f u = f a := zero_lt_prOf (a := a) rfl

private theorem prOf_eq_gt_one (p : A → Prop) (q : B → Prop) :
    ImpAbbrevAbbrevAux.prOf (fun z : A × B => p z.1 ∧ q z.2) = ImpAbbrevAbbrevAux.prOf p * ImpAbbrevAbbrevAux.prOf q := by
  classical
  unfold ImpAbbrevAbbrevAux.prOf
  rw [div_mul_div_comm, Fintype.card_prod, ← Nat.cast_mul, ← Nat.cast_mul, ← Finset.card_product]
  congr 3
  ext z
  simp

theorem eq_gt_one_eq_add [Nonempty A] [Nonempty B] (f : A → α) (g : B → β) :
    ImpAbbrevAbbrevAux.H (fun z : A × B => (f z.1, g z.2)) = ImpAbbrevAbbrevAux.H f + ImpAbbrevAbbrevAux.H g := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hB : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h6 : ∀ z : A × B, -Real.log (ImpAbbrevAbbrevAux.prOf fun z' : A × B => (f z'.1, g z'.2) = (f z.1, g z.2)) =
      -Real.log (ImpAbbrevAbbrevAux.prOf fun a => f a = f z.1) + -Real.log (ImpAbbrevAbbrevAux.prOf fun b => g b = g z.2) := fun z => by
    simp only [Prod.mk.injEq]
    rw [prOf_eq_gt_one (fun a => f a = f z.1) fun b => g b = g z.2,
      Real.log_mul (zero_lt_prOf_eq_gt_eq f _).ne' (zero_lt_prOf_eq_gt_eq g _).ne', neg_add]
  rw [ImpAbbrevAbbrevAux.eq_sum_sub_log_prOf_eq_gt, ImpAbbrevAbbrevAux.eq_sum_sub_log_prOf_eq_gt f, ImpAbbrevAbbrevAux.eq_sum_sub_log_prOf_eq_gt g]
  simp only [h6, Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul, ← Finset.mul_sum]
  field_simp

theorem eq90 {f : A → α} {g : A → β} (h : ∀ a a', f a = f a' → g a = g a') (e : ImpAbbrevAbbrevAux.H f ≤ ImpAbbrevAbbrevAux.H g)
    {a a' : A} (hg : g a = g a') : f a = f a' := by
  classical
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  have hsub : ∀ b, (Finset.univ.filter fun u => f u = f b) ⊆ Finset.univ.filter fun u => g u = g b :=
    fun b u hu => by simpa using h u b (by simpa using hu)
  have hpr : ∀ b, (ImpAbbrevAbbrevAux.prOf fun u => f u = f b) ≤ ImpAbbrevAbbrevAux.prOf fun u => g u = g b := fun b => by
    unfold ImpAbbrevAbbrevAux.prOf
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) hA.le
    convert Finset.card_le_card (hsub b)
  have hle : ∀ b ∈ Finset.univ, -Real.log (ImpAbbrevAbbrevAux.prOf fun u => g u = g b) ≤ -Real.log (ImpAbbrevAbbrevAux.prOf fun u => f u = f b) :=
    fun b _ => neg_le_neg (Real.log_le_log (zero_lt_prOf_eq_gt_eq f b) (hpr b))
  rw [ImpAbbrevAbbrevAux.eq_sum_sub_log_prOf_eq_gt, ImpAbbrevAbbrevAux.eq_sum_sub_log_prOf_eq_gt, div_le_div_iff_of_pos_right hA] at e
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) e) a' (Finset.mem_univ _)
  have hcard := Real.log_injOn_pos (zero_lt_prOf_eq_gt_eq g a') (zero_lt_prOf_eq_gt_eq f a') (neg_injective heq)
  unfold ImpAbbrevAbbrevAux.prOf at hcard
  rw [div_left_inj' hA.ne', Nat.cast_inj] at hcard
  have h6 := Finset.eq_of_subset_of_card_le (hsub a') (by convert hcard.le)
  have : a ∈ Finset.univ.filter fun u => f u = f a' := by rw [h6]; simpa using hg
  simpa using this

end Finite

set_option linter.unusedSectionVars false
variable {N : Type} [Alphabet N] [DecidableEq N] {I I' : Finset N} {Y Y' : VarT N}

theorem ofCoords_extend2_eq_gt (I : Finset N) (ω : Sample N) : ofCoords I (extend2 I fun n => ω n) ω :=
  ofCoords_iff_mem_eq.2 fun n hn => by simp [extend2, hn]

theorem fin_size_eq_gt_of_entropy_eq (I : Finset N) (Y : VarT N) :
    entropy I Y = ImpAbbrevAbbrevAux.H fun a : (n : I) → Fin (Alphabet.size (n : N)) => Quotient.mk Y (extend2 I a) := by
  rw [entropy, ImpAbbrevAbbrevAux.eq_sum_sub_log_prOf_eq_gt, Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.nnratCast_dens, ImpAbbrevAbbrevAux.prOf]
  congr 5
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
  exact ⟨Y.symm', Y.symm'⟩

theorem entropy_le_entropy (I : Finset N) (h : Y ≤ Y') : entropy I Y' ≤ entropy I Y := by
  rw [fin_size_eq_gt_of_entropy_eq, fin_size_eq_gt_of_entropy_eq]
  exact ImpAbbrevAbbrevAux.le131 fun _ _ e => Quotient.sound (h (Quotient.exact e))

theorem entropy_top_varT_eq_zero (I : Finset N) : entropy I (⊤ : VarT N) = 0 := by
  rw [entropy]
  exact Finset.expect_eq_zero fun a _ => by simp

theorem eq271 (hY : Y.Supported I) (h : Y ≤ Y') (e : entropy I Y ≤ entropy I Y') : Y = Y' := by
  rw [fin_size_eq_gt_of_entropy_eq, fin_size_eq_gt_of_entropy_eq] at e
  refine le_antisymm h fun a b hab => ?_
  have ha := hY (ofCoords_extend2_eq_gt I a)
  have hb := hY (ofCoords_extend2_eq_gt I b)
  have key := eq90 (fun _ _ e => Quotient.sound (h (Quotient.exact e))) e
    (a := fun n => a n) (a' := fun n => b n) (Quotient.sound (Y'.trans (h ha) (Y'.trans hab (Y'.symm (h hb)))))
  exact Y.trans (Y.symm ha) (Y.trans (Quotient.exact key) hb)

theorem entropy_union_eq_entropy_add_entropy (hd : Disjoint I I') (hY : Y.Supported I) (hY' : Y'.Supported I') :
    entropy (I ∪ I') (Y ⊓ Y') = entropy I Y + entropy I' Y' := by
  let e := Equiv.piFinsetUnion (fun n : N => Fin (Alphabet.size n)) hd
  have left : ∀ z, Y (extend2 (I ∪ I') (e z)) (extend2 I z.1) := fun z => hY (ofCoords_iff_mem_eq.2 fun n hn => by
    have hn' : n ∈ I ∪ I' := Finset.mem_union_left _ hn
    rw [extend2, extend2, dite_eq_left hn, dite_eq_left hn']
    exact Equiv.piFinsetUnion_left _ hd hn hn')
  have right : ∀ z, Y' (extend2 (I ∪ I') (e z)) (extend2 I' z.2) := fun z => hY' (ofCoords_iff_mem_eq.2 fun n hn => by
    have hn' : n ∈ I ∪ I' := Finset.mem_union_right _ hn
    rw [extend2, extend2, dite_eq_left hn, dite_eq_left hn']
    exact Equiv.piFinsetUnion_right _ hd hn hn')
  rw [fin_size_eq_gt_of_entropy_eq, fin_size_eq_gt_of_entropy_eq, fin_size_eq_gt_of_entropy_eq, ← eq_gt_one_eq_add, ← ImpAbbrevAbbrevAux.comp_eq2 e]
  refine ImpAbbrevAbbrevAux.eq204 fun z z' => ?_
  simp only [Prod.mk.injEq, Function.comp_apply, Quotient.eq]
  exact ⟨fun h => ⟨Y.trans (left z) (Y.trans h.1 (Y.symm (left z'))),
      Y'.trans (right z) (Y'.trans h.2 (Y'.symm (right z')))⟩,
    fun h => ⟨Y.trans (Y.symm (left z)) (Y.trans h.1 (left z')),
      Y'.trans (Y'.symm (right z)) (Y'.trans h.2 (right z'))⟩⟩

theorem entropy_eq_entropy (h : I ⊆ I') (hY : Y.Supported I) : entropy I' Y = entropy I Y := by
  have := entropy_union_eq_entropy_add_entropy (I' := I' \ I) (Y' := ⊤) Finset.disjoint_sdiff hY le_top
  rwa [Finset.union_sdiff_of_subset h, inf_top_eq, entropy_top_varT_eq_zero, add_zero] at this

end CoreLib.NSEq6
