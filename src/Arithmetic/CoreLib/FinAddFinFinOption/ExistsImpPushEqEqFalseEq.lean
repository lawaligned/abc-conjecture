module

public import Arithmetic.CoreLib.ExistsImpFalseEq
public import Arithmetic.CoreLib.FinAddFinFinOption.OneSuccOne

@[expose] public section

open Finset

namespace CoreLib

namespace finAddFinFinOption

variable {g : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem eqEq_eq_gt_smul (c : Struct63 g → ℚ) (B : Struct63 g → (NS3 → Q) → ℚ) :
    eqEq12 (fun s => c s • B s) = (∏ s, c s) • eqEq12 B := by
  funext x
  simp [eqEq12, prod_mul_distrib, mul_sum]

theorem eqEq_eq_gt_sum {ι : Struct63 g → Type} [∀ s, Fintype (ι s)] (B : ∀ s, ι s → (NS3 → Q) → ℚ) (x : LabelledNetwork g → Q) :
    eqEq12 (fun s z => ∑ i, B s i z) x = ∑ i : ∀ s, ι s, eqEq12 (fun s => B s (i s)) x := by
  simp only [eqEq12, prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

def sumOneLastEq (a : Struct63 g → NS3 → Q → ℤ) (x : LabelledNetwork g → Q) (j : Pred58 g) : ℤ :=
  ∑ t : Q, if ∀ p, oneLastZero p = j → t = x p then ∏ s, ∏ l, if oneSuccOne s l = j then a s l t else 1 else 0

theorem eqEq_eq_gt_prod (a : Struct63 g → NS3 → Q → ℤ) (x : LabelledNetwork g → Q) :
    eqEq12 (fun s z => ∏ l, (a s l (z l) : ℚ)) x = ∏ j, (sumOneLastEq a x j : ℚ) := by
  simp only [← Int.cast_prod, sumOneLastEq, prod_univ_sum, Fintype.piFinset_univ, eqEq12, Int.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [prod_ite_zero, mem_univ, true_imp_iff, Int.cast_ite, Int.cast_zero]
  refine if_congr ⟨fun h j p hp => hp ▸ h p, fun h p => h _ p rfl⟩ (congrArg _ ?_) rfl
  rw [prod_comm (s := (univ : Finset (Pred58 g)))]
  refine prod_congr rfl fun s _ => ?_
  rw [prod_comm (s := (univ : Finset (Pred58 g)))]
  simp

theorem sumOne_eq_sumOne {a a' : Struct63 g → NS3 → Q → ℤ} {x x' : LabelledNetwork g → Q} {j : Pred58 g}
    (ha : ∀ s l, oneSuccOne s l = j → a s l = a' s l) (hx : ∀ p, oneLastZero p = j → x p = x' p) :
    sumOneLastEq a x j = sumOneLastEq a' x' j := by
  refine sum_congr rfl fun t _ => if_congr (forall₂_congr fun p hp => by rw [hx p hp]) ?_ rfl
  exact prod_congr rfl fun s _ => prod_congr rfl fun l _ => ite_congr rfl (fun h => by rw [ha s l h]) fun _ => rfl

noncomputable def eqGtInl2 {E : Type} (sz : Struct63 g → E → ℕ) :
    (∀ w : Struct63 g × E ⊕ LabelledNetwork g, Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) ≃
      (∀ s i, Fin (sz s i)) × (LabelledNetwork g → Q) where
  toFun y := (fun s i => y (.inl (s, i)), fun p => (Fintype.equivFin Q).symm (y (.inr p)))
  invFun y w := match w with
    | .inl w => y.1 w.1 w.2
    | .inr p => Fintype.equivFin Q (y.2 p)
  left_inv y := by
    funext w
    rcases w with w | p
    · rfl
    · exact Equiv.apply_symm_apply _ _
  right_inv y := Prod.ext rfl (funext fun _ => Equiv.symm_apply_apply _ _)

theorem existsImp_push_eqEq_falseEq {Λ E : Type} [Nonempty Q] [Fintype Λ] [DecidableEq Λ] [Fintype E] [DecidableEq E]
    (en : E → Bool → NS3) (R : Struct63 g → (NS3 → Q) → ℚ) (sz : Struct63 g → E → ℕ) (h6 : ∀ s i, 0 < sz s i)
    (hR : ∀ s, ExistsImpEqGtDef (R s) (falseEqTrue2 en fun i => Fin (sz s i))) (π : Pred58 g → Λ) (hm : LabelledNetwork g → Λ) :
    ExistsImpEqGtDef (push hm (eqEq12 R))
      (falseEqTrue2 (E := Struct63 g × E ⊕ LabelledNetwork g)
        (Sum.elim (fun w b => π (oneSuccOne w.1 (en w.2 b))) fun e b => cond b (hm e) (π (oneLastZero e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose a ha hR using fun s => (hR s).imp_eq_and_eq
  have : ∀ w : Struct63 g × E ⊕ LabelledNetwork g, Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | p)
    exacts [⟨⟨0, h6 _ _⟩⟩, ⟨⟨0, Fintype.card_pos⟩⟩]
  refine ExistsImpEqGtDef.existsImp_falseEq (F := Pred58 g ⊕ LabelledNetwork g) (Sum.elim π hm)
    (fun f x y => f.elim (sumOneLastEq (fun s l t => a s l t ((eqGtInl2 (Q := Q) sz y).1 s)) (eqGtInl2 sz y).2)
      fun p => if (eqGtInl2 sz y).2 p = x p then 1 else 0) ?_ fun z => ?_
  · rintro (j | p) x y y' hy
    · refine sumOne_eq_sumOne (fun s l hl => funext fun t => ha s l t _ _ fun i b hi => ?_) fun p hp => ?_
      · exact hy (.inl (s, i)) b (by simp [hi, hl])
      · exact congrArg (Fintype.equivFin Q).symm (hy (.inr p) false (by simp [hp]))
    · exact if_congr (Eq.congr_left (congrArg (Fintype.equivFin Q).symm (hy (.inr p) true rfl))) rfl rfl
  · rw [← (eqGtInl2 (Q := Q) sz).symm.sum_comp, Fintype.sum_prod_type, push, funext fun s => funext (hR s),
      eqEq_eq_gt_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [Equiv.apply_symm_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, ← eqEq_eq_gt_prod]
    rw [Fintype.sum_eq_single fun p => z (hm p) p]
    · simp
    · intro w hw
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hw
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ p) (by simp [hp]))

end finAddFinFinOption

end CoreLib
