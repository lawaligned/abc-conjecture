module

public import Arithmetic.CoreLib.Networks.AbsExistsEqInrAnd

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSAux2
variable {B Z W V : Type} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] {D : FintypeDecidableEqFintypeDecidableEqFintype B}
  (t : Imp5 D Z W)

theorem sum_aux_eq_sum : ∑ b, t.aux32 b = ∑ b, mul6 (D.absEqNodePos b) * Real.log (Fintype.card t.fn297) +
    ∑ j, D.fn115 j * Real.log (Fintype.card t.field97) := by
  simp only [Imp5.aux32, sum_add_distrib, ← mul_sum, ← sum_mul, sum_fiberwise]
  ring

theorem existsImp_tensorProd_eq_gt :
    ExistsImpEq (tensorProd (eq44 (fun _ : B => t.fn297) fun b => absExistsEqInrAnd V fun q : Q D => q.isLeft ∧ fn180 D q = b)
      (eq44 (fun _ : D.J => t.field97) fun j => absExistsEqInrAnd V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)))
      (fn22 t V ∅) := by
  rw [eq44, eq44, tensorProd_pred_eq_pred]
  refine existsImp_pred (Equiv.refl _) (fun _ => one_mul _) ?_
  rintro (v | q)
  · exact Loc.loc7 (fun _ => Classical.arbitrary _) fun h _ x => by simp [elimEqGt20, Eq18]
  have hf : ∀ (h : ImpAbbrevAbbrevAux t) (k : AbbrevAuxEq t), elimEqGt20 t V ∅ (.inr q) h (k, Classical.arbitrary _) = indic (k = aux15 t q h) :=
    fun h k => eq_indic_eq2 t (not_existsMem_empty q) ..
  rcases q with a | j | j
  · exact Loc.aux15 (aux15 t (.inl a)) _ (fun x k => indic (x.1 (D.node a) = k.1)) (fun h _ => hf h)
      fun h _ x => by simp [aux15, fn180, Eq18]
  · exact Loc.aux15 (aux15 t (.inr (.inl j))) _ (fun x k => indic (x.2 j = k.2)) (fun h _ => hf h)
      fun h _ x => by simp [aux15, Eq18]
  · exact Loc.aux15 (aux15 t (.inr (.inr j))) _ (fun x k => indic (x.2 j = k.2)) (fun h _ => hf h)
      fun h _ x => by simp [aux15, Eq18]

theorem empty_ne_zero : fn22 t V ∅ ≠ 0 :=
  (existsImp_tensorProd_eq_gt t).ne_zero14 (tensorProd_ne_zero (ne_zero46 _ _) (ne_zero46 _ _))

theorem sum_aux_le_defSum (F : Flat) (y : V → Plane) :
    ∑ b, t.aux32 b ≤ F.val (defSumLogStruct (fn22 t V ∅) (D.elimPosElimEqGt y)) := by
  have h := F.eq52 (existsImp_tensorProd_eq_gt t) (D.elimPosElimEqGt y)
  rw [F.mul _ _ _ (ne_zero46 _ _) (ne_zero46 _ _), defSum_eq_sum_mul, defSum_eq_sum_mul] at h
  simpa only [elimPos_absExists_finset_eq, elimPos_abs_isLeft_and, mul_elimPos_abs_eq, sum_aux_eq_sum] using h

def Pred64 (H : Finset D.C) : Q D → Prop
  | .inr (.inr j) => D.imp5 j ∈ H
  | q => ¬ExistsMemElimEq H q

def absInlEq25 (H : Finset D.C) : V ⊕ Q D → ImpAbbrevAbbrevAux t × Aux t → AbbrevAuxEq t × Aux t → ℚ
  | .inl _, _, _ => 1
  | .inr (.inl a), h, x => eq22 t (ExistsMemElimEq H (.inl a)) (.inl a) (aux15 t (.inl a) h.1) x.1 x.2
  | .inr (.inr (.inl j)), h, x =>
    indic (x.2 j = h.2 j) * if D.imp5 j ∈ H then 1 else indic (x.1 = aux15 t (.inr (.inl j)) h.1)
  | .inr (.inr (.inr j)), h, x => indic (x.1 = aux15 t (.inr (.inr j)) h.1) *
    if D.imp5 j ∈ H then t.η j (h.1.1 (D.nodeDefEq j)) (h.2 j) (h.1.2 j) else 1

omit [Fintype B] [DecidableEq B] in
theorem existsMem_inr_inl_iff {H : Finset D.C} {j : D.J} : ExistsMemElimEq H (.inr (.inl j)) ↔ D.imp5 j ∈ H := by simp [ExistsMemElimEq, elimEqGtSomeEq]

omit [Fintype B] [DecidableEq B] in
theorem not_existsMem_inr {H : Finset D.C} {j : D.J} : ¬ExistsMemElimEq H (.inr (.inr j)) := by simp [ExistsMemElimEq, elimEqGtSomeEq]

omit [DecidableEq V] in
theorem eq_pred_eq_gt (H : Finset D.C) : fn22 t V H = Pred56 (fun _ => 1) (absInlEq25 t H) := by
  funext x
  simp only [fn22, Pred56, one_mul, Fintype.sum_prod_type (α₁ := ImpAbbrevAbbrevAux t)]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_eq_single (fun j => (x (.inr (.inr (.inl j)))).2 j) fun o ho => ?_]
  · simp only [Fintype.prod_sum_type, elimEqGt20, absInlEq25, Sum.elim_inl, Sum.elim_inr, ← prod_mul_distrib]
    congr 2
    refine prod_congr rfl fun j _ => ?_
    rw [eq_indic_eq2 t not_existsMem_inr]
    by_cases hj : D.imp5 j ∈ H
    · simp [eq_post t (existsMem_inr_inl_iff.2 hj), hj, post, aux15, mul_comm]
    · simp [eq_indic_eq2 t (mt existsMem_inr_inl_iff.1 hj), hj]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ho
    exact prod_eq_zero (mem_univ (.inr (.inr (.inl j)))) (by simp [absInlEq25, indic_eq_zero hj.symm])

theorem existsImp_tensorProd_eq_gt_eq_gt_absExists (H : Finset D.C) :
    ExistsImpEq (fn22 t V H) (tensorProd (tensorProd (eq44 (fun _ : B => t.fn297) fun b => absExistsEqInrAnd V fun q : Q D => Pred64 H q ∧ fn180 D q = b)
      (eq44 (fun _ : D.J => t.field97) fun j => absExistsEqInrAnd V fun q : Q D =>
        q = .inr (.inr j) ∨ (D.imp5 j ∉ H ∧ q = .inr (.inl j))))
      (eq44 t.Dc fun j => absExistsEqInrAnd V fun q : Q D => q = .inr (.inl j) ∨ (D.imp5 j ∈ H ∧ q = .inr (.inr j)))) := by
  rw [eq_pred_eq_gt, eq44, eq44, eq44, tensorProd_pred_eq_pred, tensorProd_pred_eq_pred]
  refine existsImp_pred (Equiv.refl _) (fun _ => by simp) fun p => ?_
  refine Loc.loc6 (equivalence_eq_gt_one (equivalence_eq_gt_one (equivalence_eq _ p) (equivalence_eq _ p))
    (equivalence_eq _ p)) id (absInlEq25 t H p) ?_ (fun h _ y => by rw [indic_and_eq_indic_mul_indic, indic_and_eq_indic_mul_indic]; rfl) fun _ _ _ => rfl
  rintro h h' ⟨⟨hl, hm⟩, hc⟩
  funext x
  rcases p with v | a | j | j
  · rfl
  · by_cases ha : ExistsMemElimEq H (.inl a)
    · simp [absInlEq25, eq_post t ha, post]
    · simp [absInlEq25, aux15, hl (D.node a) (inr_mem_absExists_iff.2 ⟨ha, rfl⟩)]
  · have hcj := hc j (by simp)
    by_cases hj : D.imp5 j ∈ H
    · simp [absInlEq25, hj, hcj]
    · simp [absInlEq25, aux15, hj, hcj, hm j (by simp [hj]), hl (D.nodeDefEq j) (inr_mem_absExists_iff.2 ⟨mt existsMem_inr_inl_iff.1 hj, rfl⟩)]
  · have h6 := hm j (by simp)
    by_cases hj : D.imp5 j ∈ H
    · simp [absInlEq25, aux15, hj, h6, hc j (by simp [hj]), hl (D.nodeDefEq j) (inr_mem_absExists_iff.2 ⟨hj, rfl⟩)]
    · simp [absInlEq25, aux15, hj, h6]

theorem defSum_elimPos_le_sum_mul_elimPos_abs (F : Flat) (y : V → Plane) (H : Finset D.C) :
    F.val (defSumLogStruct (fn22 t V H) (D.elimPosElimEqGt y)) ≤
      ∑ b, mul6 (elimPosElim D '' {q | Pred64 H q ∧ fn180 D q = b}) * Real.log (Fintype.card t.fn297) +
        ∑ j, D.fn115 j * Real.log (Fintype.card t.field97) - ∑ j with D.imp5 j ∈ H,
          D.fn115 j * (Real.log (Fintype.card t.field97) - Real.log (Fintype.card (t.Dc j))) := by
  refine (F.eq52 (existsImp_tensorProd_eq_gt_eq_gt_absExists t H) _).trans ?_
  rw [F.mul _ _ _ (tensorProd_ne_zero (ne_zero46 _ _) (ne_zero46 _ _)) (ne_zero46 _ _),
    F.mul _ _ _ (ne_zero46 _ _) (ne_zero46 _ _), defSum_eq_sum_mul, defSum_eq_sum_mul, defSum_eq_sum_mul, add_assoc, add_sub_assoc,
    sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
  simp only [elimPos_absExists_finset_eq]
  refine add_le_add le_rfl (sum_le_sum fun j _ => le_of_eq ?_)
  by_cases hj : D.imp5 j ∈ H
  · simp only [hj, not_true, false_and, or_false, true_and, mul_elimPos_abs_eq_zero, mul_elimPos_abs_eq, ite_true]
    ring
  · simp only [hj, not_false_iff, false_and, or_false, true_and, mul_elimPos_abs_eq_zero, or_comm (a := _ = Sum.inr (Sum.inr j)),
      mul_elimPos_abs_eq, ite_false]
    ring

variable {ε γ₀ : ℝ} (hD : D.And3 ε γ₀)
include hD

theorem defSum_empty_elimPos_le (F : Flat) (y : V → Plane) :
    F.val (defSumLogStruct (fn22 t V ∅) (D.elimPosElimEqGt y)) ≤ ∑ b, t.aux32 b := by
  refine (defSum_elimPos_le_sum_mul_elimPos_abs t F y ∅).trans ?_
  simp only [notMem_empty, filter_false, sum_empty, sub_zero, sum_aux_eq_sum]
  exact add_le_add (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (mul_elimPos_abs_le hD fun _ h => h.2)
    (Real.log_natCast_nonneg _)) le_rfl

omit [Fintype B] in
theorem mul_elimPos_abs_pred (i : D.C) :
    mul6 (elimPosElim D '' {q | Pred64 {i} q ∧ fn180 D q = D.imp3 i}) ≤ mul6 (D.absEqNodePos (D.imp3 i)) - D.sumEqDef i := by
  refine le_trans (mul_le_mul10 ?_ ((Set.toFinite _).union (Set.toFinite _)).isBounded) (hD.rem i)
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact .inl ⟨a, ⟨hq.2, fun h => hq.1 (existsMem_iff_elimEq_eq.2 h)⟩, rfl⟩
  · exact .inl ⟨D.fn267 j, ⟨hq.2, fun h => hq.1 (existsMem_iff_elimEq_eq.2 ((hD.impOptionEqSome j).symm.trans h))⟩, rfl⟩
  · exact .inr ⟨j, mem_singleton.1 hq.1, rfl⟩

theorem defSum_elimPos_le_sum (F : Flat) (y : V → Plane) (i : D.C) :
    F.val (defSumLogStruct (fn22 t V {i}) (D.elimPosElimEqGt y)) ≤ ∑ b, t.aux32 b - t.fn227 i := by
  refine (defSum_elimPos_le_sum_mul_elimPos_abs t F y {i}).trans ?_
  have h : ∑ b, mul6 (elimPosElim D '' {q | Pred64 {i} q ∧ fn180 D q = b}) ≤ ∑ b, mul6 (D.absEqNodePos b) - D.sumEqDef i := by
    rw [← add_sum_erase _ _ (mem_univ (D.imp3 i)), ← add_sum_erase _ _ (mem_univ (D.imp3 i))]
    have := sum_le_sum (s := univ.erase (D.imp3 i)) fun b _ =>
      mul_elimPos_abs_le (r := fun q => Pred64 {i} q ∧ fn180 D q = b) hD fun _ h => h.2
    linarith [mul_elimPos_abs_pred hD i]
  have := mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg (Fintype.card t.fn297))
  simp only [mem_singleton, sum_aux_eq_sum, Imp5.fn227, ← sum_mul]
  linarith

end CoreLib.Networks.NSAux2
