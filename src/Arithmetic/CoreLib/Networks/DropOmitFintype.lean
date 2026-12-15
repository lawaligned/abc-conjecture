module

public import Arithmetic.CoreLib.Networks.NotExistsMemInr

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSAux2
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : FintypeDecidableEqFintypeDecidableEqFintype B} (t : Imp5 D Z W) (T : fn2 B Z W V X) (T₀ : fn2 B Z₀ W₀ V X₀) (s : B → Finset Z₀)
  (H : Finset D.C) (i : D.C)

def fn265 (ι : Z₀) :
    ∀ p, ImpImp Z₀ W₀ X X₀ t → fn206 (fun v => X v × X₀ v) (fun _ : Q D => Omega Z₀ W₀ t) p → ℚ :=
  absInlEqGtIndic t (Pred57 (insert i H)) (ExistsMemElimEq (insert i H)) fun q z => if elimEqGtSomeEq D q = some i then ι else z (fn180 D q)

def fn113 : (∀ p, fn206 (fun v => X v × X₀ v) (fun _ : Q D => Omega Z₀ W₀ t) p) → ℚ :=
  Pred56 (fun h : ImpImp Z₀ W₀ X X₀ t × Z₀ => wt t T T₀ s h.1) fun p h => fn265 t H i h.2 p h.1

def drop (b : B) (ι : Z₀) : B → Finset Z₀ := Function.update s b ((s b).erase ι)

def only (b : B) (ι : Z₀) (b' : B) : Option Z₀ := if b' = b then some ι else none

def dropOmitFintype (ι : Z₀) : (∀ p, fn206 (fun v => X v × X₀ v) (fun _ : Q D => Omega Z₀ W₀ t) p) → ℚ :=
  Pred56 (wt t T T₀ (drop s (D.imp3 i) ι)) (fn265 t H i ι)

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀] in
theorem drop_eq_indic_one (b : B) (ι : Z₀) (h : ImpImp Z₀ W₀ X X₀ t) :
    wt t T T₀ (drop s b ι) h = indic (h.1.2.1 b ≠ ι) * wt t T T₀ s h := by
  rw [wt, wt, ← mul_assoc (indic (_ ≠ ι)), ← indic_and_eq_indic_mul_indic]
  congr 1
  refine indic_eq_indic ((Function.forall_update_iff s fun b' S => h.1.2.1 b' ∈ S).trans ?_)
  rw [mem_erase, and_assoc]
  refine and_congr_right fun _ => ⟨fun k b' => ?_, fun k => ⟨k b, fun b' _ => k b'⟩⟩
  by_cases e : b' = b
  exacts [e ▸ k.1, k.2 b' e]

omit [Fintype B] [DecidableEq B] in
theorem pred_insert_iff_elimEq {H : Finset D.C} {i : D.C} {q : Q D} :
    Pred57 (insert i H) q ↔ elimEqGtSomeEq D q = some i ∨ Pred57 H q := by
  rw [Pred57, Pred57, existsMem_insert_iff_elimEq, or_assoc]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem inr_eq_absInl_pred (ι : Z₀) {q : Q D} (hq : elimEqGtSomeEq D q ≠ some i) (h : ImpImp Z₀ W₀ X X₀ t) (x : Omega Z₀ W₀ t) :
    fn265 t H i ι (.inr q) h x = absInlEqGtIndic t (Pred57 H) (ExistsMemElimEq H) (fun q z => z (fn180 D q)) (.inr q) h x := by
  simp only [fn265, absInlEqGtIndic, pred_insert_iff_elimEq, existsMem_insert_iff_elimEq, hq, false_or, ite_false]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem inr_eq_indic_isLeft (ι : Z₀) {q : Q D} (hq : elimEqGtSomeEq D q = some i) (h : ImpImp Z₀ W₀ X X₀ t) (x : Omega Z₀ W₀ t) :
    fn265 t H i ι (.inr q) h x = indic (q.isLeft → x.1.2 = h.1.2.2 (fn180 D q)) * indic (x.1.1 = ι) *
      (post t q (aux15 t q (h.2 ι)) x.2.2 * indic (∀ ι', ι' ≠ ι → x.2.1 ι' = aux15 t q (h.2 ι'))) := by
  simp only [fn265, absInlEqGtIndic, gen, fn142, pred_insert_iff_elimEq, existsMem_insert_iff_elimEq, hq, true_or, ite_true, eq_post t trivial,
    forall_true_left]

variable {ε γ₀ : ℝ} (hD : D.And3 ε γ₀)
include hD

theorem eq_predAbs_insert_add : fn113 t T T₀ s H i = predAbsInlPred t T T₀ s (insert i H) + ∑ ι, dropOmitFintype t T T₀ s H i ι := by
  funext x
  simp only [fn113, predAbsInlPred, dropOmitFintype, Pred56, Fintype.sum_prod_type (α₂ := Z₀), Pi.add_apply, Finset.sum_apply, drop_eq_indic_one]
  rw [sum_comm (γ := Z₀), ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  have right : ∀ p, absInlEqGtIndic t (Pred57 (insert i H)) (ExistsMemElimEq (insert i H)) (fun q z => z (fn180 D q)) p h (x p) =
      fn265 t H i (h.1.2.1 (D.imp3 i)) p h (x p) := by
    rintro (v | q)
    · rfl
    · by_cases hq : elimEqGtSomeEq D q = some i <;> simp only [fn265, absInlEqGtIndic, hq, ite_true, ite_false]
      rw [eq_imp hD hq]
  simp only [right]
  rw [← sum_indic_eq_mul (h.1.2.1 (D.imp3 i)) fun ι => wt t T T₀ s h * ∏ p, fn265 t H i ι p h (x p),
    ← sum_add_distrib]
  refine sum_congr rfl fun ι _ => ?_
  by_cases e : h.1.2.1 (D.imp3 i) = ι <;> simp [e]

variable {H i} (hi : i ∉ H)
include hi

omit [Fintype B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem absInl_pred_existsMem_eq {q : Q D} (hq : elimEqGtSomeEq D q = some i) (h : ImpImp Z₀ W₀ X X₀ t) (x : Omega Z₀ W₀ t) :
    absInlEqGtIndic t (Pred57 H) (ExistsMemElimEq H) (fun q z => z (fn180 D q)) (.inr q) h x =
      indic (q.isLeft → x.1.2 = h.1.2.2 (fn180 D q)) * indic (x.2.1 = fun ι => aux15 t q (h.2 ι)) := by
  simp only [absInlEqGtIndic, gen, eq_indic_eq t (not_existsMem hi hq), not_pred hD hi hq, IsEmpty.forall_iff,
    indic_true_eq_one, mul_one]

theorem existsImp_tensorProd_predAbs_absExists [Nonempty Z₀] :
    ExistsImpEq (fn113 t T T₀ s H i) (tensorProd (predAbsInlPred t T T₀ s H) (eq11 Z₀ (absExistsEqInrAnd V fun q => elimEqGtSomeEq D q = some i))) := by
  rw [predAbsInlPred, eq11, tensorProd_pred_eq_pred]
  refine existsImp_pred (Equiv.refl _) (fun _ => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.loc7 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [fn265, absInlEqGtIndic]
  by_cases hq : elimEqGtSomeEq D q = some i
  · refine Loc.aux16 (fun (x : Omega Z₀ W₀ t) k => post t q k x.2.2)
      (fun x k => ((x.1, Function.update x.2.1 x.1.1 k, x.2.2), x.1.1)) fun h _ x => ?_
    simp only [inr_eq_indic_isLeft t H i _ hq, absInl_pred_existsMem_eq t hD hi hq, Equiv.refl_apply, inr_mem_absExists_iff, hq,
      forall_true_left, indic_update_eq_indic]
    by_cases e : x.1.1 = h.2
    · rw [← e, ← sum_indic_eq_mul_eq (aux15 t q (h.1.2 x.1.1)) fun k => post t q k x.2.2, sum_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · simp [e]
  · exact Loc.loc7 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [inr_eq_absInl_pred t H i _ hq, hq]

theorem existsImp_tensorProd_dropOmit_empty (ι : Z₀) : ExistsImpEq (tensorProd (dropOmitFintype t T T₀ s H i ι) (fn22 t V ∅))
    (tensorProd (fn22 t V {i}) (predAbsInlPred t T T₀ (drop s (D.imp3 i) ι) H)) := by
  rw [dropOmitFintype, fn22, fn22, predAbsInlPred, tensorProd_pred_eq_pred, tensorProd_pred_eq_pred]
  refine existsImp_pred (eqOneInvFun2 t fun _ => only (D.imp3 i) ι) (fun h => ?_) ?_
  · rw [mul_one, one_mul, drop_eq_indic_one, drop_eq_indic_one]
    by_cases e : h.1.1.2.1 (D.imp3 i) = ι
    · simp [eqOneInvFun2, e]
    have key : ∀ b, ¬only (D.imp3 i) ι b = some (h.1.1.2.1 b) := fun b => by
      rw [only]
      split_ifs with hb
      · exact fun k => e (hb ▸ (Option.some.inj k).symm)
      · simp
    simp only [wt, eqOneInvFun2, fn16, Equiv.coe_fn_mk, key, ite_false]
  rintro (v | q)
  · exact Loc.loc7 (fun x => (x.2, x.1)) fun h _ x => by simp [fn265, absInlEqGtIndic, elimEqGt20, eqOneInvFun2]
  by_cases hb : fn180 D q = D.imp3 i
  · refine Loc.subst (fun x : Omega Z₀ W₀ t × AbbrevAuxEq t × Aux t => indic (elimEqGtSomeEq D q = some i → x.1.1.1 = ι))
      (fun x => ((x.1.2.1 ι, x.1.2.2), x.1.1, Function.update x.1.2.1 ι x.2.1, x.1.2.2)) fun h hh x => ?_
    have hc : only (D.imp3 i) ι (fn180 D q) = some ι := ite_eq_left hb
    have hz : h.1.1.2.1 (fn180 D q) ≠ ι := by
      rw [mul_one, drop_eq_indic_one] at hh
      exact hb ▸ aux303 (left_ne_zero_of_mul hh)
    by_cases hq : elimEqGtSomeEq D q = some i
    · simp only [inr_eq_indic_isLeft t H i _ hq, absInl_pred_existsMem_eq t hD hi hq, elimEqGt20, Sum.elim_inr, eqOneInvFun2, Equiv.coe_fn_mk,
        aux_one_eq_elim, eq_gt_aux_eq_update_eq_gt t _ _ q hc, hc, eq_indic_eq2 t (not_existsMem_empty q),
        eq_post t (existsMem_iff_elimEq_eq.2 hq), indic_update_eq_update, hq, forall_true_left, Option.elim_some]
      ring
    · simp only [inr_eq_absInl_pred t H i _ hq, absInlEqGtIndic, gen, elimEqGt20, Sum.elim_inr, eqOneInvFun2, Equiv.coe_fn_mk,
        aux_one_eq_elim, eq_gt_aux_eq_update_eq_gt t _ _ q hc, hc, eq_indic_eq2 t (not_existsMem_empty q),
        eq_indic_eq2 t (mt existsMem_iff_elimEq_eq.1 hq), hq, IsEmpty.forall_iff, indic_true_eq_one, one_mul, Option.elim_some]
      rw [mul_left_comm, indic_eq_mul_update t _ q hz fun ι => aux15 t q (h.1.2 ι), mul_assoc]
  · have hq : elimEqGtSomeEq D q ≠ some i := mt (eq_imp hD) hb
    have hc : only (D.imp3 i) ι (fn180 D q) = none := ite_eq_right hb
    refine Loc.loc7 (fun x => (x.2, x.1)) fun h _ x => ?_
    simp only [inr_eq_absInl_pred t H i _ hq, absInlEqGtIndic, elimEqGt20, Sum.elim_inr, eqOneInvFun2, Equiv.coe_fn_mk,
      aux_one_eq_elim, eq_gt_aux_eq t _ _ q hc, hc, eq_indic_eq2 t (not_existsMem_empty q),
      eq_indic_eq2 t (mt existsMem_iff_elimEq_eq.1 hq), Option.elim_none, mul_comm]

variable (F : Flat) (y : V → Plane) {U : ℝ}
  (hU : ∀ s, predAbsInlPred t T T₀ s H ≠ 0 → F.val (defSumLogStruct (predAbsInlPred t T T₀ s H) (D.elimPosElimEqGt y)) ≤ U)
include hU

theorem defSum_elimPos_le_add [Nonempty Z₀] (h0 : fn113 t T T₀ s H i ≠ 0) :
    F.val (defSumLogStruct (fn113 t T T₀ s H i) (D.elimPosElimEqGt y)) ≤
      U + mul6 (D.pos '' {a | D.impOption a = some i}) * Real.log (Fintype.card Z₀) := by
  have hres := existsImp_tensorProd_predAbs_absExists t T T₀ s hD hi
  have hN : predAbsInlPred t T T₀ s H ≠ 0 := fun h => hres.ne_zero14 h0 (by rw [h]; exact funext fun _ => zero_mul _)
  refine (F.eq52 hres _).trans ((F.le_add14 ..).trans (add_le_add (hU s hN) ?_))
  rw [defSum_eq_mul_log, elimPos_absExists_finset_eq]
  exact mul_le_mul_of_nonneg_right (mul_elimPos_abs_elimEq hD i) (Real.log_natCast_nonneg _)

theorem defSum_dropOmit_elimPos_le (ι : Z₀) (h0 : dropOmitFintype t T T₀ s H i ι ≠ 0) :
    F.val (defSumLogStruct (dropOmitFintype t T T₀ s H i ι) (D.elimPosElimEqGt y)) ≤ U - t.fn227 i := by
  have hres := existsImp_tensorProd_dropOmit_empty t T T₀ s hD hi ι
  have hN : predAbsInlPred t T T₀ (drop s (D.imp3 i) ι) H ≠ 0 := fun h =>
    hres.ne_zero14 (tensorProd_ne_zero h0 (empty_ne_zero t)) (by rw [h]; exact funext fun _ => mul_zero _)
  have h := (F.eq52 hres (D.elimPosElimEqGt y)).trans (F.le_add14 ..)
  rw [F.mul _ _ _ h0 (empty_ne_zero t)] at h
  linarith [hU _ hN, sum_aux_le_defSum t F y, defSum_elimPos_le_sum t hD F y i]

theorem aux450 [Nonempty V] [Nonempty Z₀] {G : ℝ} (hG : Flat.halfPerimeter (D.elimPosElimEqGt y) ≤ G)
    (hs : G * Real.log (Fintype.card Z₀) ≤ t.fn227 i) (h0 : predAbsInlPred t T T₀ s (insert i H) ≠ 0) :
    F.val (defSumLogStruct (predAbsInlPred t T T₀ s (insert i H)) (D.elimPosElimEqGt y)) ≤
      U + mul6 (D.pos '' {a | D.impOption a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2 := by
  have hg : F.g (D.elimPosElimEqGt y) ≤ G := (F.le_halfPerimeter _).trans hG
  have x2 := Real.log_natCast_nonneg (Fintype.card Z₀)
  have h6 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h8 : 0 ≤ G * Real.log 2 := mul_nonneg ((F.zero_le8 _).trans hg) h6.le
  have hV : 0 ≤ mul6 (D.pos '' {a | D.impOption a = some i}) * Real.log (Fintype.card Z₀) :=
    mul_nonneg (zero_le_mul (Set.toFinite _).isBounded) x2
  set R := (-1 : ℚ) • ∑ ι, dropOmitFintype t T T₀ s H i ι with hR
  have hsum : predAbsInlPred t T T₀ s (insert i H) = fn113 t T T₀ s H i + R := by
    rw [eq_predAbs_insert_add t T T₀ s H i hD, hR, neg_one_smul, add_neg_cancel_right]
  have h9 : R ≠ 0 → F.val (defSumLogStruct R (D.elimPosElimEqGt y)) ≤ U := fun h => by
    have := F.sum_le7 _ (D.elimPosElimEqGt y) (defSum_dropOmit_elimPos_le t T T₀ s hD hi F y hU) (right_ne_zero_of_smul h)
    rw [hR, F.smul (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right hg x2]
  rw [hsum] at h0 ⊢
  by_cases hI : fn113 t T T₀ s H i = 0
  · rw [hI, zero_add] at h0 ⊢
    linarith [h9 h0]
  have x3 := defSum_elimPos_le_add t T T₀ s hD hi F y hU hI
  by_cases h10 : R = 0
  · rw [h10, add_zero]
    linarith
  have hunit : F.val (defSumLogStruct (allEq (A := Bool) univ) (D.elimPosElimEqGt y)) ≤ G * Real.log 2 := (div_le_iff₀ h6).1 hg
  exact (F.add _ _ _ hI h10 h0).trans (add_le_add (max_le x3 (by linarith [h9 h10])) hunit)

end CoreLib.Networks.NSAux2
