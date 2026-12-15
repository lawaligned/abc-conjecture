module

public import Arithmetic.CoreLib.Networks.AbsInlEq
public import Arithmetic.CoreLib.Networks.DefSumEqGtIndicMemMulLe

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSAux2
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : FintypeDecidableEqFintypeDecidableEqFintype B} (t : Imp5 D Z W) (T : fn2 B Z W V X) (T₀ : fn2 B Z₀ W₀ V X₀)

def eq58 : (∀ p, fn206 (fun v => X v × X₀ v) (fun _ : Q D => Omega Z₀ W₀ t) p) → ℚ :=
  Pred56 (wt t T T₀ fun _ => univ) (absInlEqGtIndic t (fun _ => True) (ExistsMemElimEq univ) fun q z => z (fn180 D q))

def elimEqGtInlElim : (((∀ v, X₀ v) × (B → Z₀) × (B → W₀)) × (∀ v, X v) × ImpAbbrevAbbrevAux t) × (Z₀ → ImpAbbrevAbbrevAux t) ≃
    ImpImp Z₀ W₀ X X₀ t × ImpAbbrevAbbrevAux t where
  toFun h := (((fun v => (h.1.2.1 v, h.1.1.1 v), h.1.1.2), h.2), h.1.2.2)
  invFun h := (((fun v => (h.1.1.1 v).2, h.1.1.2), fun v => (h.1.1.1 v).1, h.2), h.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem existsImp_tensorProd_aux_eq_gt_eq_gt :
    ExistsImpEq (tensorProd (tensorProd (fn175 T₀ fun _ => True) (actOn t T)) (aux3 (X := fun (_ : Z₀) _ => AbbrevAuxEq t × Aux t) fun _ => fn22 t V ∅))
      (tensorProd (fn22 t V ∅) (eq58 t T T₀)) := by
  simp only [fn175, actOn, fn22, eq58, aux_eq_gt_pred, tensorProd_pred_eq_pred]
  refine existsImp_pred ((elimEqGtInlElim t).trans (eqOneInvFun2 t fun g b => some (g.2.1 b))) (fun h => ?_) ?_
  · simp [wt, eqOneInvFun2, fn16, elimEqGtInlElim]
  rintro (v | q)
  · refine Loc.loc7 (fun x => (Classical.arbitrary _, x.1.2, x.1.1)) fun h _ x => ?_
    simp [absInlEq24, absInlEq30, elimEqGt20, absInlEqGtIndic, eqOneInvFun2, elimEqGtInlElim, indic_and_eq_indic_mul_indic, mul_comm]
  refine Loc.loc7 (fun x : ((Z₀ × W₀) × AbbrevAuxEq t × Aux t) × (Z₀ → AbbrevAuxEq t × Aux t) => (x.2 x.1.1.1, x.1.1,
    Function.update (fun ι => (x.2 ι).1) x.1.1.1 x.1.2.1, x.1.2.2)) fun h _ x => ?_
  simp only [absInlEq24, absInlEq30, elimEqGt20, absInlEqGtIndic, gen, fn142, Sum.elim_inr, Equiv.trans_apply, eqOneInvFun2, elimEqGtInlElim,
    Equiv.coe_fn_mk, aux_one_eq_elim, Option.elim_some, eq_indic_eq2 t (not_existsMem_empty q), prod_indic_eq_indic, forall_true_left]
  by_cases e : x.1.1.1 = h.1.1.2.1 (fn180 D q)
  · have hk := eq_gt_aux_eq_update_eq_gt t (fun b => some (h.1.1.2.1 b)) (h.1.2.2, h.2) q rfl
    have h6 : indic (∀ ι, (x.2 ι).1 = aux15 t q (h.2 ι)) =
        indic ((x.2 x.1.1.1).1 = aux15 t q (h.2 x.1.1.1)) *
          indic (∀ ι, ι ≠ x.1.1.1 → (x.2 ι).1 = aux15 t q (h.2 ι)) := by
      rw [← indic_and_eq_indic_mul_indic]
      refine indic_eq_indic ⟨fun k => ⟨k _, fun ι _ => k ι⟩, fun k ι => ?_⟩
      by_cases hι : ι = x.1.1.1
      exacts [hι ▸ k.1, k.2 ι hι]
    simp only [congrFun hk, ← e, Function.update_self, h6]
    rw [indic_ne_imp_update t (fun ι => (x.2 ι).1) fun ι => aux15 t q (h.2 ι)]
    ring
  · simp [indic_eq_zero e]

def absInlEq23 {Y : V → Type} (ι : Z₀) : ∀ p : V ⊕ Q D, fn206 Y (fun _ : Q D => Omega Z₀ W₀ t) p → Z₀
  | .inl _, _ => ι
  | .inr _, x => x.1.1

theorem eq_pred_eq_gt_univ_eq_gt (z₀ : B → Z₀) : eq58 t T T₀ = Pred56 (wt t T T₀ fun _ => univ) fun p h x =>
    absInlEqGtIndic t (Pred57 univ) (ExistsMemElimEq univ) (fun q z => z (fn180 D q)) p h x *
      indic (∀ b, p ∈ absExistsEqInrAnd V (fun q => fn180 D q = b) → absInlEq23 t (z₀ b) p x = h.1.2.1 b) := by
  rw [eq58]
  congr 1
  funext p h x
  rcases p with v | q
  · simp [absInlEqGtIndic]
  · by_cases e : x.1.1 = h.1.2.1 (fn180 D q) <;> simp [absInlEqGtIndic, gen, absInlEq23, e]

omit [Fintype B] [DecidableEq B] in
theorem pred_univ_inl {a : D.A} (ha : D.NeNoneOr a) : Pred57 univ (.inl a : Q D) :=
  ha.imp (fun h => let ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h; ⟨i, mem_univ i, hi⟩) fun h => ⟨rfl, h⟩

variable {ε γ₀ : ℝ} (hD : D.And3 ε γ₀) (F : Flat) (y : V → Plane)
include hD

omit [Fintype B] [DecidableEq V] in
theorem absExists_eq_gt_pred (b : B) : (absExistsEqInrAnd V fun q : Q D => Pred57 univ q ∧ fn180 D q = b).Nonempty :=
  let ⟨a, ha, h⟩ := (hD.eq15 b).1
  ⟨.inr (.inl a), inr_mem_absExists_iff.2 ⟨pred_univ_inl h, ha⟩⟩

theorem mul_elimPos_abs_eq_sub_mul_elimPos (b : B) : mul6 (elimPosElim D '' {q | fn180 D q = b}) - mul6 (elimPosElim D '' {q | Pred57 univ q ∧ fn180 D q = b}) ≤ ε := by
  have h : mul6 (D.pos '' {a | D.node a = b ∧ D.NeNoneOr a}) ≤ mul6 (elimPosElim D '' {q | Pred57 univ q ∧ fn180 D q = b}) := by
    refine mul_le_mul10 ?_ (isBounded_elimPos_abs _)
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨pred_univ_inl ha.2, ha.1⟩, rfl⟩
  linarith [(hD.eq15 b).2, mul_elimPos_abs_le (r := fun q => fn180 D q = b) hD fun _ h => h]

theorem predAbs_eq_gt_univ (z₀ : B → Z₀) (h0 : eq58 t T T₀ ≠ 0) : predAbsInlPred t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (defSumLogStruct (eq58 t T T₀) (D.elimPosElimEqGt y)) ≤ F.val (defSumLogStruct (predAbsInlPred t T T₀ (fun _ => univ) univ) (D.elimPosElimEqGt y)) +
      Fintype.card B * ε * Real.log (Fintype.card Z₀) := by
  have hsub : ∀ b, (absExistsEqInrAnd V fun q : Q D => Pred57 univ q ∧ fn180 D q = b) ⊆ absExistsEqInrAnd V fun q => fn180 D q = b :=
    fun b => absExists_subset_absExists2 fun _ h => h.2
  have h6 : ∀ b, ∀ u ∈ absExistsEqInrAnd V fun q : Q D => Pred57 univ q ∧ fn180 D q = b, ∀ (h : ImpImp Z₀ W₀ X X₀ t) x,
      absInlEqGtIndic t (Pred57 univ) (ExistsMemElimEq univ) (fun q z => z (fn180 D q)) u h x ≠ 0 → absInlEq23 t (z₀ b) u x = h.1.2.1 b := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inl_not_mem_absExists v)
    · obtain ⟨hq, rfl⟩ := inr_mem_absExists_iff.1 hu
      exact aux303 (right_ne_zero_of_mul (left_ne_zero_of_mul hx)) hq
  have v1 := defSum_pred_eq_gt F (D.elimPosElimEqGt y) (wt t T T₀ fun _ => univ) (fun b => absInlEq23 t (z₀ b)) (fun b h => h.1.2.1 b)
    (absExists_eq_gt_pred hD) hsub h6
  have v2 := mul_le_mul_of_nonneg_right (sum_le_card_nsmul univ _ ε fun b _ => mul_elimPos_abs_eq_sub_mul_elimPos hD b)
    (Real.log_natCast_nonneg (Fintype.card Z₀))
  rw [← eq_pred_eq_gt_univ_eq_gt t T T₀ z₀, ← predAbsInlPred] at v1
  simp only [elimPos_absExists_finset_eq] at v1
  rw [card_univ, nsmul_eq_mul] at v2
  exact ⟨pred_ne_zero (absExists_eq_gt_pred hD) hsub h6 (eq_pred_eq_gt_univ_eq_gt t T T₀ z₀ ▸ h0), by linarith⟩

theorem predAbs_eq_gt_univ_ne_zero_and (h0 : T₀ ≠ 0) (hact : t.impEqNoneSum T ≠ 0) : predAbsInlPred t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (defSumLogStruct (T₀.sumImpSum D.node) (Sum.elim y D.pos)) + F.val (defSumLogStruct (t.impEqNoneSum T) (D.elimPosElimEqGt y)) ≤
      F.val (defSumLogStruct (predAbsInlPred t T T₀ (fun _ => univ) univ) (D.elimPosElimEqGt y)) +
        Fintype.card B * ε * Real.log (Fintype.card Z₀) + (1 - Fintype.card Z₀) * ∑ b, t.aux32 b := by
  have hc := (existsImp_push_map_inl T₀).ne_zero14 (push_ne_zero (sumImp_node_ne_zero T₀ hD.field49 h0) _)
  have ha := (existsImp_impEq_actOn t T).ne_zero14 hact
  have he := empty_ne_zero (V := V) t
  have hp : aux3 (X := fun (_ : Z₀) _ => AbbrevAuxEq t × Aux t) (fun _ => fn22 t V ∅) ≠ 0 := aux_ne_zero fun _ => he
  have hres := existsImp_tensorProd_aux_eq_gt_eq_gt t T T₀
  have h6 : eq58 t T T₀ ≠ 0 := fun h => hres.ne_zero14 (tensorProd_ne_zero (tensorProd_ne_zero hc ha) hp)
    (by rw [h]; exact funext fun _ => mul_zero _)
  obtain ⟨hN, v1⟩ := predAbs_eq_gt_univ t T T₀ hD F y (Function.ne_iff.1 h0).choose h6
  refine ⟨hN, ?_⟩
  have v2 := F.eq52 hres (D.elimPosElimEqGt y)
  rw [F.mul _ _ _ (tensorProd_ne_zero hc ha) hp, F.mul _ _ _ hc ha, F.mul _ _ _ he h6, F.aux3 _ fun _ => he,
    le_antisymm (defSum_empty_elimPos_le t hD F y) (sum_aux_le_defSum t F y), sum_const, card_univ, nsmul_eq_mul] at v2
  have v3 := F.eq52 (existsImp_push_map_inl T₀) (D.elimPosElimEqGt y)
  rw [F.push', show D.elimPosElimEqGt y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from funext fun p => by cases p <;> rfl]
    at v3
  linarith [F.eq52 (existsImp_impEq_actOn t T) (D.elimPosElimEqGt y)]

end CoreLib.Networks.NSAux2
