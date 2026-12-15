module

public import Arithmetic.CoreLib.NSAbsSumMem.ExistsFintypeImpFinImp
public import Arithmetic.CoreLib.ZeroLtImpExistsMem.SumBoxProd

@[expose] public section

open Finset

namespace CoreLib.NSAbsSumMem.NSExistsFintypeImp

variable {Q X A B : Type}

def eqGtEqGt3 [DecidableEq Q] (a b c d : Fin 4) (x : Fin 4 → Q) : ℚ := if x a = x b ∧ x c = x d then 1 else 0

def eqGtEq2 [DecidableEq Q] : Bool → (Fin 4 → Q) → ℚ
  | true => eqGtEqGt3 0 1 2 3
  | false => eqGtEqGt3 0 3 1 2

section
variable [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
theorem integral_eqGt_eq (a b c d : Fin 4) : Integral (eqGtEqGt3 (Q := Q) a b c d) := fun x => by
  unfold eqGtEqGt3
  split_ifs
  exacts [⟨1, by simp⟩, ⟨0, by simp⟩]

theorem defSum_eqGt_eq_add [Nonempty Q] (F : ImpZeroImp (Fin 4)) {a b c d : Fin 4} (r : Fin 4 → Bool)
    (hr : r a = true ∧ r b = true ∧ r c = false ∧ r d = false) :
    F.val (defSumLogStruct (eqGtEqGt3 (Q := Q) a b c d) id) = (F.d a b + F.d c d) * Real.log (Fintype.card Q) := by
  have h : ExistsImpAndExistsImpTheoremImp (eqGtEqGt3 (Q := Q) a b c d) (tensorProd (allEq (A := Q) {a, b}) (allEq (A := Q) {c, d})) := by
    have hu : ∀ (u v : Fin 4) (x : Fin 4 → Q), allEq {u, v} x = if x u = x v then 1 else 0 := fun u v x => by
      by_cases h : x u = x v <;> simp [allEq, h]
    refine ⟨ExistsImpEqGtDef.sub' (fun _ x => (x, x)) fun x => ?_, ExistsImpEqGtDef.sub' (fun v x => cond (r v) x.1 x.2) fun x => ?_⟩ <;>
      simp only [eqGtEqGt3, tensorProd, hu, hr, ite_zero_mul_ite_zero, mul_one, Bool.cond_true, Bool.cond_false]
  rw [F.congr h, F.mul _ _ _ (allEq_eq_ne_zero _) (allEq_eq_ne_zero _), F.allEq_eq, F.allEq_eq, add_mul]
  rfl

theorem zeroLt_eqGt_eq_zero [Nonempty Q] {O : MemSetImp} (h : ¬ ExistsImpZeroFin O) :
    ZeroLtImpExistsMem O (eqGtEqGt3 (Q := Q) 0 2 1 3) (boxProd (eqGtEq2 (Q := Q))) := by
  have h6 : eqGtEq2 (Q := Q) true ≠ 0 := Function.ne_iff.2 ⟨fun _ => Classical.arbitrary Q, by simp [eqGtEq2, eqGtEqGt3]⟩
  refine ZeroLtImpExistsMem.aux197 (Integral.boxProd fun i => by cases i <;> exact integral_eqGt_eq _ _ _ _)
    ((ExistsImpEqGtDef.existsImp_boxProd _ true).eq52.ne_zero14 h6) fun F hF => ?_
  have h4 : F.d 0 2 + F.d 1 3 ≤ max (F.d 0 1 + F.d 2 3) (F.d 0 3 + F.d 1 2) := not_lt.1 fun h' => h ⟨F, hF, h'⟩
  have x2 := Real.log_natCast_nonneg (Fintype.card Q)
  rw [defSum_eqGt_eq_add F ![true, false, true, false] (by decide)]
  rcases le_max_iff.1 h4 with h4 | h4
  · refine le_trans ?_ (F.defSum_le_defSum_boxProd _ id true)
    rw [eqGtEq2, defSum_eqGt_eq_add F ![true, true, false, false] (by decide)]
    gcongr
  · refine le_trans ?_ (F.defSum_le_defSum_boxProd _ id false)
    rw [eqGtEq2, defSum_eqGt_eq_add F ![true, false, false, true] (by decide)]
    gcongr

end

theorem eq_gt_eq_gt_of_powerOf_boxProd {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {X : V → Type}
    [∀ v, Fintype (X v)] {W : ι → V → Type} [∀ i v, Fintype (W i v)] {l : ℕ}
    (A : ∀ v, X v → (Fin l → Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    fn15 A (powerOf l (boxProd T)) =
      ∑ ω : Fin l → ι, fn15 (fun v x y => A v x fun k => ⟨ω k, y k⟩) (aux3 fun k => T (ω k)) := by
  have h : powerOf l (boxProd T) = ∑ ω : Fin l → ι, aux3 fun k => oneEqGtZeroTheorem T (ω k) := funext fun z => by
    simp only [powerOf, aux3, boxProd_eq_sum_oneEq, Finset.sum_apply, Fintype.prod_sum]
  rw [h, sum_mem_eq_sum4]
  refine sum_congr rfl fun ω _ => ?_
  rw [eq_gt_eq_gt_eq_gt (Y := fun v => ∀ k, W (ω k) v) A (fun v y k => ⟨ω k, y k⟩)]
  · simp only [aux3, oneEq_eq_gt_eq]
    rfl
  · exact fun v y y' h => funext fun k => sigma_mk_injective (β := fun i => W i v) (congrFun h k)
  · intro z hz v
    choose y hy using fun k => mem_range_eq_gt (prod_ne_zero_iff.1 hz k (mem_univ k)) v
    exact ⟨y, funext hy⟩

def ring [DecidableEq A] [DecidableEq B] (z : Fin 4 → A × B) : ℚ :=
  eqGtEqGt3 0 1 2 3 (fun v => (z v).1) * eqGtEqGt3 0 3 1 2 fun v => (z v).2

theorem aux_eq_gt_ring [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (T : Fin 4 → X → A × B → SignType)
    (x : Fin 4 → X) : aux7 (X := fun _ => X) T ring x = fn249 (fun v x i k => T v x (i, k)) x := by
  rw [aux7, eq_sum_prod_mul _ _ x
    (fun w : A × A × B × B => ![(w.1, w.2.2.1), (w.1, w.2.2.2), (w.2.1, w.2.2.2), (w.2.1, w.2.2.1)])]
  · simp [fn249, Fintype.sum_prod_type, Fin.prod_univ_four, ring, eqGtEqGt3]
  · intro w w' h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    simp_all [Prod.ext_iff]
  · intro z _ hz
    refine ⟨((z 0).1, (z 2).1, (z 0).2, (z 2).2), funext fun v => ?_⟩
    simp only [ring, eqGtEqGt3, ite_zero_mul_ite_zero, ne_eq, ite_eq_right_iff, not_forall] at hz
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hz
    fin_cases v <;> simp [Prod.ext_iff, *]

variable [Fintype Q] [DecidableEq Q] {l L : ℕ}

omit [Fintype Q] in
theorem aux_eq_gt_eq (ω : Fin l → Bool) (z : Fin 4 → Fin l → Q) :
    aux3 (X := fun _ _ => Q) (fun k => eqGtEq2 (ω k)) z =
      ring fun v => Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ => Q) (z v) := by
  have h : ∀ {K : Type} [Fintype K] [DecidableEq K] (a b c d : Fin 4) (y : Fin 4 → K → Q),
      eqGtEqGt3 a b c d y = ∏ k, eqGtEqGt3 a b c d fun v => y v k := fun a b c d y => by
    simp only [eqGtEqGt3, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff, forall_and]
  rw [aux3, ring, h, h, ← Fintype.prod_subtype_mul_prod_subtype fun k => ω k = true]
  congr 1 <;> refine Fintype.prod_congr _ _ fun k => ?_
  · rw [k.2]
    rfl
  · rw [Bool.eq_false_iff.2 k.2]
    rfl

theorem existsLe_mul_and_aux (hQ : Fintype.card Q = 2 ^ L) (ω : Fin l → Bool)
    (T : Fin 4 → X → (Fin l → Q) → SignType) : ∃ f, ExistsLeExists (L * l) f ∧ ∀ x,
      aux7 (X := fun _ => X) T (aux3 (X := fun _ _ => Q) fun k => eqGtEq2 (ω k)) x = f x := by
  set e := Equiv.piEquivPiSubtypeProd (fun k => ω k = true) fun _ => Q with he
  refine ⟨fn249 fun v x i k => T v x (e.symm (i, k)), existsLe2 _
    (p := L * Fintype.card {k // ω k = true}) (q := L * Fintype.card {k // ¬ω k = true}) ?_ ?_ ?_, fun x => ?_⟩
  · rw [← mul_add, Fintype.card_subtype_compl, Nat.add_sub_cancel' (Fintype.card_subtype_le _), Fintype.card_fin]
  · rw [Fintype.card_fun, hQ, pow_mul]
  · rw [Fintype.card_fun, hQ, pow_mul]
  · rw [← aux_eq_gt_ring fun v x w => T v x (e.symm w)]
    exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun z => by
      simp only [aux_eq_gt_eq, ← he, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
      rfl

theorem existsFintype_fin_imp_mul (hQ : Fintype.card Q = 2 ^ L) {θ acc : ℝ} {J : ℕ}
    (h : ExistsFinImpSignTypeFin θ acc J (powerOf l (eqGtEqGt3 (Q := Q) 0 2 1 3)) (powerOf l (boxProd (eqGtEq2 (Q := Q))))) :
    ExistsFintypeImpFinImp (Fin l → Q) (L * l) (J * 2 ^ l) θ acc := by
  obtain ⟨T, e, Z, h⟩ := h
  choose f hf x2 using fun (j : Fin J) (ω : Fin l → Bool) =>
    existsLe_mul_and_aux hQ ω fun v x y => T j v x fun k => ⟨ω k, y k⟩
  refine ⟨Fin J × (Fin l → Bool), inferInstance, fun i => f i.1 i.2, fun i => e i.1, Z, by simp,
    fun i => hf _ _, fun x => ?_⟩
  have hc : powerOf l (eqGtEqGt3 (Q := Q) 0 2 1 3) x = fn114 x := by
    simp only [powerOf, eqGtEqGt3, fn114, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff, forall_and]
    split_ifs <;> simp
  have hs : ∀ j, aux7 (T j) (powerOf l (boxProd (eqGtEq2 (Q := Q)))) x = ∑ ω, (f j ω x : ℚ) := fun j => by
    rw [aux7, eq_gt_eq_gt_of_powerOf_boxProd, Finset.sum_apply]
    exact sum_congr rfl fun ω _ => x2 j ω x
  simpa only [hc, hs, Fintype.sum_prod_type, Rat.cast_sum, Rat.cast_intCast, sum_div] using h x

end CoreLib.NSAbsSumMem.NSExistsFintypeImp
