module

public import Arithmetic.CoreLib.Networks.EqElimOneEq
public import Arithmetic.CoreLib.Networks.SSupLe

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NS2
open Network
open Flat (halfPerimeter)
variable (F : Flat) {a b : Network}

theorem eq_halfPerimeter {V : Type} [Fintype V] [DecidableEq V] (y : V → Plane) : F.g y = halfPerimeter y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [ImpZeroImp.g, F.impFintypeDecidableEqFintypeImp _ _ fun u => hV.elim u, zero_div, ← halfPerimeter_eq_gt_eq_zero (V := V) 0]
    exact congrArg halfPerimeter (Subsingleton.elim ..)
  · exact F.eq_halfPerimeter y

theorem eq_field2 (hV : IsEmpty a.V) (ha : a.T ≠ 0) : a.fn243 F = a.field7 := by
  rw [fn243, show a.wt = 0 from Subsingleton.elim .., ImpFintypeImp.sSup_zero_eq _ ha, eqGt_eq_defSum,
    F.impFintypeDecidableEqFintypeImp _ _ fun u => hV.elim u, zero_add]

theorem mul_ne_zero2 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨Sum.rec x x', _root_.mul_ne_zero hx hx'⟩

theorem mul_eq_add2 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).fn243 F = a.fn243 F + b.fn243 F := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 ha
  obtain ⟨x₁, -⟩ := Function.ne_iff.1 hb
  let y : a.V ⊕ b.V → Plane := Sum.elim a.y b.y
  have h1 := eqGt_sSup_tensorProd_eq F.toImpZeroImp y (push_ne_zero ha Sum.inl) (push_ne_zero hb Sum.inr)
    (fun o α => ∑ v with Sum.inl v = o, a.wt v (α v)) fun o β => ∑ v with Sum.inr v = o, b.wt v (β v)
  rw [eqGt_sSup_push_eq _ _ ha, eqGt_sSup_push_eq _ _ hb] at h1
  let : ∀ v : a.V ⊕ b.V, Fintype ((a.mul b).X v) := (a.mul b).arg35
  have h2 : (eqGtG_nonneg F.toImpZeroImp y).sSupAbsExistsImpZero (X := (a.mul b).X) (a.mul b).T (a.mul b).wt =
      (eqGtG_nonneg F.toImpZeroImp a.y).sSupAbsExistsImpZero a.T a.wt + (eqGtG_nonneg F.toImpZeroImp b.y).sSupAbsExistsImpZero b.T b.wt := by
    refine Eq.trans (le_antisymm ?_ ?_) h1
    · refine (eqGtG_nonneg F.toImpZeroImp y).sSup_le_sSup7 (X := (a.mul b).X) (Y := fun _ => (∀ v, a.X v) × ∀ v, b.X v)
        (Sum.rec (fun v x => (Function.update x₀ v x, x₁)) fun v x => (x₀, Function.update x₁ v x))
        (fun z => congrArg₂ (· * ·) (congrArg a.T (funext fun _ => (Function.update_self ..).symm))
          (congrArg b.T (funext fun _ => (Function.update_self ..).symm))) (mul_ne_zero2 ha hb) ?_
      rintro (v | v) x
      · simp only [Sum.inl.injEq, filter_eq', mem_univ, ite_true, sum_singleton, reduceCtorEq, filter_false,
          sum_empty, add_zero]
        exact (congrArg (a.wt v) (Function.update_self ..)).ge
      · simp only [Sum.inr.injEq, filter_eq', mem_univ, ite_true, sum_singleton, reduceCtorEq, filter_false,
          sum_empty, zero_add]
        exact (congrArg (b.wt v) (Function.update_self ..)).ge
    · refine (eqGtG_nonneg F.toImpZeroImp y).sSup_le_sSup7 (X := fun _ => (∀ v, a.X v) × ∀ v, b.X v) (Y := (a.mul b).X)
        (Sum.rec (fun v x => x.1 v) fun v x => x.2 v) (fun z => by rfl)
        (tensorProd_ne_zero (push_ne_zero ha _) (push_ne_zero hb _)) ?_
      rintro (v | v) x <;> simp [mul, filter_eq']
  change (eqGtG_nonneg F.toImpZeroImp y).sSupAbsExistsImpZero (X := (a.mul b).X) (a.mul b).T (a.mul b).wt + (a.field7 + b.field7) = _
  rw [h2, fn243, fn243]
  ring

open Classical in
@[reducible] def piProd {M : Type} [Fintype M] (Y : M → Network) : Network where
  V := Σ m, (Y m).V
  X p := (Y p.1).X p.2
  T z := ∏ m, (Y m).T fun l => z ⟨m, l⟩
  y p := (Y p.1).y p.2
  wt p := (Y p.1).wt p.2
  field7 := ∑ m, (Y m).field7

theorem piProd_eq_sum_eq_gt {M : Type} [Fintype M] (Y : M → Network) (z : ∀ p, (piProd Y).X p) :
    (piProd Y).fn149 z = ∑ m, (Y m).fn149 fun l => z ⟨m, l⟩ := by
  have : (piProd Y).fn149 z = ∑ p : Σ m, (Y m).V, (Y p.1).wt p.2 (z p) + ∑ m, (Y m).field7 := rfl
  rw [this, Fintype.sum_sigma, ← sum_add_distrib]
  rfl

theorem piProd_ne_zero {M : Type} [Fintype M] {Y : M → Network} (h : ∀ m, (Y m).T ≠ 0) : (piProd Y).T ≠ 0 := by
  choose x hx using fun m => Function.ne_iff.1 (h m)
  exact Function.ne_iff.2 ⟨fun p => x p.1 p.2, prod_ne_zero_iff.2 fun m _ => hx m⟩

theorem piProd_pred_piProd_eq {M M' : Type} [Fintype M] [Fintype M'] (e : M' ≃ M) (Y : M → Network) :
    (piProd Y).Pred28 (piProd fun m => Y (e m)) :=
  Pred28.aux207 (a := piProd Y) (b := piProd fun m => Y (e m)) (fun p => ⟨e p.1, p.2⟩) (fun _ => rfl) (fun _ _ => True)
    (fun _ x => x) (fun z _ => (e.prod_comp fun m => (Y m).T fun l => z ⟨m, l⟩).symm) (fun _ _ _ => trivial)
    fun z _ => by
      rw [piProd_eq_sum_eq_gt, piProd_eq_sum_eq_gt]
      exact (e.sum_comp fun m => (Y m).fn149 fun l => z ⟨m, l⟩).ge

theorem piProd_eq_sum2 {M : Type} [Fintype M] [IsEmpty M] (Y : M → Network) (h : ∀ m, (Y m).T ≠ 0) :
    (piProd Y).fn243 F = ∑ m, (Y m).fn243 F := by
  rw [eq_field2 F (a := piProd Y) ⟨fun p => isEmptyElim p.1⟩ (piProd_ne_zero h)]
  simp

theorem piProd_eq_none_mul {M : Type} [Fintype M] (Y : Option M → Network) (h : ∀ m, (Y m).T ≠ 0) :
    (piProd Y).fn243 F = ((Y none).mul (piProd fun m => Y (some m))).fn243 F := by
  refine le_antisymm (Pred28.le276 F ?_ (piProd_ne_zero h)) (Pred28.le276 F ?_ (mul_ne_zero2 (h _) (piProd_ne_zero fun _ => h _)))
  · refine Pred28.aux207 (a := piProd Y) (Sum.elim (fun l => ⟨none, l⟩) fun p => ⟨some p.1, p.2⟩)
      (Sum.rec (fun _ => rfl) fun _ => rfl) (fun _ _ => True) (Sum.rec (fun _ x => x) fun _ x => x)
      (fun z _ => by exact Fintype.prod_option _) (fun _ _ _ => trivial) fun z _ => ?_
    exact ((piProd_eq_sum_eq_gt Y z).trans <| (Fintype.sum_option _).trans <|
      Eq.symm <| (mul_eq_gt_inl_add_eq_gt ..).trans (congrArg _ (piProd_eq_sum_eq_gt ..))).le
  · refine Pred28.aux207 (b := piProd Y)
      (fun p => match p with | ⟨none, l⟩ => .inl l | ⟨some m, l⟩ => .inr ⟨m, l⟩)
      (fun p => match p with | ⟨none, _⟩ => rfl | ⟨some _, _⟩ => rfl) (fun _ _ => True)
      (fun p => match p with | ⟨none, _⟩ => fun x => x | ⟨some _, _⟩ => fun x => x)
      (fun z _ => Eq.symm (Fintype.prod_option _)) (fun _ _ _ => trivial) fun z _ => ?_
    exact ((piProd_eq_sum_eq_gt ..).trans <| (Fintype.sum_option _).trans <|
      Eq.symm <| (mul_eq_gt_inl_add_eq_gt ..).trans (congrArg _ (piProd_eq_sum_eq_gt ..))).ge

theorem piProd_eq_sum {M : Type} [Fintype M] (Y : M → Network) (h : ∀ m, (Y m).T ≠ 0) : (piProd Y).fn243 F = ∑ m, (Y m).fn243 F := by
  revert Y
  refine Fintype.induction_empty_option
    (P := fun M _ => ∀ Y : M → Network, (∀ m, (Y m).T ≠ 0) → (piProd Y).fn243 F = ∑ m, (Y m).fn243 F)
    (fun M' M _ e ih Y h => ?_) (fun Y h => ?_) (fun M _ ih Y h => ?_) M
  · let : Fintype M' := .ofEquiv M e.symm
    rw [← e.sum_comp, ← ih (fun m => Y (e m)) fun m => h _]
    refine le_antisymm (Pred28.le276 F (piProd_pred_piProd_eq e Y) (piProd_ne_zero h)) ?_
    have := Pred28.le276 F (piProd_pred_piProd_eq e.symm fun m => Y (e m)) (piProd_ne_zero fun m => h _)
    simpa only [e.apply_symm_apply] using this
  · exact piProd_eq_sum2 F Y h
  · rw [piProd_eq_none_mul F Y h, mul_eq_add2 F (h _) (piProd_ne_zero fun _ => h _), ih _ fun _ => h _, Fintype.sum_option]

@[reducible] def pow (a : Network) (n : ℕ) : Network where
  V := a.V
  X v := Fin n → a.X v
  T := powerOf n a.T
  y := a.y
  wt v x := ∑ i, a.wt v (x i)
  field7 := n * a.field7

theorem pow_eq_mul (ha : a.T ≠ 0) (n : ℕ) : (pow a n).fn243 F = n * a.fn243 F := by
  rw [fn243, fn243, mul_add, ← ImpFintypeImp.sSup_powerOf_eq_gt _ ha]

theorem pow_eq_sum_eq (a : Network) (n : ℕ) (z : ∀ v, (pow a n).X v) : (pow a n).fn149 z = ∑ i, a.fn149 fun v => z v i := by
  have : (pow a n).fn149 z = ∑ v : a.V, ∑ i, a.wt v (z v i) + n * a.field7 := rfl
  rw [this, sum_comm]
  simp [fn149, sum_add_distrib]

open Classical in
@[reducible] def fn225 (a : Network) (u : a.V) {M : Type} (c : a.X u → M) (n : ℕ) (k : M → ℕ) : Network :=
  { pow a n with T := fun z => if abs3 c (z u) = k then powerOf n a.T z else 0 }

theorem le175 (ha : a.T ≠ 0) (u : a.V) {M : Type} (c : a.X u → M) {s : ℝ}
    (h : ∀ n k, (fn225 a u c n k).T ≠ 0 → (fn225 a u c n k).fn243 F ≤ n * s) : a.fn243 F ≤ s := by
  classical
  rw [fn243, ← le_sub_iff_add_le]
  refine ImpFintypeImp.sSup_le3 _ ha fun n τ hp => ?_
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hp
  have hT (z : ∀ v, Fin n → a.X v) (hz : ∀ v, abs3 (fun a => a) (z v) = τ v) :
      eq7 (fun _ a => a) a.T n τ z = (fn225 a u c n (abs3 c (z₀ u))).T z :=
    (eq_powerOf _ _ hz).trans
      (ite_eq_left (abs_eq_abs2 c ((hz u).trans (abs_eq2 hz₀ u).symm))).symm
  have h0 : (fn225 a u c n (abs3 c (z₀ u))).T ≠ 0 :=
    Function.ne_iff.2 ⟨z₀, hT z₀ (abs_eq2 hz₀) ▸ hz₀⟩
  have h1 := (eqGtG_nonneg F.toImpZeroImp a.y).add_le_mul_sSup3 (n := 1) (T := (fn225 a u c n (abs3 c (z₀ u))).T)
    (wt := (pow a n).wt) (w := sumMulNamespace a.wt τ) (fun _ x _ => x) (fun v x => abs3 (fun a => a) x = τ v)
    (fun z hz => by simp [powerOf, hT z hz]) (fun _ => eq_zero53 _ _)
    (fun z hz => by simp [sumMul_eq_sum a.wt hz]) hp
  have h2 : (eqGtG_nonneg F.toImpZeroImp a.y).sSupAbsExistsImpZero (fn225 a u c n (abs3 c (z₀ u))).T (pow a n).wt + n * a.field7 ≤ n * s := h n _ h0
  rw [Nat.cast_one, one_mul] at h1
  linarith

end CoreLib.Networks.NS2
