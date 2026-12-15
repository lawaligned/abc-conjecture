module

public import Arithmetic.CoreLib.Networks.PointOfEqExpDiv
public import Arithmetic.CoreLib.Networks.Paired

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NS
variable {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ]

open Classical in
@[reducible] def eqOptionOne (a : ι → LabelledNetwork A) : ImpImp where
  L := Σ i, (a i).L
  X p := Option ((a p.1).X p.2)
  d p := (a p.1).d p.2
  wt p o := o.elim 0 ((a p.1).wt p.2)
  blank _ := none
  blankEqZero _ := rfl

@[reducible] def eqUnitEq (a : ι → LabelledNetwork A) (v : Matrix ρ ι ℚ) : Struct50 (eqOptionOne a) (ρ × A) where
  O := ι
  Z := Unit
  T i _ k x := v k.1 i * Network.impEqNoneSum (X := fun i => (a i).X) i ((a i).T k.2) x
  w i := (a i).field7

def fn207 (ρ A : Type) [Fintype A] (c : ℝ) : ρ → LabelledNetwork A := fun _ => (LabelledNetwork.eqEq8 A).up c

open Classical in
def recOneEqGtOne (c : ℝ) (k : ρ × A) : ∀ l, (LabelledNetwork.fn170 (fn207 ρ A c)).X l :=
  Option.rec k.1 fun p => if p.1 = k.1 then some k.2 else none

theorem injective_recOne_eq (c : ℝ) : Function.Injective (recOneEqGtOne (ρ := ρ) (A := A) c) := by
  classical
  rintro ⟨r, ω⟩ ⟨r', ω'⟩ e
  obtain rfl : r = r' := congrFun e none
  have key : ∀ ω : A, recOneEqGtOne c (r, ω) (some ⟨r, ()⟩) = some ω := fun _ => ite_eq_left rfl
  rw [Option.some_injective _ ((key ω).symm.trans ((congrFun e _).trans (key ω')))]

theorem recOne_eq_one (c : ℝ) (k : ρ × A) : (LabelledNetwork.fn170 (fn207 ρ A c)).T k (recOneEqGtOne c k) = 1 := by
  refine (ite_eq_left rfl).trans ((impEq_eq_eq (X := fun r => (fn207 ρ A c r).X) (x := fun _ => k.2)
    (fun j _ hj => ite_eq_right hj) fun _ => ite_eq_left rfl).trans (ite_eq_left rfl))

theorem eq_recOne {c : ℝ} {k : ρ × A} {z} (h : (LabelledNetwork.fn170 (fn207 ρ A c)).T k z ≠ 0) : z = recOneEqGtOne c k := by
  classical
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
  obtain ⟨h3, x, hx, h4⟩ := ne_imp_eq_none h2
  have h5 : x () = k.2 := (ite_ne_right_iff.1 h4).1
  funext l
  rcases l with _ | ⟨r, l⟩
  · exact h1
  · by_cases hr : r = k.1
    · subst hr
      exact (hx l).trans ((congrArg some h5).trans (ite_eq_left rfl).symm)
    · exact (h3 r l hr).trans (ite_eq_right hr).symm

variable (s c : ℝ) (a : ι → LabelledNetwork A) (v : Matrix ρ ι ℚ)

def recRecOneRec (i : ι) (k : ρ × A) (x : ∀ l, (eqOptionOne a).X l) : ∀ l, (eqGt20 s (fn207 ρ A c) a v).X l :=
  Sum.rec (recOneEqGtOne c k) (Option.rec i x)

theorem eqGt_eq (i k x) : (eqGt20 s (fn207 ρ A c) a v).T (recRecOneRec s c a v i k x) = (eqUnitEq a v).T i () k x := by
  classical
  refine (sum_eq_single k (fun β _ hβ => sum_eq_zero fun α _ => ?_) (by simp)).trans ?_
  · refine mul_eq_zero_of_left (mul_eq_zero_of_right _ (not_not.1 fun h => hβ ?_)) _
    exact (injective_recOne_eq c (eq_recOne h)).symm
  · refine (sum_eq_single (i, k.2) (fun α _ hα => ?_) (by simp)).trans ?_
    · by_cases h1 : k.2 = α.2
      · exact mul_eq_zero_of_right _ (ite_eq_right fun h2 : i = α.1 => hα (Prod.ext h2.symm h1.symm))
      · exact mul_eq_zero_of_left (mul_eq_zero_of_left (ite_eq_right h1) _) _
    · exact congrArg₂ (· * ·) ((congrArg₂ (· * ·) (ite_eq_left rfl) (recOne_eq_one c k)).trans (mul_one _))
        (ite_eq_left rfl)

theorem eq_recRec2 (z) (h : (eqGt20 s (fn207 ρ A c) a v).T z ≠ 0) : ∃ i k x, z = recRecOneRec s c a v i k x := by
  obtain ⟨β, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨α, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  have h3 := eq_recOne (right_ne_zero_of_mul (left_ne_zero_of_mul h2))
  refine ⟨z (.inr none), β, fun p => z (.inr (some p)), funext ?_⟩
  rintro (l | _ | p)
  exacts [congrFun h3 l, rfl, rfl]

theorem eqGt_recRec_eq_add (i k x) : (eqGt20 s (fn207 ρ A c) a v).fn149 (recRecOneRec s c a v i k x) =
    c + ((a i).field7 + ∑ l, (eqOptionOne a).wt l (x l)) - s * Real.log (Fintype.card A) := by
  have h1 : ∑ l, (LabelledNetwork.fn170 (fn207 ρ A c)).wt l (recOneEqGtOne c k l) = c := by
    refine (Fintype.sum_option _).trans
      ((congrArg₂ (· + ·) (zero_add c) (sum_eq_zero fun p _ => ?_)).trans (add_zero c))
    change Option.elim (recOneEqGtOne c k (some p)) 0 (fun _ => (0 : ℝ)) = 0
    cases recOneEqGtOne c k (some p) <;> rfl
  have h2 : ∑ l, (LabelledNetwork.fn170 a).wt l (Option.rec (motive := (LabelledNetwork.fn170 a).X) i x l) =
      (a i).field7 + ∑ l, (eqOptionOne a).wt l (x l) := Fintype.sum_option _
  refine (congrArg₂ (· + ·) ((Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) h1 h2)) rfl).trans ?_
  change _ + (0 + 0 + -(s * Real.log (Fintype.card A))) = _
  ring

theorem eqGt_eq_exp_sub (F : Flat) {c G : ℝ} (hc : c = 0) (hG : 0 < G) : (eqGt20 s (fn207 ρ A c) a v).ex F G =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) * (eqUnitEq a v).ex F s s G := by
  let b := ((eqUnitEq a v).eqRecEqZ s s).up (-(s * Real.log (Fintype.card A)))
  have key : b.Eq16 (eqGt20 s (fn207 ρ A c) a v) ∧ (eqGt20 s (fn207 ρ A c) a v).Eq16 b := by
    refine and7 (fun x => recRecOneRec s c a v (x .o) (x .t) fun l => x (.fn99 l)) ?_ (fun x x' e => ?_)
      (fun x => (eqGt_eq s c a v _ _ _).symm) (fun z hz => ?_) fun x _ => ?_
    · rintro (l | _ | p) x₁ x₂ e
      · have : x₁ .t = x₂ .t := e .t (by rcases l with _ | p <;> exact (zero_add _).symm)
        exact congrFun (congrArg (recOneEqGtOne c) this) l
      exacts [e .o rfl, e (.fn99 p) rfl]
    · funext l
      rcases l with _ | _ | _ | p
      exacts [congrFun e (.inr none), rfl, injective_recOne_eq c (funext fun l => congrFun e (.inl l)),
        congrFun e (.inr (some p))]
    · obtain ⟨i, k, x, rfl⟩ := eq_recRec2 s c a v z hz
      exact ⟨NS3.recDefEqGt i () k x, rfl⟩
    · obtain ⟨i, _, k, x, rfl⟩ := NS3.eq_recDef x
      refine Eq.trans ?_ (eqGt_recRec_eq_add s c a v i k x).symm
      have := (eqUnitEq a v).eqRec_recDef_eq_add s s i () k x
      simp only [Network.fn149, add_zero] at this
      refine (congrArg₂ (· + ·) this rfl).trans ?_
      change _ + (0 + -(s * Real.log (Fintype.card A))) = _
      rw [hc]
      ring
  exact (le_antisymm (key.2.le257 F hG) (key.1.le257 F hG)).trans (Network.eq_exp_div_mul F _ _)

@[reducible] def eqUnitEqElimEqUnit : Struct50 (eqOptionOne a) (ρ × A) where
  O := ι ⊕ ρ × A
  Z := Unit
  T := Sum.elim (eqUnitEq a v).T (Struct50.eq58 (eqOptionOne a) (ρ × A)).T
  w := Sum.elim (eqUnitEq a v).w fun _ => 0

theorem eqOption_existsImp_eqUnit : (Struct50.eq58 (eqOptionOne a) (ρ × A)).ExistsImpEq (eqUnitEqElimEqUnit a v) :=
  .existsImp .inr id (fun _ _ => rfl) fun _ => le_rfl

theorem eqUnit_aux_inl_eq : (eqUnitEqElimEqUnit a v).aux36 .inl = eqUnitEq a v := rfl

def elimZeroDef (ρ : Type) (a : ι → LabelledNetwork A) : ι ⊕ ρ → LabelledNetwork A := Sum.elim a (fn207 ρ A 0)

open Classical in
def absInlEq13 (o : ι ⊕ ρ × A) (x : ∀ l, (eqOptionOne a).X l) : ∀ l, (eqOptionOne (elimZeroDef ρ a)).X l
  | ⟨.inl i, l⟩ => x ⟨i, l⟩
  | ⟨.inr r, _⟩ => o.elim (fun _ => none) fun k => if r = k.1 then some k.2 else none

theorem impEq_eq_gt_eq (i : ι) (T : (∀ l, (a i).X l) → ℚ) (x) :
    Network.impEqNoneSum (X := fun i => (a i).X) i T x =
      Network.impEqNoneSum (X := fun j => (elimZeroDef ρ a j).X) (.inl i) T (absInlEq13 a (.inl i) x) := by
  by_cases h : (∀ j l, j ≠ i → x ⟨j, l⟩ = none) ∧ ∃ y : ∀ l, (a i).X l, ∀ l, x ⟨i, l⟩ = some (y l)
  · obtain ⟨h1, y, hy⟩ := h
    refine (impEq_eq_eq h1 hy).trans (impEq_eq_eq (X := fun j => (elimZeroDef ρ a j).X) (i := .inl i) (x := y)
      (z := absInlEq13 a (.inl i) x) ?_ hy).symm
    rintro (j | r) l hj
    exacts [h1 j l fun e => hj (congrArg _ e), rfl]
  · refine Eq.trans (b := 0) (not_not.1 fun h' => h ?_) (Eq.symm (not_not.1 fun h' => h ?_))
    · obtain ⟨h1, y, hy, -⟩ := ne_imp_eq_none h'
      exact ⟨h1, y, hy⟩
    · obtain ⟨h1, y, hy, -⟩ := ne_imp_eq_none h'
      exact ⟨fun j l hj => h1 (.inl j) l fun e => hj (Sum.inl_injective e), y, hy⟩

open Classical in
theorem impEq_eq_gt_elimZero (k : ρ × A) (ω : A) (x) :
    Network.impEqNoneSum (X := fun j => (elimZeroDef ρ a j).X) (.inr k.1) ((LabelledNetwork.eqEq8 A).T ω) (absInlEq13 a (.inr k) x) =
      if k.2 = ω ∧ x = (eqOptionOne a).blank then 1 else 0 := by
  by_cases hx : x = (eqOptionOne a).blank
  · refine (impEq_eq_eq (X := fun j => (elimZeroDef ρ a j).X) (i := .inr k.1) (x := fun _ => k.2) ?_
      fun _ => ite_eq_left rfl).trans (ite_congr (propext (and_iff_left hx).symm) (fun _ => rfl) fun _ => rfl)
    rintro (j | r) l hj
    exacts [congrFun hx ⟨j, l⟩, ite_eq_right fun e => hj (congrArg _ e)]
  · refine Eq.trans (not_not.1 fun h' => hx (funext fun p => ?_)) (ite_eq_right fun e => hx e.2).symm
    exact (ne_imp_eq_none h').1 (.inl p.1) p.2 Sum.inl_ne_inr

theorem sum_eqOption_elimZero_absInl (o : ι ⊕ ρ × A) (x) :
    ∑ l, (eqOptionOne (elimZeroDef ρ a)).wt l (absInlEq13 a o x l) = ∑ l, (eqOptionOne a).wt l (x l) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sum_type]
  refine add_eq_left.2 (sum_eq_zero fun r _ => sum_eq_zero fun l _ => ?_)
  change Option.elim (absInlEq13 a o x ⟨.inr r, l⟩) 0 (fun _ => (0 : ℝ)) = 0
  cases absInlEq13 a o x ⟨.inr r, l⟩ <;> rfl

theorem eqUnit_eqRec_eqUnit_elimZero [DecidableEq ρ] (h : ℝ) :
    ((eqUnitEqElimEqUnit a v).eqRecEqZ h s).Eq16 ((eqUnitEq (elimZeroDef ρ a) (Matrix.fromCols v 1)).eqRecEqZ h s) := by
  classical
  refine aux248 (fun x => NS3.recDefEqGt (Sum.map id Prod.fst (x .o)) () (x .t) (absInlEq13 a (x .o) fun l => x (.fn99 l)))
    ?_ (fun x => ?_) fun x _ => ?_
  · rintro (_ | _ | _ | ⟨i | r, l⟩) x₁ x₂ e
    exacts [congrArg (Sum.map id Prod.fst) (e .o rfl), rfl, e .t rfl, e (.fn99 ⟨i, l⟩) rfl,
      congrArg (fun o => absInlEq13 a o (fun l => x₁ (.fn99 l)) ⟨.inr r, l⟩) (e .o rfl)]
  · obtain ⟨o, _, k, x, rfl⟩ := NS3.eq_recDef x
    rcases o with i | k'
    · exact congrArg (v k.1 i * ·) (impEq_eq_gt_eq a i _ x)
    · refine Eq.trans ?_ (congrArg ((1 : Matrix ρ ρ ℚ) k.1 k'.1 * ·) (impEq_eq_gt_elimZero a k' k.2 x).symm)
      change (Struct50.eq58 (eqOptionOne a) (ρ × A)).T k' () k x = _
      simp only [Matrix.one_apply, Prod.ext_iff, ite_mul, one_mul, zero_mul, eq_comm (a := k.1), and_assoc, ite_and]
  · obtain ⟨o, _, k, x, rfl⟩ := NS3.eq_recDef x
    refine (Struct50.eqRec_recDef_eq_add _ _ _ _ _ _ _).trans_le (le_of_le_of_eq ?_ (Struct50.eqRec_recDef_eq_add _ _ _ _ _ _ _).symm)
    refine add_le_add ?_ (sum_eqOption_elimZero_absInl a o x).ge
    rcases o with i | k'
    exacts [le_rfl, (add_zero (0 : ℝ)).ge]

end CoreLib.Networks.NS
