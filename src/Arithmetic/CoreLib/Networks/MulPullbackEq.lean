module

public import Arithmetic.CoreLib.Networks.ExpSubMulLogCardDivEq

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSAbsInlEq
open LabelledNetwork
variable {A B ι : Type} [Fintype ι] {c : ι → LabelledNetwork A} {e : LabelledNetwork (ι × A)}

theorem loc8 (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, fn126 (x = n ω.1 y) * (c ω.1).T ω.2 y) (hw : ∀ i y, e.fn149 (n i y) ≤ (c i).fn149 y)
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2) (r : ∀ q, (c q.1).X q.2 → e.X (g q))
    (hr : ∀ i y l, n i y (g ⟨i, l⟩) = r ⟨i, l⟩ (y l)) (zero5 : ∀ l, ι → e.X l)
    (hbl : ∀ l, e.d l = 0 ∨ ∀ i j, zero5 l i = zero5 l j) (hn : ∀ i y l, (∀ l', g ⟨i, l'⟩ ≠ l) → n i y l = zero5 l i) :
    e.Loc (fn170 c) := by
  refine Loc.loc13 n hT hw (J := (Σ i, (c i).L) ⊕ e.L) (Sum.elim (fun q => e.d (g q)) e.d)
    (Sum.elim (fun q x x' => ∀ v, x' (some q) = some v → x (g q) = r q v)
      fun l x x' => (∀ q, g q = l → x' (some q) = none) → x l = zero5 l (x' none)) ?_
    fun i y x => ⟨fun h => funext fun l => ?_, ?_⟩
  · rintro (q | l) x₁ x₂ x₁' x₂' h h'
    · exact congrArg₂ (fun (a : e.X (g q)) (o : Option _) => ∀ v, o = some v → a = r q v) (h (g q) rfl)
        (h' (some q) (hd q).symm)
    · refine congrArg₂ (· → ·) (forall_congr fun q => propext (imp_congr_right fun hq => ?_))
        (congrArg₂ (· = ·) (h l rfl) ?_)
      · rw [h' (some q) ((hd q).symm.trans (congrArg e.d hq))]
      · exact (hbl l).elim (fun h0 => congrArg (zero5 l) (h' none h0.symm)) fun hb => hb _ _
  · by_cases hl : ∃ l', g ⟨i, l'⟩ = l
    · obtain ⟨l', rfl⟩ := hl
      exact (h (.inl ⟨i, l'⟩) _ (eqEq_some_eq_some y l')).trans (hr i y l').symm
    · refine (h (.inr l) fun ⟨j, l'⟩ hq => eqEq_some_eq_none y ?_ l').trans (hn i y l (not_exists.1 hl)).symm
      rintro rfl
      exact hl ⟨l', hq⟩
  · rintro rfl (⟨j, l⟩ | l)
    · intro v fn94
      by_cases hj : j = i
      · subst hj
        obtain rfl : y l = v := Option.some.inj ((eqEq_some_eq_some y l).symm.trans fn94)
        exact hr j y l
      · cases (eqEq_some_eq_none y hj l).symm.trans fn94
    · intro h
      exact hn i y l fun l' hl => by cases (eqEq_some_eq_some y l').symm.trans (h ⟨i, l'⟩ hl)

theorem loc10 (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, fn126 (x = n ω.1 y) * (c ω.1).T ω.2 y) (hw : ∀ i y, (c i).fn149 y ≤ e.fn149 (n i y))
    (φ : (∀ l, e.X l) → ∀ o, (fn170 c).X o)
    (hφ : ∀ o x x', (∀ l, e.d l = (fn170 c).d o → x l = x' l) → φ x o = φ x' o)
    (hn : ∀ i y, φ (n i y) = eqEq c i y) : (fn170 c).Loc e := by
  refine Loc.loc5 (fun ω => n ω.1) (fun ω => (c ω.1).T ω.2) hT
    (eq_gt_mem_closureAbs4 (fn170 c).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_) fun _ _ => funext_iff)
    (fun ω x => by simp only [hn, eq_sum_eq_eqEq_one_mul_one]) fun ω x y _ h => ?_
  · simp only [hφ o x x' h', h o rfl]
  · obtain rfl := (ne_zero_iff2.1 h).trans (hn _ _)
    exact (eqEq_eq2 y).trans_le (hw _ y)

theorem loc14 (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, fn126 (x = n ω.1 y) * (c ω.1).T ω.2 y) (hw : ∀ i y, (c i).fn149 y ≤ e.fn149 (n i y))
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2) (ρ : ∀ q, e.X (g q) → Option ((c q.1).X q.2))
    (hρ : ∀ i y l, ρ ⟨i, l⟩ (n i y (g ⟨i, l⟩)) = some (y l)) {l₀ : e.L} (h₀ : e.d l₀ = 0) :
    (fn170 c).Loc (e.fn225 id Prod.fst e.d) := by
  classical
  refine loc10 (e := e.fn225 id Prod.fst e.d) (fun i y => Sum.rec (n i y) fun _ => i) (fun ω x => ?_)
    (fun i y => (hw i y).trans (eq_gt_inl e id Prod.fst e.d (Sum.rec (n i y) fun _ => i)).ge)
    (fun x => Option.rec (x (.inr l₀)) fun q => if x (.inr (g q)) = q.1 then ρ q (x (.inl (g q))) else none)
    ?_ fun i y => (eq_eqEq_iff_none _).2 ⟨rfl, fun j l hj => ite_eq_right hj.symm,
      fun l => (ite_eq_left rfl).trans (hρ i y l)⟩
  · refine (congrArg _ (hT ..)).trans ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((and_eq_mul _ _).symm.trans (congrArg fn126 (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · rintro (_ | q) x x' h
    · exact h (.inr l₀) h₀
    · exact congrArg₂ (fun (i : ι) (v : e.X (g q)) => if i = q.1 then ρ q v else none) (h (.inr (g q)) (hd q))
        (h (.inl (g q)) (hd q))

theorem unit_eq_gt_zero (idx : (∀ l, e.X l) → ι) (hi : ∀ x x', (∀ l, e.d l = 0 → x l = x' l) → idx x = idx x')
    (h : ∀ ω x, e.T ω x ≠ 0 → idx x = ω.1) : (e.fn225 id Prod.fst fun _ : Unit => 0).Loc e := by
  refine Loc.loc9 (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => fn126 (x (.inr ()) = idx fun l => x (.inl l)))
    (EqImpEqImpEq.mem61 (z := 0) fun _ _ _ _ h _ => by rw [h (.inr ()) rfl, hi _ _ fun l hl => h (.inl l) hl])
    (fun ω x => ?_) fun _ x _ => (eq_gt_inl e id Prod.fst (fun _ : Unit => 0) x).le
  by_cases h0 : e.T ω (fun l => x (.inl l)) = 0
  · exact (mul_eq_zero_of_right _ h0).trans (mul_eq_zero_of_right _ h0).symm
  · rw [h _ _ h0]
    exact congrArg (fn126 · * _) (propext Unique.forall_iff)

section mul
variable {ι' : Type} [Fintype ι'] (a : ι → LabelledNetwork A) (a' : ι' → LabelledNetwork B)

def mulPullbackEq : LabelledNetwork ((ι × ι') × A × B) :=
  ((fn170 a).mul (fn170 a')).pullback fun ω => ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2))

private def recOne (p : ι × ι') (y : ∀ l, ((a p.1).mul (a' p.2)).X l) : ∀ l, (mulPullbackEq a a').X l :=
  Sum.rec (eqEq a p.1 fun l => y (.inl l)) (eqEq a' p.2 fun l => y (.inr l))

private def absInlEqGtInl : (Σ p : ι × ι', ((a p.1).mul (a' p.2)).L) → (mulPullbackEq a a').L
  | ⟨p, .inl l⟩ => .inl (some ⟨p.1, l⟩)
  | ⟨p, .inr l⟩ => .inr (some ⟨p.2, l⟩)

private theorem mulPullback_eq_sum_eq (ω x) : (mulPullbackEq a a').T ω x =
    ∑ y, fn126 (x = recOne a a' ω.1 y) * ((a ω.1.1).mul (a' ω.1.2)).T ω.2 y := by
  refine (congrArg₂ (· * ·) (eq_sum_eq_eqEq_one_mul_one ..) (eq_sum_eq_eqEq_one_mul_one ..)).trans
    ((sum_eq_eq (X := ((a ω.1.1).mul (a' ω.1.2)).X) _ _).symm.trans (sum_congr rfl fun y _ => ?_))
  refine (mul_mul_mul_comm ..).trans (congrArg (· * _) ((and_eq_mul ..).symm.trans (congrArg fn126 (propext ?_))))
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro (l | l)
    exacts [congrFun h.1 l, congrFun h.2 l]
  · rintro rfl
    exact ⟨rfl, rfl⟩

private theorem mulPullback_recOne_eq_one (p y) : (mulPullbackEq a a').fn149 (recOne a a' p y) = ((a p.1).mul (a' p.2)).fn149 y :=
  (mul_eq_gt_inl_add_eq_gt (fn170 a) (fn170 a') _).trans ((congrArg₂ (· + ·) (eqEq_eq2 _) (eqEq_eq2 _)).trans (mul_eq_gt_inl_add_eq_gt ..).symm)

private theorem mulPullback_absInl_eq_one (q) : (mulPullbackEq a a').d (absInlEqGtInl a a' q) = ((a q.1.1).mul (a' q.1.2)).d q.2 := by
  rcases q with ⟨p, l | l⟩ <;> rfl

theorem mulPullback_loc_eq_gt : (mulPullbackEq a a').Loc (fn170 fun p : ι × ι' => (a p.1).mul (a' p.2)) := by
  refine loc8 (recOne a a') (mulPullback_eq_sum_eq a a') (fun p y => (mulPullback_recOne_eq_one a a' p y).le) (absInlEqGtInl a a')
    (mulPullback_absInl_eq_one a a') (fun | ⟨_, .inl _⟩ => some | ⟨_, .inr _⟩ => some) ?_
    (fun | .inl none => Prod.fst | .inr none => Prod.snd | .inl (some _) => fun _ => none
         | .inr (some _) => fun _ => none) ?_ ?_
  · rintro p y (l | l)
    exacts [eqEq_some_eq_some _ l, eqEq_some_eq_some _ l]
  · rintro ((_ | q) | (_ | q))
    exacts [Or.inl rfl, Or.inr fun _ _ => rfl, Or.inl rfl, Or.inr fun _ _ => rfl]
  · rintro ⟨i, i'⟩ y ((_ | ⟨j, l⟩) | (_ | ⟨j, l⟩)) h
    · rfl
    · exact eqEq_some_eq_none _ (by rintro rfl; exact h (.inl l) rfl) l
    · rfl
    · exact eqEq_some_eq_none _ (by rintro rfl; exact h (.inr l) rfl) l

theorem eq_gt_one_mul : (fn170 fun p : ι × ι' => (a p.1).mul (a' p.2)).Loc
    ((mulPullbackEq a a').fn225 id Prod.fst (mulPullbackEq a a').d) := by
  refine loc14 (recOne a a') (mulPullback_eq_sum_eq a a') (fun p y => (mulPullback_recOne_eq_one a a' p y).ge) (absInlEqGtInl a a')
    (mulPullback_absInl_eq_one a a') (fun | ⟨_, .inl _⟩ => id | ⟨_, .inr _⟩ => id) ?_ (l₀ := .inl none) rfl
  rintro p y (l | l)
  exacts [eqEq_some_eq_some _ l, eqEq_some_eq_some _ l]

theorem mulPullback_unit_eq_gt : ((mulPullbackEq a a').fn225 id Prod.fst fun _ : Unit => 0).Loc (mulPullbackEq a a') :=
  unit_eq_gt_zero (fun x => (x (.inl none), x (.inr none)))
    (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) fun _ _ h => Prod.ext
      (not_not.1 fun hx => left_ne_zero_of_mul h (eq_zero80 hx))
      (not_not.1 fun hx => right_ne_zero_of_mul h (eq_zero80 hx))
end mul

section pi
variable {P : Type} [Fintype P] [DecidableEq P] (a : ι → LabelledNetwork A)

def piProdEqGt (P : Type) [Fintype P] : LabelledNetwork ((P → ι) × (P → A)) :=
  (LabelledNetwork.piProd fun _ : P => fn170 a).pullback fun ω p => (ω.1 p, ω.2 p)

omit [DecidableEq P] in
private def eqEqOneEq (f : P → ι) (y : ∀ l, (LabelledNetwork.piProd fun p => a (f p)).X l) : ∀ l, (piProdEqGt a P).X l :=
  fun l => eqEq a (f l.1) (fun l' => y ⟨l.1, l'⟩) l.2

omit [DecidableEq P] in
private theorem piProd_eq_sum_eq (ω : (P → ι) × (P → A)) (x) : (piProdEqGt a P).T ω x =
    ∑ y, fn126 (x = eqEqOneEq a ω.1 y) * (LabelledNetwork.piProd fun p => a (ω.1 p)).T ω.2 y := by
  classical
  refine (prod_congr rfl fun p _ => eq_sum_eq_eqEq_one_mul_one a (ω.1 p, ω.2 p) fun l => x ⟨p, l⟩).trans ((Fintype.prod_sum _).trans ?_)
  refine Eq.symm (Fintype.sum_equiv (M := ℚ) (Equiv.piCurry fun p => (a (ω.1 p)).X) _ _ fun y => ?_)
  refine Eq.symm (prod_mul_distrib.trans (congrArg (· * _) ((eq_prod _).symm.trans (congrArg fn126 ?_))))
  exact propext ⟨fun h => funext fun l => congrFun (h l.1) l.2, fun h p => h ▸ rfl⟩

omit [DecidableEq P] in
private theorem piProd_eqEq_eq_piProd (f : P → ι) (y) : (piProdEqGt a P).fn149 (eqEqOneEq a f y) = (LabelledNetwork.piProd fun p => a (f p)).fn149 y :=
  (piProd_eq_sum_eq_gt (fun _ : P => fn170 a) (eqEqOneEq a f y)).trans
    ((sum_congr rfl fun p _ => eqEq_eq2 fun l' => y ⟨p, l'⟩).trans (piProd_eq_sum_eq_gt (fun p => a (f p)) y).symm)

theorem piProd_loc_imp_eq : (piProdEqGt a P).Loc (fn170 fun f : P → ι => LabelledNetwork.piProd fun p => a (f p)) := by
  refine loc8 (eqEqOneEq a) (piProd_eq_sum_eq a) (fun f y => (piProd_eqEq_eq_piProd a f y).le)
    (fun q => ⟨q.2.1, some ⟨q.1 q.2.1, q.2.2⟩⟩) (fun _ => rfl) (fun _ => some) (fun f y l => eqEq_some_eq_some _ l.2)
    (fun | ⟨p, none⟩ => fun f => f p | ⟨_, some _⟩ => fun _ => none) ?_ ?_
  · rintro ⟨p, _ | q⟩
    exacts [Or.inl rfl, Or.inr fun _ _ => rfl]
  · rintro f y ⟨p, _ | ⟨j, l⟩⟩ h
    · rfl
    · exact eqEq_some_eq_none _ (fun hj => by obtain rfl : j = f p := hj; exact h ⟨p, l⟩ rfl) l
end pi

end CoreLib.Networks.NSAbsInlEq
