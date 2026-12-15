module

public import Arithmetic.CoreLib.Networks.EqEqPullbackEqEqEq

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks
open Flat (halfPerimeter)
variable {A B C M Q ι ι' P : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype M] [Fintype Q] [DecidableEq Q]
  [Fintype ι] [Fintype ι'] [Fintype P] (F : Flat) {G R : ℝ}

theorem Network.le_mul_exp_mul (a : Network) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → Plane) (hR : 0 ≤ R)
    (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) (hG : 0 < G) :
    (a.eq60 v₀ c q).ex F G ≤ a.ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩
  · rw [Network.eq_zero77 F G (funext fun z => hM.elim (c (z (Sum.inl v₀))))]
    exact mul_nonneg (Network.zero_le14 F G a) (Real.exp_pos _).le
  have h := Network.le_mul_exp_halfPerimeter F a {v₀} (Function.update (β := fun v => a.X v → M) (fun _ _ => m₀) v₀ c)
    (fun x _ u hu v fn94 => by rw [mem_singleton.1 hu, mem_singleton.1 fn94]) (mem_singleton_self v₀) q hG
  rw [Function.update_self] at h
  have h₁ : halfPerimeter (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) q) ≤ Real.pi * R := by
    refine (halfPerimeter_le_halfPerimeter_add _ (fun _ => a.y v₀) hR ?_).trans_eq (by rw [halfPerimeter_eq_gt_eq_zero, zero_add])
    rintro (⟨v, fn94⟩ | p)
    · simpa [mem_singleton.1 fn94] using hR
    · exact hq p
  have h₂ := zero_le_halfPerimeter fun v : ({v₀} : Finset a.V) => a.y v
  have h₃ := Network.zero_le14 F G a
  have h₄ := Real.log_natCast_nonneg (Fintype.card M)
  refine h.trans ?_
  gcongr
  linarith

def LabelledNetwork.fn225 (e : LabelledNetwork A) (π : C → A) (c : C → M) (q : Q → Plane) : LabelledNetwork C where
  L := e.L ⊕ Q
  X := Sum.rec e.X fun _ => M
  arg35 := Sum.rec e.arg35 fun _ => inferInstance
  T γ z := fn126 (∀ p, z (.inr p) = c γ) * e.T (π γ) fun l => z (.inl l)
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  field7 := e.field7

omit [Fintype A] [Fintype C] in
theorem LabelledNetwork.eq_gt_inl (e : LabelledNetwork A) (π : C → A) (c : C → M) (q : Q → Plane) (z) :
    (e.fn225 π c q).fn149 z = e.fn149 fun l => z (.inl l) := by
  refine congrArg (· + e.field7) ((Fintype.sum_sum_type fun l => (e.fn225 π c q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

theorem Network.eq395 (a : Network) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → Plane) (z) :
    (a.eq60 v₀ c q).fn149 z = a.fn149 fun v => z (.inl v) := by
  refine congrArg (· + a.field7) ((Fintype.sum_sum_type fun l => (a.eq60 v₀ c q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

omit [Fintype A] in
private theorem eqEq_unit_eq_gt (s : ℝ) (t : LabelledNetwork B) (e : LabelledNetwork A) (π : C → A) (c : C → M) (q : Q → Plane) {q₀ : Q}
    (h₀ : q q₀ = 0) (k : B → C → ℚ) : (eqEqEq s t (e.fn225 π c q) k).Eq16
      ((eqEqEq s t (e.fn225 π c fun _ : Unit => 0) k).eq60 (M := M) (.inr (.inr ())) (fun x => x) q) := by
  refine Network.Eq16.aux299 (Sum.elim (Sum.map id (Sum.map id fun _ => q₀)) fun p => .inr (.inr p)) ?_ (fun _ _ => 1)
    (fun | .inl (.inl _) => id | .inl (.inr (.inl _)) => id | .inl (.inr (.inr _)) => id | .inr _ => id)
    (fun z => ?_) fun z _ => ?_
  · rintro ((l | l | l) | p)
    exacts [rfl, rfl, h₀.symm, rfl]
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((zero_eq_mul3 _).trans ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans
      (sum_congr rfl fun γ _ => (mul_left_comm ..).trans (congrArg _ ((mul_assoc ..).symm.trans ?_))))))
    refine congrArg (· * _) ((and_eq_mul _ _).symm.trans (congrArg fn126 (propext ?_)))
    exact ⟨fun h p => (h.1 p).trans (h.2 ()), fun h => ⟨fun p => (h p).trans (h q₀).symm, fun _ => h q₀⟩⟩
  · refine ((eqEq_eq_add_eq ..).trans (Eq.symm ((Network.eq395 ..).trans ((eqEq_eq_add_eq ..).trans ?_)))).le
    exact congrArg₂ (· + ·) rfl ((LabelledNetwork.eq_gt_inl ..).trans (LabelledNetwork.eq_gt_inl e π c q fun l => z (.inr l)).symm)

omit [Fintype A] in
theorem eqEq_le_eqEq_unit (s : ℝ) (t : LabelledNetwork B) (e : LabelledNetwork A) (π : C → A) (c : C → M) (q : Q → Plane) {q₀ : Q} (h₀ : q q₀ = 0)
    (k : B → C → ℚ) (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (hG : 0 < G) : (eqEqEq s t (e.fn225 π c q) k).ex F G ≤
      (eqEqEq s t (e.fn225 π c fun _ : Unit => 0) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) :=
  ((eqEq_unit_eq_gt s t e π c q h₀ k).le257 F hG).trans
    (Network.le_mul_exp_mul F (M := M) (eqEqEq s t (e.fn225 π c fun _ : Unit => 0) k) (.inr (.inr ())) (fun x => x) q hR
      (fun p => (dist_zero_right _).trans_le (hq p)) hG)

omit [Fintype A] in
open Classical in
theorem LabelledNetwork.eq_gt_loc_map (a : ι → LabelledNetwork A) (f : P → ι) :
    (fn170 fun p => a (f p)).Loc ((fn170 a).fn225 (Prod.map f id) Prod.fst (fn170 a).d) := by
  let n (p : P) (y : ∀ l, (a (f p)).X l) : ∀ l, ((fn170 a).fn225 (Prod.map f id) Prod.fst (fn170 a).d).X l :=
    Sum.rec (eqEq a (f p) y) fun _ => p
  let φ (x : ∀ l, ((fn170 a).fn225 (Prod.map f id) Prod.fst (fn170 a).d).X l) : ∀ o, (fn170 fun p => a (f p)).X o :=
    Option.rec (x (.inr none)) fun q =>
      if x (.inr (some ⟨f q.1, q.2⟩)) = q.1 then x (.inl (some ⟨f q.1, q.2⟩)) else none
  have hφ (p y) : φ (n p y) = eqEq (fun p => a (f p)) p y := (eq_eqEq_iff_none _).2
    ⟨rfl, fun j l hj => ite_eq_right hj.symm, fun l => (ite_eq_left rfl).trans (eqEq_some_eq_some y l)⟩
  refine Loc.loc5 (fun ω => n ω.1) (fun ω => (a (f ω.1)).T ω.2) (fun ω x => ?_)
    (eq_gt_mem_closureAbs4 (fn170 fun p => a (f p)).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hφ, eq_sum_eq_eqEq_one_mul_one]) fun ω x y _ h => ?_
  · refine (congrArg _ (eq_sum_eq_eqEq_one_mul_one ..)).trans ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((and_eq_mul _ _).symm.trans (congrArg fn126 (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · have e : φ x o = φ x' o := by
      rcases o with _ | q
      · exact h' (.inr none) rfl
      · exact congrArg₂ (fun (p : P) (c : Option _) => if p = q.1 then c else none)
          (h' (.inr (some ⟨f q.1, q.2⟩)) rfl) (h' (.inl (some ⟨f q.1, q.2⟩)) rfl)
    simp only [e, h o rfl]
  · obtain rfl := (ne_zero_iff2.1 h).trans (hφ _ _)
    exact ((eqEq_eq2 (a := fun p => a (f p)) y).trans ((eq_gt_inl ..).trans (eqEq_eq2 y)).symm).le

omit [Fintype B] in
theorem LabelledNetwork.map_unit_eq_gt_zero_mulSum_eq (a : ι → LabelledNetwork A) (f : P → ι) (c : P → ℚ) (k : B → ι × A → ℚ) :
    (((fn170 a).fn225 (Prod.map f id) Prod.fst fun _ : Unit => 0).mulSum fun β α => c α.1 * k β (Prod.map f id α)).Loc
      ((fn170 a).mulSum k) := by
  refine Loc.loc9 (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => c (x (.inr ())) * fn126 (x (.inl none) = f (x (.inr ()))))
    (EqImpEqImpEq.mem61 (z := 0) fun _ _ _ _ h _ => by rw [h (.inr ()) rfl, h (.inl none) rfl]) (fun β x => ?_)
    fun _ x _ => (eq_gt_inl (fn170 a) (Prod.map f id) Prod.fst (fun _ : Unit => 0) x).le
  refine Eq.trans ?_ (congrArg _ (sum_mul_eq_sum a (k β) _).symm)
  refine (Fintype.sum_prod_type _).trans ((Fintype.sum_eq_single (α := P) (x (.inr ())) fun p hp => ?_).trans ?_)
  · exact sum_eq_zero fun ω _ => mul_eq_zero_of_right _ (mul_eq_zero_of_left (eq_zero85 fun h => hp (h ()).symm) _)
  refine (sum_congr rfl fun ω _ => ?_).trans (mul_sum ..).symm
  refine (congrArg _ ((congrArg (· * _) (eq_one11 fun _ => rfl)).trans (one_mul _))).trans ?_
  by_cases h : x (.inl none) = f (x (.inr ()))
  · rw [eq_one11 h, mul_one, mul_assoc, h]
    rfl
  · rw [eq_zero85 h, mul_zero, zero_mul]
    exact mul_eq_zero_of_right _ (eq_zero80 h)

theorem eqEq_eq_gt_eq_gt_one_mul (s : ℝ) (t : LabelledNetwork B) (a : ι → LabelledNetwork A) (f : P → ι) (c : P → ℚ) (k : B → ι × A → ℚ) (hR : 0 ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (eqEqEq s t (LabelledNetwork.fn170 fun p => a (f p)) fun β α => c α.1 * k β (Prod.map f id α)).ex F G ≤
      (eqEqEq s t (LabelledNetwork.fn170 a) k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card P) / G) := by
  refine ((eqEq_pred_eqEq (LabelledNetwork.Loc.aux37 t) (LabelledNetwork.eq_gt_loc_map a f) _).aux23.le257 F hG).trans
    ((eqEq_le_eqEq_unit F s t _ _ _ (LabelledNetwork.fn170 a).d (q₀ := none) rfl _ hR ?_ hG).trans (mul_le_mul_of_nonneg_right
      ((eqEq_pred_eqEq2 t (LabelledNetwork.map_unit_eq_gt_zero_mulSum_eq a f c k)).aux23.le257 F hG) (Real.exp_pos _).le))
  rintro (_ | ⟨i, l⟩)
  · exact norm_zero.trans_le hR
  · exact ha i l

theorem eqEq_eq_gt_sum_mul_one_le (s : ℝ) (t : LabelledNetwork B) (a : ι → LabelledNetwork A) (a' : ι' → LabelledNetwork A) (q : ι → ι' → ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').Eq16 (a i)) (k : B → ι × A → ℚ) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R)
    (hG : 0 < G) : (eqEqEq s t (LabelledNetwork.fn170 a') fun β α => ∑ i, k β (i, α.2) * q i α.1).ex F G ≤
      (eqEqEq s t (LabelledNetwork.fn170 a) k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  let P := {p : ι × ι' // q p.1 p.2 ≠ 0}
  let k' : B → P × A → ℚ := fun β α => q α.1.1.1 α.1.1.2 * k β (α.1.1.1, α.2)
  have e : (eqEqEq s t (LabelledNetwork.fn170 a') fun β α => ∑ i, k β (i, α.2) * q i α.1) =
      eqEqEq s t ((LabelledNetwork.fn170 a').pullback (Prod.map (fun p : P => p.1.2) id)) k' := by
    refine (eqEq_pullback_eq_eqEq s t (LabelledNetwork.fn170 a') id _ fun f => sum_congr rfl fun β _ => ?_).symm
    have hP (g : ι × ι' → ℚ) : ∑ p : P, q p.1.1 p.1.2 * g p.1 = ∑ p : ι × ι', q p.1 p.2 * g p := by
      rw [← sum_subtype (univ.filter fun p : ι × ι' => q p.1 p.2 ≠ 0) (by simp) fun p => q p.1 p.2 * g p]
      exact sum_filter_of_ne fun _ _ => left_ne_zero_of_mul
    calc _ = ∑ p : P, q p.1.1 p.1.2 * ∑ ω, k β (p.1.1, ω) * f β (p.1.2, ω) := by
          simp only [Fintype.sum_prod_type, mul_sum, k', mul_assoc, Prod.map, id]
      _ = _ := by
          rw [hP fun p => ∑ ω, k β (p.1, ω) * f β (p.2, ω), Fintype.sum_prod_type_right, Fintype.sum_prod_type]
          refine sum_congr rfl fun i' _ => ?_
          simp only [mul_sum, sum_mul]
          exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  have h₁ := (eqEq_pred_eqEq (s := s) (LabelledNetwork.Loc.aux37 t) (LabelledNetwork.pullback_map_loc_eq a' fun p : P => p.1.2) k').aux23
  have h₂ := eqEq25 (s := s) (Relation.ReflTransGen.refl (a := t)) (LabelledNetwork.aux465 fun p : P => h _ _ p.2) k'
  have h₃ := eqEq_eq_gt_eq_gt_one_mul F s t a (fun p : P => p.1.1) (fun p => q p.1.1 p.1.2) k hR ha hG
  have h₄ : Real.log (Fintype.card P) ≤ Real.log (Fintype.card (ι × ι')) := by
    rcases (Fintype.card P).eq_zero_or_pos with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 (Fintype.card_subtype_le _))
  have h₅ := Network.zero_le14 F G (eqEqEq s t (LabelledNetwork.fn170 a) k)
  rw [e]
  refine ((h₁.trans h₂).le257 F hG).trans (h₃.trans ?_)
  gcongr

end CoreLib.Networks
