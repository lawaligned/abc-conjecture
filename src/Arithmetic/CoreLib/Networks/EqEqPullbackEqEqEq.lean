module

public import Arithmetic.CoreLib.Networks.EqEqSomeEqSome

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks
variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] (F : Flat)

theorem Network.eq_add4 (a : Network) (c : ℝ) (x) : (a.up c).fn149 x = a.fn149 x + c := (add_assoc _ _ _).symm

theorem Network.Eq16.up {a b : Network} (h : a.Eq16 b) (c : ℝ) : (a.up c).Eq16 (b.up c) :=
  Relation.ReflTransGen.lift (Network.up · c) (fun a b ⟨S, hT, hw⟩ => ⟨S, hT, fun x x' h h' =>
    (a.eq_add4 c x).trans_le ((add_le_add_left (hw x x' h h') c).trans_eq (b.eq_add4 c x').symm)⟩) _ _ h

theorem Network.eqField_field_eq (G : ℝ) (a : Network) (wt : ∀ v, a.X v → ℝ) (field7 : ℝ) (h : ∀ x, (a.eqFieldEq a.y wt field7).fn149 x = a.fn149 x) :
    (a.eqFieldEq a.y wt field7).ex F G = a.ex F G :=
  Network.eq236 F G
    (Network.Eq16.aux299 id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun _ => by simp; rfl) fun z _ => (h z).le)
    (Network.Eq16.aux299 id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun _ => by simp; rfl) fun z _ => (h z).ge)

theorem Network.shift_eq (G : ℝ) (a : Network) (c : Plane) : (a.shift c).ex F G = a.ex F G := by
  by_cases h : a.T = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact (ite_eq_right h).trans ((congrArg (fun r => Real.exp (r / G)) (a.shift_eq3 F h c)).trans
      (ite_eq_right h).symm)

theorem Network.eq486 {F F' : Flat} (h : StructPlaneEq F F') (G : ℝ) (a : Network) : a.ex F' G = a.aux27.ex F G := by
  rw [Network.ex, Network.eq466 h]
  rfl

theorem Network.eq_zero77 (G : ℝ) {a : Network} (h : a.T = 0) : a.ex F G = 0 := ite_eq_left h

def LabelledNetwork.shift (e : LabelledNetwork A) (p : Plane) : LabelledNetwork A := { e with d := fun l => e.d l + p }

omit [Fintype A] in
theorem LabelledNetwork.Loc.shift {e e' : LabelledNetwork A} (h : e.Loc e') (p : Plane) : (e.shift p).Loc (e'.shift p) :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, eq_gt_mem_closureAbs2 hK (· + p) id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, hw⟩

theorem eqEq_eq_add_eq (s : ℝ) (t : LabelledNetwork B) (u : LabelledNetwork A) (k : B → A → ℚ) (z) :
    (eqEqEq s t u k).fn149 z = t.fn149 (fun l => z (.inl l)) + u.fn149 fun l => z (.inr l) := LabelledNetwork.mul_eq_gt_inl_add_eq_gt t u z

private theorem eqEq_eq_shift_zero (s : ℝ) (t : LabelledNetwork B) (u : LabelledNetwork A) (k : B → A → ℚ) (z) :
    (eqEqEq s t u k).T z = (((t.shift !₂[0, s]).mul u).mulSum fun _ : Unit => Function.uncurry k).T () z :=
  (Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun _ _ => mul_assoc ..)

theorem eqEq_pred_eqEq {s : ℝ} {t t' : LabelledNetwork B} {u u' : LabelledNetwork A} (h : t.Loc t') (h' : u.Loc u') (k : B → A → ℚ) :
    (eqEqEq s t u k).Pred28 (eqEqEq s t' u' k) := by
  obtain ⟨K, hK, hT, hw⟩ := ((h.shift !₂[0, s]).mul h').mulSum fun _ : Unit => Function.uncurry k
  exact Network.pred23 hK (fun x => (eqEq_eq_shift_zero s t u k x).trans ((hT () x).trans
    (sum_congr rfl fun x' _ => congrArg _ (eqEq_eq_shift_zero s t' u' k x').symm)))
    fun x x' h₀ => hw () x x' ((eqEq_eq_shift_zero s t' u' k x').symm.trans_ne h₀)

theorem eqEq25 {s : ℝ} {t t' : LabelledNetwork B} {u u' : LabelledNetwork A} (h : t.Eq16 t') (h' : u.Eq16 u') (k : B → A → ℚ) :
    (eqEqEq s t u k).Eq16 (eqEqEq s t' u' k) :=
  Network.Eq16.trans (Relation.ReflTransGen.lift (eqEqEq s · u k)
      (fun _ _ h => eqEq_pred_eqEq (LabelledNetwork.pred_iff.1 h).2 (LabelledNetwork.Loc.aux37 u) k) _ _ h)
    (Relation.ReflTransGen.lift (eqEqEq s t' · k)
      (fun _ _ h => eqEq_pred_eqEq (LabelledNetwork.Loc.aux37 t') (LabelledNetwork.pred_iff.1 h).2 k) _ _ h')

theorem eqEq_pullback_eq_eqEq (s : ℝ) (t : LabelledNetwork B) (u : LabelledNetwork A) (φ : B' → B) (ψ : A' → A) {k' : B' → A' → ℚ} {k : B → A → ℚ}
    (h : ∀ f : B → A → ℚ, ∑ β, ∑ α, k' β α * f (φ β) (ψ α) = ∑ β, ∑ α, k β α * f β α) :
    eqEqEq s (t.pullback φ) (u.pullback ψ) k' = eqEqEq s t u k := by
  refine congrArg (eqEqEq s t u k).eqDefEqField (funext fun z => ?_)
  simp only [mul_assoc]
  exact h fun β α => t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)

theorem eqEq_eq_eqEq_mulSum (s : ℝ) (t : LabelledNetwork B) (u : LabelledNetwork A) (k : B → A → ℚ) :
    eqEqEq s t u k = eqEqEq s t (u.mulSum k) fun β β' => fn126 (β = β') := by
  refine congrArg (eqEqEq s t u k).eqDefEqField (funext fun z => sum_congr rfl fun β _ => ?_)
  refine Eq.trans ?_ ((sum_congr rfl fun _ _ => mul_assoc ..).trans (sum_eq_mul_eq2 β _)).symm
  exact ((mul_sum ..).trans (sum_congr rfl fun _ _ => (mul_left_comm ..).trans (mul_assoc ..).symm)).symm

theorem eqEq_pred_eqEq2 {s : ℝ} (t : LabelledNetwork B) {u : LabelledNetwork A} {u' : LabelledNetwork A'} {k : B → A → ℚ} {k' : B → A' → ℚ}
    (h : (u.mulSum k).Loc (u'.mulSum k')) : (eqEqEq s t u k).Pred28 (eqEqEq s t u' k') := by
  rw [eqEq_eq_eqEq_mulSum s t u, eqEq_eq_eqEq_mulSum s t u']
  exact eqEq_pred_eqEq (LabelledNetwork.Loc.aux37 t) h _

theorem eqEq_eq_eqEq_add2 (s : ℝ) (t : LabelledNetwork B) (u : LabelledNetwork A) (k : B → A → ℚ) (c c' : ℝ) :
    eqEqEq s (t.up c) (u.up c') k = (eqEqEq s t u k).up (c + c') :=
  congrArg ((eqEqEq s t u k).eqFieldEq (eqEqEq s t u k).y (eqEqEq s t u k).wt) (add_add_add_comm ..)

theorem eqEq_eq_gt_mul (s : ℝ) (t : LabelledNetwork B) (u : LabelledNetwork A) (c : ℚ) (k : B → A → ℚ) :
    (eqEqEq s t u fun β α => c * k β α).Eq16 (eqEqEq s t u k) := by
  refine (eqEq_pred_eqEq2 t (LabelledNetwork.Loc.loc9 (e := u.mulSum fun β α => c * k β α) (e' := u.mulSum k) id
    (fun l _ _ h => h l rfl) (fun _ => c) (eq_gt_mem_closureAbs3 c) (fun β x => ?_) fun _ _ _ => le_rfl)).aux23
  exact (sum_congr rfl fun _ _ => mul_assoc ..).trans (mul_sum univ (fun α => k β α * u.T α x) c).symm

private theorem eqEq_shift_eqEq_sub (s : ℝ) (t : LabelledNetwork B) (u : LabelledNetwork A) (k : B → A → ℚ) (p q : Plane)
    (h : !₂[0, s] + p = q) (h' : p = !₂[0, -s] + q) :
    ((eqEqEq s t u k).shift p).Eq16 ((eqEqEq (-s) u t fun α β => k β α).shift q) := by
  refine Network.Eq16.aux299 Sum.swap ?_ (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_) fun z _ => ?_
  · rintro (l | l)
    · exact (add_assoc ..).trans (congrArg _ h'.symm)
    · exact ((add_assoc ..).trans (congrArg _ h)).symm
  · rw [prod_const_one, one_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm ..)
  · refine ((eqEq_eq_add_eq s t u k z).trans (Eq.symm ((eqEq_eq_add_eq (-s) u t (fun α β => k β α) _).trans ?_))).le
    exact add_comm _ _

theorem eqEq_eq_eqEq_sub (G s : ℝ) (t : LabelledNetwork B) (u : LabelledNetwork A) (k : B → A → ℚ) :
    (eqEqEq s t u k).ex F G = (eqEqEq (-s) u t fun α β => k β α).ex F G := by
  have h : (!₂[0, s] : Plane) + 0 = !₂[0, s] := add_zero _
  have h' : (0 : Plane) = !₂[0, -s] + !₂[0, s] := by
    ext i
    fin_cases i <;> simp
  have h₂ := eqEq_shift_eqEq_sub (-s) u t (fun α β => k β α) _ _ h'.symm (by rw [neg_neg, h])
  rw [neg_neg] at h₂
  rw [← Network.shift_eq F G _ 0, Network.eq236 F G (eqEq_shift_eqEq_sub s t u k _ _ h h') h₂, Network.shift_eq]

theorem eqEq_aux_eq_eqEq_sub_aux (s : ℝ) (t : LabelledNetwork B) (u : LabelledNetwork A) (k : B → A → ℚ) :
    (eqEqEq s t u k).aux27 = eqEqEq (-s) t.aux27 u.aux27 k := by
  refine congrArg (fun y => (eqEqEq s t u k).eqFieldEq y (eqEqEq s t u k).wt (eqEqEq s t u k).field7) (funext ?_)
  rintro (l | l)
  · change zeroSubOne (t.d l + !₂[0, s]) = zeroSubOne (t.d l) + !₂[0, -s]
    ext i
    fin_cases i <;> simp [zeroSubOne, add_comm]
  · rfl

end CoreLib.Networks
