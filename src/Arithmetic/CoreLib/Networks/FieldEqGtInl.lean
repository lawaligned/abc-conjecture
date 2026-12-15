module

public import Arithmetic.CoreLib.Networks.ExpSubMulLogCardDivEq

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSAbsInlEq
open LabelledNetwork
variable {A B : Type} (F : Flat) {R : ℝ}

def eqGtEqFieldEq (Y : Network) : LabelledNetwork Unit := { L := Y.V, X := Y.X, T := fun _ => Y.T, d := Y.y, wt := Y.wt, field7 := Y.field7 }

def field38 (e : LabelledNetwork A) (Y : Network) : LabelledNetwork A := (e.mul (eqGtEqFieldEq Y)).pullback (·, ())

theorem field_eq_gt_inl (e : LabelledNetwork A) (Y : Network) (z) :
    (field38 e Y).fn149 z = e.fn149 (fun l => z (.inl l)) + Y.fn149 fun v => z (.inr v) := mul_eq_gt_inl_add_eq_gt e (eqGtEqFieldEq Y) z

theorem field_eq_field6 (e : LabelledNetwork A) (Y : Network) (c : ℝ) : (field38 e Y).up c = field38 (e.up c) Y :=
  congrArg (fun w => { field38 e Y with field7 := w }) (add_right_comm ..)

variable [Fintype A] [Fintype B]

theorem field_mul_field_mul (e : LabelledNetwork A) (Y : Network) (f : LabelledNetwork B) : ((field38 e Y).mul f).Eq16 (field38 (e.mul f) Y) := by
  refine Eq16.aux299 (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v)) ?_ ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun ω z => ?_) fun ω z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rintro ((l | l) | l)
    exacts [Or.inr ⟨.inl (.inl l), rfl⟩, Or.inr ⟨.inr l, rfl⟩, Or.inr ⟨.inl (.inr l), rfl⟩]
  · rw [prod_const_one, one_mul]
    exact mul_right_comm ..
  · refine ((mul_eq_gt_inl_add_eq_gt ..).trans ((congrArg (· + _) (field_eq_gt_inl ..)).trans ((add_right_comm ..).trans ?_))).le
    exact Eq.symm ((field_eq_gt_inl ..).trans (congrArg (· + _) (mul_eq_gt_inl_add_eq_gt ..)))

theorem mul_field_mul (f : LabelledNetwork B) (e : LabelledNetwork A) (Y : Network) : (f.mul (field38 e Y)).Eq16 (field38 (f.mul e) Y) := by
  refine Eq16.aux299 (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr v => .inr (.inr v)) ?_ ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun ω z => ?_) fun ω z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rintro (l | l | l)
    exacts [Or.inr ⟨.inl (.inl l), rfl⟩, Or.inr ⟨.inl (.inr l), rfl⟩, Or.inr ⟨.inr l, rfl⟩]
  · rw [prod_const_one, one_mul]
    exact (mul_assoc ..).symm
  · refine ((mul_eq_gt_inl_add_eq_gt ..).trans ((congrArg (_ + ·) (field_eq_gt_inl ..)).trans ((add_assoc ..).symm.trans ?_))).le
    exact Eq.symm ((field_eq_gt_inl ..).trans (congrArg (· + _) (mul_eq_gt_inl_add_eq_gt ..)))

theorem field181 {e e' : LabelledNetwork A} (h : e.Eq16 e') (Y : Network) : (field38 e Y).Eq16 (field38 e' Y) :=
  (h.mul (Eq16.aux37 _)).pullback _

theorem eqEq_field_eqEq_mul (s : ℝ) (t : LabelledNetwork B) (Y : Network) (u : LabelledNetwork A) (k : B → A → ℚ) :
    (eqEqEq s (field38 t Y) u k).Eq16 ((eqEqEq s t u k).mul (Y.shift !₂[0, s])) := by
  refine Network.Eq16.aux299 (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl fun α _ => ?_)))
    exact (mul_right_comm ..).trans (congrArg (· * _) (mul_assoc ..))
  · refine ((eqEq_eq_add_eq ..).trans ((congrArg (· + _) (field_eq_gt_inl ..)).trans ((add_right_comm ..).trans ?_))).le
    exact Eq.symm ((NS2.mul_eq_gt_inl_add_eq_gt ..).trans (congrArg (· + _) (eqEq_eq_add_eq ..)))

theorem eqEq_eq8 (ω : A) (z) : (eqEq8 A).T ω z = fn126 (z () = ω) := (zero_eq_mul3 1).trans (mul_one _)

theorem eqEq_eq_zero3 (z) : (eqEq8 A).fn149 z = 0 := (add_zero _).trans sum_const_zero

theorem eqEq_eq_gt_eq (s : ℝ) (τ : LabelledNetwork A) (z) : (eqEqEq s τ (eqEq8 A) fun β α => fn126 (β = α)).T z =
    τ.T (z (.inr ())) fun l => z (.inl l) := by
  refine (sum_congr rfl fun β _ => (sum_congr rfl fun α _ => mul_assoc ..).trans (sum_eq_mul_eq2 β _)).trans ?_
  exact (sum_congr rfl fun β _ => (congrArg _ (eqEq_eq8 ..)).trans (mul_comm ..)).trans (sum_eq_mul_eq2 ..)

theorem shift_zero_loc_field (s : ℝ) (τ : LabelledNetwork A) :
    (τ.shift !₂[0, s]).Loc (field38 (eqEq8 A) (eqEqEq s τ (eqEq8 A) fun β α => fn126 (β = α))) := by
  refine Loc.loc5 (P := fun _ => A × ∀ l, τ.X l)
    (fun ω p => Sum.rec (fun _ => ω) (Sum.rec p.2 fun _ => p.1)) (fun _ p => τ.T p.1 p.2) (fun ω x => ?_)
    (K := fun x x' => fn126 ((x' (.inr (.inr ())) : A) = x' (.inl ())) * fn126 ((fun l => x' (.inr (.inl l))) = x))
    (eq_gt_mul_mem (EqImpEqImpEq.mem61 (z := 0) fun _ _ _ _ _ h => by rw [h (.inr (.inr ())) rfl, h (.inl ()) rfl])
      (eq_gt_mem_closureAbs4 (τ.shift !₂[0, s]).d (fun l x x' => x' (.inr (.inl l)) = x l)
        (fun l _ _ _ _ h h' => by simp only [h l rfl, h' (.inr (.inl l)) rfl]) fun _ _ => funext_iff))
    (fun ω x => ?_) fun ω x p _ h => ?_
  · refine (congrArg₂ (· * ·) (eqEq_eq8 ω fun l => x (.inl l)) (eqEq_eq_gt_eq s τ fun l => x (.inr l))).trans ?_
    refine (congrArg _ (sum_eq_mul_eq (J := A × ∀ l, τ.X l) (x (.inr (.inr ())), fun l => x (.inr (.inl l)))
      fun p => τ.T p.1 p.2).symm).trans ((mul_sum ..).trans (sum_congr rfl fun p _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((and_eq_mul ..).symm.trans (congrArg fn126 (propext ⟨fun h => funext ?_, ?_⟩)))
    · obtain ⟨rfl, rfl⟩ := h
      rintro (l | l | l) <;> rfl
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · refine (sum_eq_mul_eq (J := A × ∀ l, τ.X l) (ω, x) fun p => τ.T p.1 p.2).symm.trans (sum_congr rfl fun p _ => ?_)
    exact congrArg (· * _) ((congrArg fn126 (propext Prod.ext_iff)).trans (and_eq_mul ..))
  · obtain rfl : p.2 = x := ne_zero_iff2.1 (right_ne_zero_of_mul h)
    refine Eq.ge ((field_eq_gt_inl ..).trans ((congrArg₂ (· + ·) (eqEq_eq_zero3 _) (eqEq_eq_add_eq ..)).trans ?_))
    exact (zero_add _).trans ((congrArg _ (eqEq_eq_zero3 _)).trans (add_zero _))

theorem paired_add_paired_eqEq_mul_paired_eqEq (s s' : ℝ) (t u : LabelledNetwork A) :
    (paired (s + s') t u).Eq16 ((paired s (eqEq8 A) u).mul ((paired s' t (eqEq8 A)).shift !₂[0, s])) := by
  have h₁ (k) : eqEqEq (s + s') t u k = eqEqEq s (t.shift !₂[0, s']) u k := by
    refine congrArg (fun y => (eqEqEq s t u k).eqFieldEq y (eqEqEq s t u k).wt (eqEqEq s t u k).field7) (funext ?_)
    rintro (l | l)
    · change t.d l + !₂[0, s + s'] = t.d l + !₂[0, s'] + !₂[0, s]
      ext i
      fin_cases i <;> simp [add_assoc, add_comm]
    · rfl
  have h₂ (a b : Network) (c c' : ℝ) (p : Plane) : (a.up c).mul ((b.up c').shift p) = (a.mul (b.shift p)).up (c + c') :=
    congrArg (fun w => { a.mul (b.shift p) with field7 := w }) (add_add_add_comm ..)
  rw [paired_eq_paired3, paired_eq_paired3, paired_eq_paired3, h₁, h₂, add_mul, neg_add]
  exact ((eqEq_pred_eqEq (shift_zero_loc_field s' t) (Loc.aux37 u) _).aux23.trans (eqEq_field_eqEq_mul ..)).up _

theorem aux448 (τ : LabelledNetwork A) (hR : 0 ≤ R) (hτ : ∀ l, ‖τ.d l‖ ≤ R) : ∃ Y : Network, Y.T ≠ 0 ∧ Y.fn243 F = τ.mul2 F ∧
    (∀ v, ‖Y.y v‖ ≤ R) ∧ τ.Eq16 (field38 (eqEq8 A) Y) := by
  have h0 : (!₂[0, 0] : Plane) = 0 := by
    ext i
    fin_cases i <;> rfl
  by_cases h : (eqEqEq 0 τ (eqEq8 A) fun β α => fn126 (β = α)).T = 0
  ·
    have h6 (ω x) : τ.T ω x = 0 := (eqEq_eq_gt_eq 0 τ (Sum.rec x fun _ => ω)).symm.trans (congrFun h _)
    refine ⟨(Network.twistBy Unit τ.d).up (τ.mul2 F), Function.ne_iff.2 ⟨fun _ => (), ?_⟩, ?_, hτ,
      Loc.aux23 ⟨_, eq_gt_mem_closureAbs3 0, fun ω x => ?_, fun _ _ _ _ h => absurd rfl h⟩ fun l => Or.inr ⟨.inr l, rfl⟩⟩
    · exact (ite_eq_left fun _ _ => rfl).trans_ne one_ne_zero
    · simp [Network.eq_add5, Network.twistBy_eq_halfPerimeter_mul]
    · simp [h6]
  · have e := shift_zero_loc_field 0 τ
    rw [show τ.shift !₂[0, 0] = τ by simp only [LabelledNetwork.shift, h0, add_zero]] at e
    refine ⟨_, h, ?_, ?_, e.aux23 fun l => Or.inr ⟨.inr (.inl l), ?_⟩⟩
    · rw [LabelledNetwork.mul2, paired_eq_paired3, Network.eq_add5, zero_mul, neg_zero, add_zero]
    · rintro (l | l)
      · exact (congrArg norm ((congrArg _ h0).trans (add_zero _))).trans_le (hτ l)
      · exact norm_zero.trans_le hR
    · exact (congrArg _ h0).trans (add_zero _)

end CoreLib.Networks.NSAbsInlEq
