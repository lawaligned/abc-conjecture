module

public import Arithmetic.CoreLib.Networks.MulPullbackEq
public import Arithmetic.CoreLib.Networks.FieldEqGtInl

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSAbsInlEq
open LabelledNetwork
open Flat (halfPerimeter)
variable {A B M ι κ : Type} [Fintype M] [Fintype ι] [Fintype κ] (F : Flat) {s G R : ℝ}

theorem eqRec_le_eqGt_eq (a : Network) (v₀ : a.V) (c : a.X v₀ → M) [Nonempty M] (Y : M → Network) (hY : ∀ m, (Y m).T ≠ 0)
    (hR : 0 ≤ R) (hq : ∀ m v, dist ((Y m).y v) (a.y v₀) ≤ R) (hG : 0 < G) : (a.eqRecEq v₀ c Y).ex F G ≤
      (a.eqGtAddEqZero v₀ fun x => (Y (c x)).fn243 F).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  classical
  have h := Network.eqRec_le_eqGt_eq_gt_mul_exp F a {v₀} (Function.update (β := fun v => a.X v → M) (fun _ _ => Classical.arbitrary M) v₀ c)
    (fun x _ u hu v fn94 => by rw [mem_singleton.1 hu, mem_singleton.1 fn94]) (mem_singleton_self v₀) Y hY hG
  rw [Function.update_self] at h
  have h₁ : halfPerimeter (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y p.2) ≤
      Real.pi * R := by
    refine (halfPerimeter_le_halfPerimeter_add _ (fun _ => a.y v₀) hR ?_).trans_eq (by rw [halfPerimeter_eq_gt_eq_zero, zero_add])
    rintro (⟨v, fn94⟩ | p)
    · simpa [mem_singleton.1 fn94] using hR
    · exact hq p.1 p.2
  have h₂ := zero_le_halfPerimeter fun v : ({v₀} : Finset a.V) => a.y v
  have h₃ := Network.zero_le14 F G (a.eqGtAddEqZero v₀ fun x => (Y (c x)).fn243 F)
  have h₄ := Real.log_natCast_nonneg (Fintype.card M)
  refine h.trans ?_
  gcongr
  linarith

open Classical in
def fn99 (Y : M → Network) : LabelledNetwork M where
  L := Σ m, (Y m).V
  X p := Option ((Y p.1).X p.2)
  T m := Network.impEqNoneSum (X := fun m => (Y m).X) m (Y m).T
  d p := (Y p.1).y p.2
  wt p o := o.elim 0 ((Y p.1).wt p.2)
  field7 := 0

def eqEqEqGtSomeTheorem (Y : M → Network) (m : M) (y : ∀ v, (Y m).X v) : ∀ p, (fn99 Y).X p :=
  fun p => eqEq (fun m => eqGtEqFieldEq (Y m)) m y (some p)

theorem eq_sum_eq_eqEq (Y : M → Network) (m : M) (z) : (fn99 Y).T m z = ∑ y, fn126 (z = eqEqEqGtSomeTheorem Y m y) * (Y m).T y := by
  have h := eq_sum_eq_eqEq_one_mul_one (fun m => eqGtEqFieldEq (Y m)) (m, ()) fun | none => m | some p => z p
  refine (Eq.symm (h.symm.trans (ite_eq_left rfl))).trans ?_
  refine sum_congr rfl fun y _ => congrArg (fn126 · * _) (propext ⟨fun h => funext fun p => congrFun h (some p), ?_⟩)
  rintro rfl
  exact funext fun o => by cases o <;> rfl

theorem field_add_eqEq_eq (Y : M → Network) (m : M) (y) : (Y m).field7 + (fn99 Y).fn149 (eqEqEqGtSomeTheorem Y m y) = (Y m).fn149 y := by
  refine Eq.trans ?_ (eqEq_eq2 (a := fun m => eqGtEqFieldEq (Y m)) y)
  refine (add_assoc ..).symm.trans (congrArg (· + (0 : ℝ)) (Eq.symm ?_))
  exact Fintype.sum_option fun o => (fn170 fun m => eqGtEqFieldEq (Y m)).wt o (eqEq _ m y o)

theorem eq_gt_eq_add2 (a : ι → LabelledNetwork A) (g : ι → ℝ) (z) :
    (fn170 fun i => (a i).up (g i)).fn149 z = (fn170 a).fn149 z + g (z none) := by
  refine (add_zero _).trans ((Fintype.sum_option fun o => (fn170 fun i => (a i).up (g i)).wt o (z o)).trans (Eq.symm ?_))
  refine (congrArg (· + g (z none)) ((add_zero _).trans (Fintype.sum_option fun o => (fn170 a).wt o (z o)))).trans ?_
  exact add_right_comm ..

variable (a : ι → LabelledNetwork A) (c : ι → M) (Y : M → Network)

def eqGt18 : LabelledNetwork (ι × A) := ((fn170 fun i => (a i).up (Y (c i)).field7).mul (fn99 Y)).pullback fun ω => (ω, c ω.1)

theorem eq_gt_field_loc (hc : ∀ i j, (Y (c j)).V → c j = c i → j = i) :
    (fn170 fun i => field38 (a i) (Y (c i))).Loc (eqGt18 a c Y) := by
  refine loc10 (e := eqGt18 a c Y)
    (fun i y => Sum.rec (eqEq a i fun l => y (.inl l)) (eqEqEqGtSomeTheorem Y (c i) fun v => y (.inr v))) (fun ω x => ?_)
    (fun i y => ?_) (fun x => fun | none => x (.inl none) | some ⟨i, .inl l⟩ => x (.inl (some ⟨i, l⟩))
                                  | some ⟨i, .inr v⟩ => x (.inr ⟨c i, v⟩)) ?_
    fun i y => (eq_eqEq_iff_none _).2 ⟨rfl, ?_, ?_⟩
  · refine (congrArg₂ (· * ·) (eq_sum_eq_eqEq_one_mul_one a ω fun l => x (.inl l)) (eq_sum_eq_eqEq Y (c ω.1) fun l => x (.inr l))).trans
      ((sum_eq_eq (X := (field38 (a ω.1) (Y (c ω.1))).X) _ _).symm.trans (sum_congr rfl fun y _ => ?_))
    refine (mul_mul_mul_comm ..).trans (congrArg (· * _) ((and_eq_mul ..).symm.trans (congrArg fn126 (propext ?_))))
    refine ⟨fun h => funext ?_, ?_⟩
    · rintro (l | l)
      exacts [congrFun h.1 l, congrFun h.2 l]
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · refine Eq.ge ((mul_eq_gt_inl_add_eq_gt (fn170 fun i => (a i).up (Y (c i)).field7) (fn99 Y) _).trans ?_)
    refine (congrArg (· + _) (eq_gt_eq_add2 a (fun i => (Y (c i)).field7) (eqEq a i fun l => y (.inl l)))).trans ?_
    exact (add_assoc ..).trans ((congrArg₂ (· + ·) (eqEq_eq2 _) (field_add_eqEq_eq ..)).trans (field_eq_gt_inl ..).symm)
  · rintro (_ | ⟨i, l | v⟩) x x' h
    exacts [h (.inl none) rfl, h (.inl (some ⟨i, l⟩)) rfl, h (.inr ⟨c i, v⟩) rfl]
  · rintro j (l | v) hj
    exacts [eqEq_some_eq_none _ hj l, eqEq_some_eq_none (a := fun m => eqGtEqFieldEq (Y m)) _ (mt (hc i j v) hj) v]
  · rintro (l | v)
    exacts [eqEq_some_eq_some _ l, eqEq_some_eq_some (a := fun m => eqGtEqFieldEq (Y m)) _ v]

variable [Fintype A] [Fintype B]

theorem eqEq_eqGt_eqEq_eqRec (t : LabelledNetwork B) (k : B → ι × A → ℚ) :
    (eqEqEq s t (eqGt18 a c Y) k).Eq16 ((eqEqEq s t (fn170 a) k).eqRecEq (.inr none) c Y) := by
  refine Network.Eq16.aux299 (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr p => .inr (.inr p)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl fun α _ => ?_)))
    refine (mul_assoc ..).trans (congrArg _ ?_)
    by_cases h : z (.inr (.inl none)) = α.1
    · exact congrArg (fun i => _ * (fn99 Y).T (c i) fun p => z (.inr (.inr p))) h
    · have h0 := eq_zero80 (a := a) (z := fun l => z (.inr (.inl l))) h
      exact (mul_eq_zero_of_left h0 _).trans (mul_eq_zero_of_left h0 _).symm
  · refine ((eqEq_eq_add_eq ..).trans (Eq.symm ((NS2.eqRec_eq_gt_inl_add_inl_field ..).trans ((congrArg (· + _) (eqEq_eq_add_eq ..)).trans ?_)))).le
    refine (add_assoc ..).trans (congrArg _ (Eq.symm ((mul_eq_gt_inl_add_eq_gt _ (fn99 Y) _).trans ?_)))
    refine (congrArg (· + _) (eq_gt_eq_add2 a (fun i => (Y (c i)).field7) _)).trans ((add_assoc ..).trans ?_)
    exact congrArg _ (congrArg _ (add_zero _))

theorem eqEq_eq_gt_field [Nonempty M] (t : LabelledNetwork B) (k : B → ι × A → ℚ) (hc : ∀ i j, (Y (c j)).V → c j = c i → j = i)
    (hY : ∀ m, (Y m).T ≠ 0) (hR : 0 ≤ R) (hq : ∀ m v, ‖(Y m).y v‖ ≤ R) (hG : 0 < G) :
    (eqEqEq s t (fn170 fun i => field38 (a i) (Y (c i))) k).ex F G ≤
      (eqEqEq s t (fn170 fun i => (a i).up ((Y (c i)).fn243 F)) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  refine (((eqEq_pred_eqEq (Loc.aux37 t) (eq_gt_field_loc a c Y hc) k).aux23.trans (eqEq_eqGt_eqEq_eqRec a c Y t k)).le257 F hG).trans
    ((eqRec_le_eqGt_eq F (eqEqEq s t (fn170 a) k) (.inr none) c Y hY hR
      (fun m v => (dist_zero_right _).trans_le (hq m v)) hG).trans
      (mul_le_mul_of_nonneg_right (Network.Eq16.le257 F ?_ hG) (Real.exp_pos _).le))
  refine Network.Eq16.aux299 id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun z => ?_) fun z _ => ?_
  · rw [prod_const_one, one_mul]
    rfl
  · refine ((NS2.eqGt_eq_add ..).trans ((congrArg (· + _) (eqEq_eq_add_eq ..)).trans ((add_assoc ..).trans ?_))).le
    exact Eq.symm ((eqEq_eq_add_eq ..).trans (congrArg _ (eq_gt_eq_add2 a (fun i => (Y (c i)).fn243 F) _)))

private def one_one : Network := { Network.twistBy Unit (Empty.elim : Empty → Plane) with T := fun _ => 1 }

private theorem field_oneOne (e : LabelledNetwork A) : e.Eq16 (field38 e one_one) := by
  refine Eq16.aux299 (Sum.elim id Empty.elim) (Sum.rec (fun _ => rfl) fun v => v.elim)
    (fun l => Or.inr ⟨.inl l, rfl⟩) (fun _ _ => 1) (Sum.rec (fun _ => id) fun v => v.elim) (fun ω z => ?_)
    fun ω z _ => ?_
  · rw [prod_const_one, one_mul]
    exact (mul_one _).symm
  · exact Eq.ge ((field_eq_gt_inl ..).trans ((congrArg _ ((add_zero _).trans sum_const_zero)).trans (add_zero _)))

omit [Fintype A] in
private theorem eq313 (e : LabelledNetwork A) (c c' : ℝ) : (e.up c).up c' = e.up (c + c') :=
  congrArg (fun w => { e with field7 := w }) (add_assoc ..)

theorem eqGt_eq_gt_elim {r r' : LabelledNetwork A} {Y : Network} (h : r'.Eq16 (field38 r Y)) (hY : Y.T ≠ 0) (hR : 0 ≤ R)
    (hq : ∀ v, ‖Y.y v‖ ≤ R) (hG : 0 < G) (w : ℝ) (b : κ → LabelledNetwork A) (a : ι → LabelledNetwork A) (m : Matrix (Option κ) ι ℚ) :
    (eqGt20 s (fun o => o.elim (r'.up w) b) a m).ex F G ≤
      (eqGt20 s (fun o => o.elim (r.up (w + Y.fn243 F)) b) a m).ex F G * Real.exp (Real.pi * R * Real.log 2 / G) := by
  have h1 : one_one.T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (), one_ne_zero⟩
  have h2 : one_one.fn243 F = 0 := NS2.eq_field2 F ⟨Empty.elim⟩ h1
  have key := eqEq_eq_gt_field F (s := -s) (fun o : Option κ => o.elim (r.up w) b) Option.isSome
    (fun μ => cond μ one_one Y) (fn170 a) (fun α β => fn126 (β.2 = α.2) * m β.1 α.1) ?_ ?_ hR ?_ hG
  · rw [← eqEq_eq_eqEq_sub, ← eqEq_eq_eqEq_sub, Fintype.card_bool, Nat.cast_ofNat] at key
    rw [eqGt_eq_eqEq_eq, eqGt_eq_eqEq_eq, Network.eq_exp_div_mul, Network.eq_exp_div_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (((eqEq25 (aux465 ?_) (Eq16.aux37 _) _).le257 F hG).trans (key.trans
      (mul_le_mul_of_nonneg_right ((eqEq25 (aux465 ?_) (Eq16.aux37 _) _).le257 F hG) (Real.exp_pos _).le)))
      (Real.exp_pos _).le
    · rintro (_ | k)
      exacts [field_eq_field6 r Y w ▸ h.up le_rfl, field_oneOne _]
    · rintro (_ | k)
      · exact eq313 r w _ ▸ Eq16.aux37 _
      · simpa [LabelledNetwork.up, h2] using Eq16.aux37 (b k)
  · rintro (_ | i) (_ | j) v fn94
    exacts [rfl, v.elim, absurd fn94 Bool.false_ne_true, v.elim]
  · rintro (_ | _)
    exacts [hY, h1]
  · rintro (_ | _) v
    exacts [hq v, v.elim]

end CoreLib.Networks.NSAbsInlEq
