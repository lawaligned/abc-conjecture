module

public import Arithmetic.CoreLib.Networks.EqGtInl

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks
open Flat (halfPerimeter)
variable {A B M ι ι' κ κ' : Type} [Fintype A] [Fintype B] [Fintype M] [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  (F : Flat) {s G R : ℝ}

theorem Network.eqDef_eq_gt_sum (a : Network) (g : ∀ v, a.X v → ℕ) (e : ℕ) (h : ∀ x, a.T x ≠ 0 → e ≤ ∑ v, g v (x v)) :
    (a.eqDefEqField fun x => if ∑ v, g v (x v) = e then a.T x else 0).sum3 a := by
  classical
  let A (v : a.V) (x x' : ∀ v, a.X v) : Polynomial ℚ := if x v = x' v then Polynomial.X ^ g v (x v) else 0
  have hA (x x') : ∏ v, A v x x' = if x = x' then Polynomial.X ^ ∑ v, g v (x v) else 0 := by
    simp only [A, prod_ite_zero, prod_pow_eq_pow_sum, mem_univ, forall_true_left, funext_iff]
  refine ⟨{ Z := a.V, place := a.y, p := id, p' := id, hp := fun _ => rfl, hp' := fun _ => rfl, A := A
            loc := fun v _ _ _ _ h h' => by simp only [A, h v rfl, h' v rfl] }, e, fun x i hi => ?_,
    fun x x' _ hx => ?_⟩
  · change ∀ v, a.X v at x
    change (∑ x', (∏ v, A v x x') * Polynomial.C (a.T x')).coeff i =
      if i = e then if ∑ v, g v (x v) = e then a.T x else 0 else 0
    simp only [hA, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
      one_mul]
    by_cases h0 : a.T x = 0
    · simp [h0]
    · have := h x h0
      split_ifs <;> first | rfl | omega
  · obtain rfl : x = x' := funext fun v => not_not.1 fun fn94 => hx v (ite_eq_right fn94)
    exact le_rfl

theorem halfPerimeter_eqEq_le_add (hs : 0 ≤ s) (t : LabelledNetwork B) (u : LabelledNetwork A) (k : B → A → ℚ) (hR : 0 ≤ R) (ht : ∀ l, ‖t.d l‖ ≤ R)
    (hu : ∀ l, ‖u.d l‖ ≤ R) : halfPerimeter (eqEqEq s t u k).y ≤ s + 4 * R := by
  have h₀ (p q : Plane) : dist (p + q) q = ‖p‖ := by simp
  have h₁ := halfPerimeter_le_halfPerimeter_add (eqEqEq s t u k).y (Sum.elim (fun _ => !₂[0, s]) fun _ => 0) hR (by
    rintro (l | l)
    · exact (h₀ (t.d l) _).trans_le (ht l)
    · exact (dist_zero_right _).trans_le (hu l))
  have h₂ := halfPerimeter_le_halfPerimeter (Sum.elim (fun _ : t.L => (!₂[0, s] : Plane)) fun _ : u.L => 0) ![!₂[0, s], 0] (by
    rintro (l | l)
    exacts [subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩])
  have h₃ : dist (!₂[0, s] : Plane) 0 = s := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  rw [halfPerimeter_eq_dist, h₃] at h₂
  exact h₁.trans (add_le_add h₂ (mul_le_mul_of_nonneg_right Real.pi_le_four hR))

omit [Fintype A] in
theorem LabelledNetwork.norm_le {a : ι → LabelledNetwork A} (hR : 0 ≤ R) (h : ∀ i l, ‖(a i).d l‖ ≤ R) (o) : ‖(fn170 a).d o‖ ≤ R := by
  rcases o with _ | ⟨i, l⟩
  exacts [norm_zero.trans_le hR, h i l]

variable (b : κ → LabelledNetwork A) (a : ι → LabelledNetwork A)

theorem eqGt_eq (s : ℝ) (m : Matrix κ ι ℚ) (z) : (eqGt20 s b a m).T z =
    m (z (.inl none)) (z (.inr none)) * (eqGt20 s b a fun _ _ => 1).T z := by
  refine Eq.symm ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans (sum_congr rfl fun α _ => ?_)))
  by_cases hβ : z (.inl none) = β.1
  · by_cases hα : z (.inr none) = α.1
    · rw [hβ, hα, ← mul_assoc, ← mul_assoc, mul_ite, mul_one, mul_zero]
    · have h := LabelledNetwork.eq_zero80 (a := a) (z := fun l => z (.inr l)) hα
      exact (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ h)).trans (mul_eq_zero_of_right _ h).symm
  · have h (c : ℚ) : c * _ * (LabelledNetwork.fn170 a).T α (fun l => z (.inr l)) = 0 := mul_eq_zero_of_left
      (mul_eq_zero_of_right _ (LabelledNetwork.eq_zero80 (a := b) (z := fun l => z (.inl l)) hβ)) _
    exact (mul_eq_zero_of_right _ (h _)).trans (h _).symm

theorem eqGt_eq_eqGt_eqDef (s : ℝ) (m m' : Matrix κ ι ℚ) (T : (∀ v, (eqGt20 s b a m).X v) → ℚ)
    (h : ∀ z, m' (z (.inl none)) (z (.inr none)) * (eqGt20 s b a fun _ _ => 1).T z = T z) :
    eqGt20 s b a m' = (eqGt20 s b a m).eqDefEqField T :=
  congrArg (eqGt20 s b a m).eqDefEqField (funext fun z => (eqGt_eq b a s m' z).trans (h z))

theorem eqGt_eq_add_eq (s : ℝ) (m : Matrix κ ι ℚ) (z) : (eqGt20 s b a m).fn149 z =
    (LabelledNetwork.fn170 b).fn149 (fun l => z (.inl l)) + (LabelledNetwork.fn170 a).fn149 (fun l => z (.inr l)) - s * Real.log (Fintype.card A) :=
  (Network.eq_add4 ..).trans ((congrArg (· + _) (eqEq_eq_add_eq ..)).trans (sub_eq_add_neg ..).symm)

theorem eqGt_zero_eq_zero : (eqGt20 s b a 0).ex F G = 0 :=
  Network.eq_zero77 F G (funext fun z => (eqGt_eq b a s 0 z).trans (zero_mul _))

theorem eqGt_sum_le_sum (hs : 0 ≤ s) (m : M → Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (eqGt20 s b a (∑ j, m j)).ex F G ≤ ∑ j, (eqGt20 s b a (m j)).ex F G := by
  have hV : halfPerimeter (eqGt20 s b a 0).y ≤ G :=
    (halfPerimeter_eqEq_le_add hs _ _ (fun _ _ => 0) hR (LabelledNetwork.norm_le hR hb) (LabelledNetwork.norm_le hR ha)).trans hG
  refine le_trans (le_of_eq (congrArg (Network.ex F G) (eqGt_eq_eqGt_eqDef b a s 0 _ _ fun z => ?_)))
    (Network.eqDef_sum_le_sum F (eqGt20 s b a 0) (fun j => (eqGt20 s b a (m j)).T) h0 hV)
  refine (congrArg (· * _) (Matrix.sum_apply ..)).trans ((sum_mul ..).trans (Eq.symm ?_))
  exact (Finset.sum_apply ..).trans (sum_congr rfl fun j _ => eqGt_eq b a s (m j) z)

theorem sum_eqGt_eq_gt [Inhabited M] [dec : DecidableEq M] (m : Matrix κ ι ℚ) (ρ : κ → M) (γ : ι → M)
    (h : ∀ k i, m k i ≠ 0 → ρ k = γ i) (hs : 0 < s) :
    ∑ μ, (eqGt20 s b a fun k i => if ρ k = μ then m k i else 0).ex F s ≤ (eqGt20 s b a m).ex F s := by
  obtain rfl : dec = fun μ μ' => Classical.propDecidable (μ = μ') := Subsingleton.elim ..
  classical
  let c : ∀ v, (eqGt20 s b a m).X v → M :=
    Sum.rec (Option.rec ρ fun _ _ => default) (Option.rec γ fun _ _ => default)
  let S : Finset (eqGt20 s b a m).V := {.inl none, .inr none}
  have hc : (eqGt20 s b a m).NeZeroImpMemEq S c := fun z hz => by
    have e := h _ _ (left_ne_zero_of_mul ((eqGt_eq b a s m z).symm.trans_ne hz))
    have fn94 : ∀ v ∈ S, c v (z v) = ρ (z (.inl none)) := fun v fn94 => by
      rcases mem_insert.1 fn94 with rfl | fn94
      · rfl
      · obtain rfl := mem_singleton.1 fn94
        exact e.symm
    exact fun u hu v hv' => (fn94 u hu).trans (fn94 v hv').symm
  have hV : s ≤ halfPerimeter fun v : S => (eqGt20 s b a m).y v := by
    have h₁ := halfPerimeter_le_halfPerimeter ![(0 : Plane) + !₂[0, s], 0] (fun v : S => (eqGt20 s b a m).y v) fun j => by
      refine subset_convexHull ℝ _ ?_
      fin_cases j
      exacts [⟨⟨.inl none, mem_insert_self ..⟩, rfl⟩, ⟨⟨.inr none, mem_insert_of_mem (mem_singleton_self _)⟩, rfl⟩]
    rw [halfPerimeter_eq_dist] at h₁
    refine le_trans (le_of_eq ?_) h₁
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs.le]
  refine le_trans (le_of_eq (sum_congr rfl fun μ _ => congrArg (Network.ex F s) ?_))
    (Network.sum_eqDef_eq_gt F (eqGt20 s b a m) S c hc (mem_insert_self ..) hs hV)
  refine eqGt_eq_eqGt_eqDef b a s m _ _ fun z => ?_
  exact (ite_mul ..).trans (if_congr Iff.rfl (eqGt_eq b a s m z).symm (zero_mul _))

theorem eqGt_eq_gt_add (m : Matrix κ ι ℚ) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ) (h : ∀ k i, m k i ≠ 0 → e ≤ ρ k + γ i)
    (hG : 0 < G) : (eqGt20 s b a fun k i => if ρ k + γ i = e then m k i else 0).ex F G ≤ (eqGt20 s b a m).ex F G := by
  let g : ∀ v, (eqGt20 s b a m).X v → ℕ := Sum.rec (Option.rec ρ fun _ _ => 0) (Option.rec γ fun _ _ => 0)
  have hg (z : ∀ v, (eqGt20 s b a m).X v) : ∑ v, g v (z v) = ρ (z (.inl none)) + γ (z (.inr none)) :=
    (Fintype.sum_sum_type fun v => g v (z v)).trans (congrArg₂ (· + ·)
      ((Fintype.sum_option fun v => g (.inl v) (z (.inl v))).trans ((congrArg _ sum_const_zero).trans (add_zero _)))
      ((Fintype.sum_option fun v => g (.inr v) (z (.inr v))).trans ((congrArg _ sum_const_zero).trans (add_zero _))))
  refine le_trans (le_of_eq (congrArg (Network.ex F G) ?_)) ((Network.eqDef_eq_gt_sum (eqGt20 s b a m) g e fun z hz =>
    (h _ _ (left_ne_zero_of_mul ((eqGt_eq b a s m z).symm.trans_ne hz))).trans (hg z).ge).le257 F hG)
  refine eqGt_eq_eqGt_eqDef b a s m _ _ fun z => ?_
  exact (ite_mul ..).trans (if_congr (iff_of_eq (congrArg (· = e) (hg z).symm)) (eqGt_eq b a s m z).symm (zero_mul _))

omit [Fintype A] in
theorem LabelledNetwork.eq_gt_eq_add2 (c : ℝ) (z) : (fn170 fun i => (a i).up c).fn149 z = (fn170 a).fn149 z + c := by
  refine (add_zero _).trans ((Fintype.sum_option fun o => (fn170 fun i => (a i).up c).wt o (z o)).trans (Eq.symm ?_))
  refine (congrArg (· + c) ((add_zero _).trans (Fintype.sum_option fun o => (fn170 a).wt o (z o)))).trans ?_
  exact add_right_comm ..

theorem eqGt_eq_gt_eq2 (m : Matrix κ ι ℚ) (c c' : ℝ) :
    (eqGt20 s (fun k => (b k).up c) (fun i => (a i).up c') m).ex F G =
      Real.exp ((c + c') / G) * (eqGt20 s b a m).ex F G := by
  refine Eq.trans (Network.eqField_field_eq F G ((eqGt20 s b a m).up (c + c'))
    (eqGt20 s (fun k => (b k).up c) (fun i => (a i).up c') m).wt (eqGt20 s b a m).field7 fun z => ?_) (Network.eq_exp_div_mul F _ _)
  have key {x y x' y' w : ℝ} (h : x' = x + c) (h' : y' = y + c') : x' + y' - w = x + y - w + (c + c') := by linarith
  exact (eqGt_eq_add_eq (fun k => (b k).up c) (fun i => (a i).up c') s m z).trans
    ((key (LabelledNetwork.eq_gt_eq_add2 b c _) (LabelledNetwork.eq_gt_eq_add2 a c' _)).trans
      ((Network.eq_add4 ..).trans (congrArg (· + (c + c')) (eqGt_eq_add_eq b a s m z))).symm)

theorem eqGt_comp_submatrix (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (eqGt20 s b a m).Eq16 (eqGt20 s (b ∘ f) (a ∘ e) (m.submatrix f e)) := by
  refine Network.Eq16.up (Network.Eq16.trans ?_ (eqEq_pred_eqEq (LabelledNetwork.pullback_map_loc_eq b f) (LabelledNetwork.pullback_map_loc_eq a e) _).aux23) _
  rw [eqEq_pullback_eq_eqEq s _ _ _ _ fun g => ?_]
  · exact Network.Eq16.aux37 _
  · exact Fintype.sum_equiv (f.prodCongr (Equiv.refl A)) _ _ fun β =>
      Fintype.sum_equiv (e.prodCongr (Equiv.refl A)) _ _ fun α => rfl

theorem eqGt_comp_submatrix_eq (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (eqGt20 s (b ∘ f) (a ∘ e) (m.submatrix f e)).ex F G = (eqGt20 s b a m).ex F G := by
  refine Network.eq236 F G ?_ (eqGt_comp_submatrix b a m e f)
  simpa [Function.comp_assoc] using eqGt_comp_submatrix (s := s) (b ∘ f) (a ∘ e) (m.submatrix f e) e.symm f.symm

theorem eqGt_mul_le_eqGt (a' : ι' → LabelledNetwork A) (m : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').Eq16 (a i)) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (eqGt20 s b a' (m * q)).ex F G ≤
      (eqGt20 s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  rw [eqGt20, eqGt20, Network.eq_exp_div_mul, Network.eq_exp_div_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (eqEq_eq_gt_sum_mul_one_le F s _ a a' q h _ hR ha hG))
    (Real.exp_pos _).le
  refine congrArg (fun k => (eqEqEq s (LabelledNetwork.fn170 b) (LabelledNetwork.fn170 a') k).ex F G) (funext₂ fun β α => ?_)
  split_ifs <;> simp [Matrix.mul_apply]

theorem eqGt_mul_le_eqGt_mul_exp_mul (b' : κ' → LabelledNetwork A) (m : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ)
    (h : ∀ k' k, p k' k ≠ 0 → (b' k').Eq16 (b k)) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (hG : 0 < G) :
    (eqGt20 s b' a (p * m)).ex F G ≤
      (eqGt20 s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (κ × κ')) / G) := by
  rw [eqGt20, eqGt20, Network.eq_exp_div_mul, Network.eq_exp_div_mul, mul_assoc, eqEq_eq_eqEq_sub, eqEq_eq_eqEq_sub F G s (LabelledNetwork.fn170 b)]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    (eqEq_eq_gt_sum_mul_one_le F (-s) _ b b' (fun k k' => p k' k) (fun k k' => h k' k) _ hR hb hG)) (Real.exp_pos _).le
  refine congrArg (fun k => (eqEqEq (-s) (LabelledNetwork.fn170 a) (LabelledNetwork.fn170 b') k).ex F G) (funext₂ fun α β => ?_)
  split_ifs <;> simp [Matrix.mul_apply, mul_comm]

open Classical in
private theorem eqGt_single_eq_eqEq (k : κ) (i : ι) (c : ℚ) : eqGt20 s b a (Matrix.single k i c) =
    (eqEqEq s ((LabelledNetwork.fn170 b).pullback (Prod.mk k)) ((LabelledNetwork.fn170 a).pullback (Prod.mk i)) fun β α =>
      c * if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A))) := by
  refine congrArg (Network.up · _) (eqEq_pullback_eq_eqEq s _ _ _ _ fun f => ?_).symm
  simp [Fintype.sum_prod_type, Matrix.single_apply, ite_and, eq_comm]

open Classical in
theorem eqGt_single_paired (k : κ) (i : ι) (c : ℚ) : (eqGt20 s b a (Matrix.single k i c)).Eq16 (paired s (b k) (a i)) :=
  eqGt_single_eq_eqEq b a k i c ▸ ((eqEq_eq_gt_mul ..).trans
    (eqEq_pred_eqEq (LabelledNetwork.pullback_loc b k) (LabelledNetwork.pullback_loc a i) _).aux23).up _

open Classical in
theorem paired_eqGt_single_one (k : κ) (i : ι) : (paired s (b k) (a i)).Eq16 (eqGt20 s b a (Matrix.single k i 1)) := by
  rw [eqGt_single_eq_eqEq]
  simp only [one_mul]
  exact (eqEq_pred_eqEq (LabelledNetwork.loc_pullback b k) (LabelledNetwork.loc_pullback a i) _).aux23.up _

theorem eqGt_le_sum_paired (hs : 0 ≤ s) (m : Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (eqGt20 s b a m).ex F G ≤ ∑ k, ∑ i, (paired s (b k) (a i)).ex F G := by
  classical
  have h := eqGt_sum_le_sum F b a hs (fun p : κ × ι => Matrix.single p.1 p.2 (m p.1 p.2)) hR hb ha hG h0
  simp only [Fintype.sum_prod_type, ← Matrix.matrix_eq_sum_single] at h
  refine h.trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)
  convert (eqGt_single_paired b a k i (m k i)).le257 F h0

theorem paired_eq_exp_add_div_mul_paired (t u : LabelledNetwork A) (c c' : ℝ) :
    (paired s (t.up c) (u.up c')).ex F G = Real.exp ((c + c') / G) * (paired s t u).ex F G := by
  rw [paired, paired, eqEq_eq_eqEq_add2, Network.eq_exp_div_mul, Network.eq_exp_div_mul, Network.eq_exp_div_mul, mul_left_comm]

end CoreLib.Networks
