module

public import Arithmetic.CoreLib.Networks.EqOptionExistsMemAbbrev
public import Arithmetic.CoreLib.Networks.PairedAddMulLog

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSAlong2
open Flat (halfPerimeter)

variable (F : Flat) {A : Type} [Fintype A] (c u : LabelledNetwork A) (n : ℕ) (l : ℝ) (q : Plane)

def sym : Network :=
  { eqGt24 0 (eqBoolFin c n 0 0) u with
    y := Sum.elim (Sum.elim (fun b => bif b then !₂[0, l] else q) fun p => c.d p.2) u.d }

abbrev inlFalseSection : (sym c u n l q).V := .inl (.inl false)

section eqGt7
variable {c u n l q} (z : ∀ v, (sym c u n l q).X v)
def fn248 : Fin (n + 1) := z (.inl (.inl false))
def top : Fin (n + 1) → A := z (.inl (.inl true))
def inlInrDef (p : Fin n) (v : c.L) : c.X v := z (.inl (.inr (p, v)))
def fn245 (v : u.L) : u.X v := z (.inr v)

theorem sym_eq_top_mul : (sym c u n l q).T z =
    u.T (top z (fn248 z)) (fn245 z) * ∏ p, c.T (top z ((fn248 z).succAbove p)) (inlInrDef z p) := by
  refine (eqGt_eq_sum_eq 0 _ u z).trans ((sum_congr rfl fun ω _ => ?_).trans ((sum_eq_mul_eq2 (top z (fn248 z)) fun ω =>
    (∏ p, c.T (top z ((fn248 z).succAbove p)) (inlInrDef z p)) * u.T ω (fn245 z)).trans (mul_comm ..)))
  exact (congrArg (· * _) (zero_eq_mul3 _)).trans (mul_assoc ..)

theorem sym_eq_add_sum : (sym c u n l q).fn149 z = u.fn149 (fn245 z) + ∑ p, c.fn149 (inlInrDef z p) := by
  refine (eqEq_eq_add_eq 0 (eqBoolFin c n 0 0) u (fun β α => fn126 (β = α)) z).trans ((add_comm ..).trans (congrArg _ ?_))
  refine (congrArg (· + n * c.field7) (Fintype.sum_sum_type
    fun v => (eqBoolFin c n 0 0).wt v (z (.inl v)))).trans ?_
  have h₁ : ∑ b : Bool, (eqBoolFin c n 0 0).wt (.inl b) (z (.inl (.inl b))) = 0 := sum_const_zero
  have h₂ : ∑ p : Fin n × c.L, (eqBoolFin c n 0 0).wt (.inr p) (z (.inl (.inr p))) =
      ∑ p, ∑ v, c.wt v (inlInrDef z p v) := Fintype.sum_prod_type _
  rw [h₁, h₂]
  simp [LabelledNetwork.fn149, sum_add_distrib]
end eqGt7

variable {c u} in
theorem sym_ne_zero (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l q).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hc
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  obtain ⟨ω', x2⟩ := hu
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 x2
  let z : ∀ v, (sym c u n l q).X v := Sum.rec (Sum.rec
    (fun b => Bool.rec (0 : Fin (n + 1)) (Fin.cons ω' fun _ => ω : Fin (n + 1) → A) b) fun p => x p.2) x'
  exact Function.ne_iff.2 ⟨z, (sym_eq_top_mul z).trans_ne (mul_ne_zero hx' (prod_ne_zero_iff.2 fun _ _ => hx))⟩

theorem eqGt_eqBool_eq_sym (δ h : ℝ) : eqGt24 δ (eqBoolFin c n δ h) u = sym c u n (δ + h) !₂[0, δ] := by
  refine eqField_eq_eqField (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact zero_add _
  · exact (zero_plane_add_zero h δ).trans (by rw [add_comm]; rfl)
  · exact sub_add_cancel ..
  · rfl

theorem eqGt_zero_eqBool_shift (δ h : ℝ) :
    (eqGt24 0 (eqBoolFin c n δ h) u).shift !₂[0, δ] = sym c (u.shift !₂[0, δ]) n (δ + h) !₂[0, δ] := by
  have h0 (p : Plane) : p + !₂[0, 0] + !₂[0, δ] = p + !₂[0, δ] := by rw [zero_plane_eq_zero2, add_zero]
  refine eqField_eq_eqField (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact (h0 _).trans (zero_add _)
  · exact (h0 _).trans ((zero_plane_add_zero h δ).trans (by rw [add_comm]; rfl))
  · exact (h0 _).trans (sub_add_cancel ..)
  · rfl

variable {c u} in
theorem sym_le_sym_add_dist_mul_log (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) (q' : Plane) :
    (sym c u n l q').fn243 F ≤ (sym c u n l q).fn243 F + dist q q' * Real.log (n + 1) := by
  have h := eqField_field_le_add F (sym c u n l q) (sym_ne_zero n l q hc hu) (inlFalseSection c u n l q) (sym c u n l q').y (by
    rintro (((_ | _) | p) | v) fn94
    exacts [absurd rfl fn94, rfl, rfl, rfl])
  have e : Fintype.card ((sym c u n l q).X (inlFalseSection c u n l q)) = n + 1 := Fintype.card_fin (n + 1)
  rw [e, Nat.cast_succ] at h
  exact h

theorem sym_zero_eqGt_eqEq : (sym c u n l !₂[0, l]).Eq16 ((eqGt24 l (LabelledNetwork.eqEq8 A) u).mul (fn91 l c n)) := by
  refine aux248 (fun z => Sum.rec (eqGt17 l u (top z (fn248 z)) (fn245 z))
    (eqGtOneTheorem l c (fun p => top z ((fn248 z).succAbove p)) (inlInrDef z))) ?_ (fun z => ?_) fun z _ => ?_
  · have hloc (x₁ x₂ : ∀ v, (sym c u n l !₂[0, l]).X v)
        (h : ∀ v, (sym c u n l !₂[0, l]).y v = 0 + !₂[0, l] → x₁ v = x₂ v) : top x₁ = top x₂ ∧ fn248 x₁ = fn248 x₂ :=
      ⟨h (.inl (.inl true)) (zero_add _).symm, h (.inl (.inl false)) (zero_add _).symm⟩
    rintro ((_ | v) | ⟨p, _ | v⟩) x₁ x₂ h
    · exact congr($((hloc x₁ x₂ h).1) $((hloc x₁ x₂ h).2))
    · exact h (.inr v) rfl
    · exact congr($((hloc x₁ x₂ h).1) (Fin.succAbove $((hloc x₁ x₂ h).2) p))
    · exact h (.inl (.inr (p, v))) rfl
  · exact (sym_eq_top_mul z).trans (congrArg₂ (· * ·) (eqGt_eqEq_eqGt_eq2 l u ..) (eqGt_eq_prod2 l c n ..)).symm
  · exact ((sym_eq_add_sum z).trans
      ((NS2.mul_eq_gt_inl_add_eq_gt ..).trans (congrArg₂ (· + ·) (eqGt_eqEq_eqGt_eq l u ..) (eqGt_eq_sum l c n ..))).symm).le

variable {c u} in
theorem sym_zero_le_eqGt (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l !₂[0, l]).fn243 F ≤
    (eqGt24 l (LabelledNetwork.eqEq8 A) u).fn243 F + n * (eqGt24 l (LabelledNetwork.eqEq8 A) c).fn243 F := by
  have h := (sym_zero_eqGt_eqEq c u n l).le276 F (sym_ne_zero n l _ hc hu)
  rwa [Network.mul_eq_add2 F (eqGt_eqEq_ne_zero l hu) (ne_zero49 l n hc), eq_mul_eqGt_eqEq F l n hc] at h

abbrev symZeroEq : Network := (sym c c n l 0).eq60 (M := Fin (n + 1)) (inlFalseSection c c n l 0) (fun i => i) c.d

abbrev oneEq : Network := Network.twistBy (Fin (n + 1)) fun o : Option c.L => o.elim 0 c.d

theorem symZero_oneEq_mul_add : (symZeroEq c n l).Eq16 ((oneEq c n).mul (fn91 l c (n + 1))) := by
  let s (z : ∀ v, (symZeroEq c n l).X v) : ∀ v, (sym c c n l 0).X v := fun v => z (.inl v)
  let i (z : ∀ v, (symZeroEq c n l).X v) (v : c.L) : Fin (n + 1) := z (.inr v)
  let w (z : ∀ v, (symZeroEq c n l).X v) (j : Fin (n + 1)) (v : c.L) : c.X v :=
    Fin.insertNth (α := fun _ => c.X v) (i z v) (fn245 (s z) v) (fun p => inlInrDef (s z) p v) j
  have hw (z) (h : ∀ v, i z v = fn248 (s z)) :
      w z (fn248 (s z)) = fn245 (s z) ∧ ∀ p, w z ((fn248 (s z)).succAbove p) = inlInrDef (s z) p :=
    ⟨funext fun v => by simp only [w, h v, Fin.insertNth_apply_same],
      fun p => funext fun v => by simp only [w, h v, Fin.insertNth_apply_succAbove]⟩
  have hT (z) : (symZeroEq c n l).T z = fn126 (∀ v, i z v = fn248 (s z)) * (sym c c n l 0).T (s z) := zero_eq_mul3 _
  refine aux248 (fun z => Sum.rec (Option.rec (fn248 (s z)) (i z)) (eqGtOneTheorem l c (top (s z)) (w z)))
    ?_ (fun z => ?_) fun z hz => ?_
  · rintro ((_ | v) | ⟨j, _ | v⟩) x₁ x₂ h
    · exact h (.inl (.inl (.inl false))) rfl
    · exact h (.inr v) rfl
    · exact congrFun (h (.inl (.inl (.inl true))) (zero_add _).symm) j
    · have h₁ : i x₁ v = i x₂ v := h (.inr v) rfl
      have h₂ : fn245 (s x₁) v = fn245 (s x₂) v := h (.inl (.inr v)) rfl
      have h₃ (p) : inlInrDef (s x₁) p v = inlInrDef (s x₂) p v := h (.inl (.inl (.inr (p, v)))) rfl
      change w x₁ j v = w x₂ j v
      simp only [w, h₁, h₂, h₃]
  · have hU : (oneEq c n).T (Option.rec (fn248 (s z)) (i z)) = fn126 (∀ v, i z v = fn248 (s z)) := by
      refine (zero_eq_mul3 1).trans ((mul_one _).trans (congrArg fn126 (propext ⟨fun h v => h (some v) none, ?_⟩)))
      rintro h (_ | v) (_ | v')
      exacts [rfl, (h v').symm, h v, (h v).trans (h v').symm]
    refine (hT z).trans (Eq.symm ((congrArg₂ (· * ·) hU (eqGt_eq_prod2 l c (n + 1) ..)).trans ?_))
    by_cases h : ∀ v, i z v = fn248 (s z)
    · rw [sym_eq_top_mul, Fin.prod_univ_succAbove _ (fn248 (s z)), (hw z h).1]
      simp only [(hw z h).2]
    · rw [eq_zero85 h, zero_mul, zero_mul]
  · have h : ∀ v, i z v = fn248 (s z) := ne_zero_iff2.1 (left_ne_zero_of_mul ((hT z).symm.trans_ne hz))
    have hU (x) : (oneEq c n).fn149 x = 0 := (add_zero _).trans sum_const_zero
    refine (Network.eq395 _ _ _ _ z).trans_le (ge_of_eq
      ((NS2.mul_eq_gt_inl_add_eq_gt ..).trans ((congrArg₂ (· + ·) (hU _) (eqGt_eq_sum l c (n + 1) ..)).trans ?_)))
    rw [zero_add, Fin.sum_univ_succAbove _ (fn248 (s z)), (hw z h).1]
    simp only [(hw z h).2]
    exact (sym_eq_add_sum (s z)).symm

variable {c} in
theorem sym_zero_le_add (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.field23 ≤ R) : (sym c c n l 0).fn243 F ≤
    (n + 1) * (eqGt24 l (LabelledNetwork.eqEq8 A) c).fn243 F + Real.pi * R * Real.log (n + 1) := by
  have h := ((Network.aux403 ..).trans (symZero_oneEq_mul_add c n l)).le276 F (sym_ne_zero n l 0 hc hc)
  have h0 : 0 ≤ R := c.zero_le_field2.trans hR
  have hU : (oneEq c n).T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (0 : Fin (n + 1)),
    ((zero_eq_mul3 1).trans (mul_one _)).trans_ne (ne_zero_iff2.2 fun _ _ => rfl)⟩
  have hV : halfPerimeter (fun o : Option c.L => o.elim 0 c.d) ≤ Real.pi * R := by
    refine (halfPerimeter_le_halfPerimeter_add _ (fun _ => 0) h0 ?_).trans_eq (by rw [halfPerimeter_eq_gt_eq_zero, zero_add])
    rintro (_ | v)
    exacts [(dist_self _).trans_le h0, (dist_zero_right _).trans_le ((c.norm_le_field v).trans hR)]
  rw [Network.mul_eq_add2 F hU (ne_zero49 l _ hc), eq_mul_eqGt_eqEq F l _ hc, Network.twistBy_eq_halfPerimeter_mul, Fintype.card_fin, Nat.cast_succ] at h
  have hl : 0 ≤ Real.log (n + 1) := Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg)
  linarith [mul_le_mul_of_nonneg_right hV hl]

variable {c} in
theorem sym_rescaleBy_zero_mul (hc : ∃ ω, c.T ω ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (sym c (c.rescaleBy s) n l !₂[0, t * l]).fn243 F ≤
      s * (sym c c n l 0).fn243 F + t * (sym c (c.rescaleBy 0) n l !₂[0, l]).fn243 F := by
  let b := sym c (c.rescaleBy 0) n l !₂[0, l]
  refine le_of_eq_of_le (congrArg (Network.fn243 F) (eqField_eq_eqField (sym c c n l 0) (funext ?_) (funext ?_) ?_))
    (eqField_smul_add_smul F (sym c c n l 0) (sym_ne_zero n l 0 hc hc) _ b.y _ b.wt _ b.field7 hs ht hst)
  · rintro (((_ | _) | p) | v)
    · change !₂[0, t * l] = s • (0 : Plane) + t • !₂[0, l]
      rw [smul_zero, zero_add, smul_zero_plane_eq]
    · exact (Convex.combo_self hst _).symm
    · exact (Convex.combo_self hst _).symm
    · change s • c.d v = s • c.d v + t • (0 : ℝ) • c.d v
      rw [zero_smul, smul_zero, add_zero]
  · rintro (v | v)
    · exact (Convex.combo_self hst _).symm
    · funext x
      change s * c.wt v x = s * c.wt v x + t * (0 * c.wt v x)
      ring
  · change n * c.field7 + s * c.field7 = s * (n * c.field7 + c.field7) + t * (n * c.field7 + 0 * c.field7)
    linear_combination -(n * c.field7) * hst

end CoreLib.Networks.NSAlong2
