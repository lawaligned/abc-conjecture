module

public import Arithmetic.CoreLib.Networks.Paired
public import Arithmetic.CoreLib.Networks.EqGtLeSumPaired
public import Arithmetic.CoreLib.Networks.PiProdEqSum

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSAlong2
open Flat (halfPerimeter)

variable (F : Flat) {A : Type} [Fintype A]

theorem aux248 {a b : Network} (ψ : (∀ v, a.X v) → ∀ v, b.X v)
    (hψ : ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → ψ x₁ v' = ψ x₂ v') (hT : ∀ x, a.T x = b.T (ψ x))
    (hw : ∀ x, a.T x ≠ 0 → a.fn149 x ≤ b.fn149 (ψ x)) : a.Eq16 b := by
  refine (Network.pred23 (K := fun x x' => fn126 (x' = ψ x)) (eq_gt_mem_closureAbs4 b.y (fun v x x' => x' v = ψ x v)
    (fun v _ _ _ _ h h' => by simp only [hψ v _ _ h, h' v rfl]) fun _ _ => funext_iff) (fun x => ?_)
    fun x x' h h' => ?_).aux23
  · rw [sum_eq_mul_eq, hT]
  · obtain rfl : x' = ψ x := ne_zero_iff2.1 h'
    exact hw x (hT x ▸ h)

theorem eqField_field_le_add (a : Network) (h0 : a.T ≠ 0) (v : a.V) (y : a.V → Plane) (hy : ∀ u, u ≠ v → y u = a.y u) :
    (a.eqFieldEq y a.wt a.field7).fn243 F ≤ a.fn243 F + dist (a.y v) (y v) * Real.log (Fintype.card (a.X v)) := by
  have h := eqGt_update_sSup_le F.toImpZeroImp h0 a.y a.wt v (y v) univ fun _ _ => mem_univ _
  rw [F.eqDist, card_univ, ← Function.eq_update_iff.2 ⟨rfl, hy⟩] at h
  change (eqGtG_nonneg F.toImpZeroImp y).sSupAbsExistsImpZero a.T a.wt + a.field7 ≤ (eqGtG_nonneg F.toImpZeroImp a.y).sSupAbsExistsImpZero a.T a.wt + a.field7 + _
  linarith

private theorem le_add12 {a b : Network} (ha : a.T ≠ 0) (hb : b.T ≠ 0) {s : ℝ}
    (h : a.ex F 1 ≤ b.ex F 1 * Real.exp (s / 1)) : a.fn243 F ≤ b.fn243 F + s := by
  rw [Network.eq_exp_div F 1 ha, Network.eq_exp_div F 1 hb, ← Real.exp_add, Real.exp_le_exp] at h
  simpa only [div_one] using h

theorem le_add_mul_log_card {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : Network) (h0 : a.T ≠ 0) (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → Plane) {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) :
    (a.eq60 v₀ c q).fn243 F ≤ a.fn243 F + Real.pi * R * Real.log (Fintype.card M) :=
  le_add12 F ((Network.aux403 a v₀ c q).ne_zero14 h0) h0 (Network.le_mul_exp_mul F a v₀ c q hR hq one_pos)

theorem eqField_smul_add_smul (a : Network) (h0 : a.T ≠ 0) (y y' : a.V → Plane) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.eqFieldEq (s • y + t • y') (s • w + t • w') (s * c + t * c')).fn243 F ≤
      s * (a.eqFieldEq y w c).fn243 F + t * (a.eqFieldEq y' w' c').fn243 F := by
  have h := (convexOn_univ_imp_plane F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  change (eqGtG_nonneg F.toImpZeroImp (s • y + t • y')).sSupAbsExistsImpZero a.T (s • w + t • w') ≤
    s * (eqGtG_nonneg F.toImpZeroImp y).sSupAbsExistsImpZero a.T w + t * (eqGtG_nonneg F.toImpZeroImp y').sSupAbsExistsImpZero a.T w' at h
  change (eqGtG_nonneg F.toImpZeroImp (s • y + t • y')).sSupAbsExistsImpZero a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((eqGtG_nonneg F.toImpZeroImp y).sSupAbsExistsImpZero a.T w + c) + t * ((eqGtG_nonneg F.toImpZeroImp y').sSupAbsExistsImpZero a.T w' + c')
  linarith

theorem eqField_eq_eqField (a : Network) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.eqFieldEq y w c = a.eqFieldEq y' w' c' := by rw [hy, hw, hc]

theorem zero_plane_add_zero (s t : ℝ) : (!₂[0, s] : Plane) + !₂[0, t] = !₂[0, s + t] := by
  ext i
  fin_cases i <;> simp

theorem smul_zero_plane_eq (s t : ℝ) : s • (!₂[0, t] : Plane) = !₂[0, s * t] := by
  ext i
  fin_cases i <;> simp

theorem zero_plane_eq_zero2 : (!₂[0, 0] : Plane) = 0 := by
  ext i
  fin_cases i <;> simp

theorem norm_zero_plane_norm_eq {s : ℝ} (hs : 0 ≤ s) : ‖(!₂[0, s] : Plane)‖ = s := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]

def eqGt24 (s : ℝ) (t u : LabelledNetwork A) : Network := eqEqEq s t u fun β α => fn126 (β = α)

theorem paired_add_mul_log (s : ℝ) (t u : LabelledNetwork A) :
    (paired s t u).fn243 F + s * Real.log (Fintype.card A) = (eqGt24 s t u).fn243 F :=
  (congrArg (· + _) (Network.eq_add5 F (eqGt24 s t u) _)).trans (neg_add_cancel_right ..)

theorem eqGt_eq_sum_eq (s : ℝ) (t u : LabelledNetwork A) (z) :
    (eqGt24 s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) :=
  sum_congr rfl fun β _ => (sum_congr rfl fun _ _ => mul_assoc ..).trans (sum_eq_mul_eq2 β _)

theorem eqEq_eq8 (ω : A) (z) : (LabelledNetwork.eqEq8 A).T ω z = fn126 (z () = ω) := (zero_eq_mul3 1).trans (mul_one _)

theorem eqEq_eq_zero2 (z) : (LabelledNetwork.eqEq8 A).fn149 z = 0 := (add_zero _).trans sum_const_zero

theorem eqEq_ne_zero3 [Nonempty A] : ∃ ω, (LabelledNetwork.eqEq8 A).T ω ≠ 0 :=
  ⟨Classical.arbitrary A, Function.ne_iff.2
    ⟨fun _ => Classical.arbitrary A, (eqEq_eq8 ..).trans_ne (ne_zero_iff2.2 rfl)⟩⟩

def eqGt17 (s : ℝ) (u : LabelledNetwork A) (ω : A) (x : ∀ v, u.X v) : ∀ v, (eqGt24 s (LabelledNetwork.eqEq8 A) u).X v := Sum.rec (fun _ => ω) x

theorem eqGt_eqEq_eqGt_eq2 (s : ℝ) (u : LabelledNetwork A) (ω x) : (eqGt24 s (LabelledNetwork.eqEq8 A) u).T (eqGt17 s u ω x) = u.T ω x :=
  (eqGt_eq_sum_eq ..).trans ((sum_congr rfl fun _ _ => congrArg (· * _) (eqEq_eq8 ..)).trans (sum_eq_mul_eq2 _ _))

theorem eqGt_eqEq_eqGt_eq (s : ℝ) (u : LabelledNetwork A) (ω x) : (eqGt24 s (LabelledNetwork.eqEq8 A) u).fn149 (eqGt17 s u ω x) = u.fn149 x :=
  (eqEq_eq_add_eq ..).trans ((congrArg (· + _) (eqEq_eq_zero2 _)).trans (zero_add _))

theorem eqGt_eqEq_ne_zero (s : ℝ) {u : LabelledNetwork A} (hu : ∃ ω, u.T ω ≠ 0) : (eqGt24 s (LabelledNetwork.eqEq8 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  exact Function.ne_iff.2 ⟨eqGt17 s u ω x, (eqGt_eqEq_eqGt_eq2 ..).trans_ne hx⟩

section fn91
variable (s : ℝ) (u : LabelledNetwork A) (m : ℕ)

def fn91 : Network := NS2.piProd fun _ : Fin m => eqGt24 s (LabelledNetwork.eqEq8 A) u

variable {m} in
def eqGtOneTheorem (ω : Fin m → A) (x : Fin m → ∀ v, u.X v) : ∀ v, (fn91 s u m).X v :=
  fun p => eqGt17 s u (ω p.1) (x p.1) p.2

theorem eqGt_eq_prod2 (ω x) : (fn91 s u m).T (eqGtOneTheorem s u ω x) = ∏ p, u.T (ω p) (x p) :=
  Fintype.prod_congr (fun p => (eqGt24 s (LabelledNetwork.eqEq8 A) u).T (eqGt17 s u (ω p) (x p))) _ fun p => eqGt_eqEq_eqGt_eq2 s u (ω p) (x p)

theorem eqGt_eq_sum (ω x) : (fn91 s u m).fn149 (eqGtOneTheorem s u ω x) = ∑ p, u.fn149 (x p) :=
  (NS2.piProd_eq_sum_eq_gt ..).trans (sum_congr rfl fun p _ => eqGt_eqEq_eqGt_eq s u (ω p) (x p))

variable {u}
theorem ne_zero49 (hu : ∃ ω, u.T ω ≠ 0) : (fn91 s u m).T ≠ 0 := NS2.piProd_ne_zero fun _ => eqGt_eqEq_ne_zero s hu

theorem eq_mul_eqGt_eqEq (hu : ∃ ω, u.T ω ≠ 0) : (fn91 s u m).fn243 F = m * (eqGt24 s (LabelledNetwork.eqEq8 A) u).fn243 F := by
  rw [fn91, NS2.piProd_eq_sum F _ fun _ => eqGt_eqEq_ne_zero s hu, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
end fn91

theorem eqGt_eqEq_eq_mul [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (eqGt24 s (LabelledNetwork.eqEq8 A) (LabelledNetwork.eqEq8 A)).fn243 F = s * Real.log (Fintype.card A) := by
  have h := paired_eqEq_eq_one (A := A) F hs 1
  rw [Network.eq_exp_div F 1 (a := paired s _ _) (eqGt_eqEq_ne_zero s eqEq_ne_zero3), div_one, Real.exp_eq_one_iff] at h
  rw [← paired_add_mul_log, h, zero_add]

end CoreLib.Networks.NSAlong2
