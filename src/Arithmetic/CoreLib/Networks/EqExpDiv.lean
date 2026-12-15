module

public import Arithmetic.CoreLib.Networks.FintypeImp

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSAddOneMul2

variable {A : Type} [Fintype A] (F : Flat)

omit [Fintype A] in
theorem rescaleBy_eq_rescaleBy_mul (e : LabelledNetwork A) (a b : ℝ) : (e.rescaleBy a).rescaleBy b = e.rescaleBy (b * a) := by
  simp only [LabelledNetwork.rescaleBy, smul_smul, mul_assoc]

omit [Fintype A] in
theorem zero_eq13 (e : LabelledNetwork A) : e.up 0 = e := by
  simp only [LabelledNetwork.up, add_zero]

omit [Fintype A] in
theorem rescaleBy_eq_rescaleBy_mul3 (e : LabelledNetwork A) (c t : ℝ) : (e.up c).rescaleBy t = (e.rescaleBy t).up (t * c) := by
  simp only [LabelledNetwork.up, LabelledNetwork.rescaleBy, mul_add]
  rfl

theorem eqEq_rescaleBy_eq_eqEq2 (t : ℝ) : (LabelledNetwork.eqEq8 A).rescaleBy t = LabelledNetwork.eqEq8 A := by
  simp only [LabelledNetwork.eqEq8, LabelledNetwork.rescaleBy, smul_zero, mul_zero]

theorem eqEq_field_eq_zero : (LabelledNetwork.eqEq8 A).field23 = 0 := by
  simp [LabelledNetwork.eqEq8, LabelledNetwork.field23]

theorem piProd_eq_gt_eq_piProd_sum {P : Type} [Fintype P] {B : P → Type} (e : ∀ p, LabelledNetwork (B p)) (c : P → ℝ) :
    (LabelledNetwork.piProd fun p => (e p).up (c p)) = (LabelledNetwork.piProd e).up (∑ p, c p) := by
  simp only [LabelledNetwork.piProd, LabelledNetwork.up, sum_add_distrib]
  rfl

theorem eqEq_ne_zero3 [Nonempty A] : ∃ ω, (LabelledNetwork.eqEq8 A).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty A›
  refine ⟨ω, fun h => ?_⟩
  have h1 : (LabelledNetwork.eqEq8 A).T ω (fun _ => ω) = 0 := congrFun h _
  simp [LabelledNetwork.eqEq8] at h1

theorem paired_eqEq_ne_zero (s : ℝ) {u : LabelledNetwork A} (hu : ∃ ω, u.T ω ≠ 0) : (paired s (LabelledNetwork.eqEq8 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  refine fun h => hx ?_
  have h1 : (paired s (LabelledNetwork.eqEq8 A) u).T (Sum.rec (fun _ => ω) x) = 0 := congrFun h _
  simp only [paired, eqEqEq, Network.up, LabelledNetwork.eqEq8, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] at h1
  rw [sum_eq_single ω (fun β _ hβ => by simp [hβ.symm]) (by simp), sum_eq_single ω
    (fun β _ hβ => by simp [hβ.symm]) (by simp)] at h1
  simpa using h1

theorem paired_mul_rescaleBy_eq (s t : ℝ) (τ u : LabelledNetwork A) : paired (t * s) (τ.rescaleBy t) (u.rescaleBy t) = (paired s τ u).rescaleBy t := by
  simp only [paired, eqEqEq, Network.up, Network.rescaleBy, Network.eqFieldEq, LabelledNetwork.rescaleBy]
  congr 1
  · funext v
    cases v with
    | inl l => ext i; fin_cases i <;> simp
    | inr l => rfl
  · funext v
    cases v <;> rfl
  · ring

theorem paired_mul_rescaleBy_eq_mul_paired (hF : F.Pred35) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (τ u : LabelledNetwork A) :
    (paired (t * s) (τ.rescaleBy t) (u.rescaleBy t)).fn243 F = t * (paired s τ u).fn243 F := by
  rw [paired_mul_rescaleBy_eq, Network.rescaleBy_eq_mul4 F hF _ ht]

theorem paired_eq_paired_add (s c : ℝ) (τ u : LabelledNetwork A) : (paired s (τ.up c) u).fn243 F = (paired s τ u).fn243 F + c := by
  rw [← Network.eq_add5]
  congr 1
  simp only [paired, eqEqEq, Network.up, LabelledNetwork.up]
  congr 1
  ring

theorem rescaleBy_mul_eq_mul (hF : F.Pred35) {t : ℝ} (ht : 0 ≤ t) (τ : LabelledNetwork A) : (τ.rescaleBy t).mul2 F = t * τ.mul2 F := by
  have h := paired_mul_rescaleBy_eq_mul_paired F hF 0 ht τ (LabelledNetwork.eqEq8 A)
  rwa [mul_zero, eqEq_rescaleBy_eq_eqEq2] at h

theorem mul_eq_mul_add3 (c : ℝ) (τ : LabelledNetwork A) : (τ.up c).mul2 F = τ.mul2 F + c := paired_eq_paired_add F 0 c τ _

theorem eq_exp_div2 {a : Network} (h : a.T ≠ 0) (G : ℝ) : a.ex F G = Real.exp (a.fn243 F / G) := by simp [Network.ex, h]

theorem paired_eqEq_eq_zero [Nonempty A] {s : ℝ} (hs : 0 ≤ s) : (paired s (LabelledNetwork.eqEq8 A) (LabelledNetwork.eqEq8 A)).fn243 F = 0 := by
  have h := paired_eqEq_eq_one (A := A) F hs 1
  rwa [eq_exp_div2 F (paired_eqEq_ne_zero s eqEq_ne_zero3), div_one, Real.exp_eq_one_iff] at h

theorem paired_le_paired_eqEq_add_mul (s : ℝ) {τ u : LabelledNetwork A} (h : (paired s τ u).T ≠ 0) (hu : ∃ ω, u.T ω ≠ 0)
    (hτ : (paired 0 τ (LabelledNetwork.eqEq8 A)).T ≠ 0) :
    (paired s τ u).fn243 F ≤ (paired s (LabelledNetwork.eqEq8 A) u).fn243 F + τ.mul2 F := by
  have cut := Network.Eq16.le276 F (paired_eqEq_mul_paired s τ u) h
  rwa [Network.mul_eq_add2 F (paired_eqEq_ne_zero s hu) (by exact hτ), Network.shift_eq3 F _ hτ] at cut

theorem eqField_smul_add_smul (a : Network) (h : a.T ≠ 0) (y y' : a.V → Plane) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (a.eqFieldEq ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).fn243 F ≤
      (1 - θ) * (a.eqFieldEq y w c).fn243 F + θ * (a.eqFieldEq y' w' c').fn243 F := by
  have key := Network.eqField_one_sub_smul F a y y' w w' c c' hθ one_pos
  rw [eq_exp_div2 F (by exact h), eq_exp_div2 F (by exact h), eq_exp_div2 F (by exact h), ← Real.exp_mul, ← Real.exp_mul,
    ← Real.exp_add, Real.exp_le_exp] at key
  simpa only [div_one, mul_comm] using key

theorem paired_one_sub_mul {τ u : LabelledNetwork A} (h : (paired 0 τ u).T ≠ 0) (s s' a a' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (paired ((1 - θ) * s + θ * s') τ (u.rescaleBy ((1 - θ) * a + θ * a'))).fn243 F ≤
      (1 - θ) * (paired s τ (u.rescaleBy a)).fn243 F + θ * (paired s' τ (u.rescaleBy a')).fn243 F := by
  refine le_of_eq_of_le ?_ (eqField_smul_add_smul F (paired 0 τ u) h (paired s τ (u.rescaleBy a)).y (paired s' τ (u.rescaleBy a')).y
    (paired s τ (u.rescaleBy a)).wt (paired s' τ (u.rescaleBy a')).wt (paired s τ (u.rescaleBy a)).field7 (paired s' τ (u.rescaleBy a')).field7 hθ)
  congr 1
  simp only [paired, eqEqEq, Network.up, Network.eqFieldEq, LabelledNetwork.rescaleBy]
  congr 1
  · funext v
    cases v with
    | inl l =>
      change _ = (1 - θ) • (τ.d l + !₂[0, s]) + θ • (τ.d l + !₂[0, s'])
      ext i
      fin_cases i <;> simp <;> ring
    | inr l =>
      change _ = (1 - θ) • a • u.d l + θ • a' • u.d l
      simp [add_smul, smul_smul]
  · funext v x
    cases v with
    | inl l =>
      change τ.wt l x = (1 - θ) * τ.wt l x + θ * τ.wt l x
      ring
    | inr l =>
      change _ * u.wt l x = (1 - θ) * (a * u.wt l x) + θ * (a' * u.wt l x)
      ring
  · ring

end CoreLib.Networks.NSAddOneMul2
