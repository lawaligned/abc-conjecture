module

public import Arithmetic.CoreLib.DegreeFn.SubSumTrivEq
public import Arithmetic.CoreLib.NSAbsFinEq.IntegralInAux

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq.NSEq21
open MetricCone

variable {A : GlobalSystem} (d : DegreeFn A) {y z : A.M.F}

theorem rangeStep_and_integralIn_mul (h6 : A.RangeStepFinite y) {r : ℝ} (hy : y.Eq5 r) (t : ℝ≥0) :
    ∃ y', A.RangeStepFinite y' ∧ ProjLine.IntegralIn y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ d.D y' ≤ t * d.D y ∧ dist y' (t • y) ≤ 2 := by
  obtain ⟨θ, hθ, hD⟩ := d.aux265 (h6.smul t) one_pos
  refine ⟨((t • y).aux26 1 θ one_pos).aux30 (-θ), ((h6.smul t).aux26 θ one_pos).aux30 _,
    NSAbsDivLam.integralIn_aux_one_one_pos (hy.smul t) hθ, ?_, ?_⟩
  · rw [NSAbsDivLam.aux_eq9, ← d.smul_eq_mul2 t 0 y, RFiltration.aux_zero_eq2]
    exact hD
  · have shift := RFiltration.dist_aux_eq_abs (NSAbsDivLam.totalOf_eq_one A) ((t • y).aux26 1 θ one_pos) (-θ)
    have round := RFiltration.dist_aux_le_mul_sqrt_totalOf (θ := θ) one_pos (t • y)
    rw [NSAbsDivLam.totalOf_eq_one, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).aux26 1 θ one_pos).aux30 (-θ)) ((t • y).aux26 1 θ one_pos) (t • y), hθ.2]

theorem add_sum_mem_along {C : ℝ} (hA : d.Struct65 C) {r : ℕ} (hr : 1 ≤ r) (h6 : A.RangeStepFinite y) (r3 : A.RangeStepFinite z)
    (hy : ProjLine.IntegralIn y r) (hz : ProjLine.IntegralIn z r) (T : Finset Nat.Primes) :
    d.D (y ⊞₂ z) + ∑ P ∈ T, A.along P y z * Real.log P ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have my := stepEq_one_iff_integralIn.2 hy
  have impPolynomialMvPolynomial2 := stepEq_one_iff_integralIn.2 hz
  have box := hA.box y z 1 r one_pos hr' h6 r3 my impPolynomialMvPolynomial2
  have part := (d.summable_primes_eq_gt_log_mul_along one_pos h6 r3 my impPolynomialMvPolynomial2).sum_le_tsum T fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (GlobalSystem.zero_le_along ℓ y z)
  have log : Real.log (2 * r) ≤ 2 * r := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have mul_mul_add := mul_le_mul_of_nonneg_left log (mul_nonneg hA.nonneg (by linarith : (0 : ℝ) ≤ r))
  simp only [DegreeFn.addSubSum, div_one] at box
  simp only [mul_comm (A.along _ y z)]
  linarith

variable {ι : Type} (y : ι → A.M.F)

structure Eq4 (C : ℝ) (ρ : ℕ) (s : Finset ι) (Y : A.M.F) (err : Nat.Primes → ℝ) : Prop where
  fin : A.RangeStepFinite Y
  mean : Y.average = ∑ l ∈ s, (y l).average
  zeroLeErr : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes,
    d.D Y + ∑ P ∈ T, err P * Real.log P ≤ ∑ l ∈ s, d.D (y l) + s.card * (2 * C * (ρ : ℝ) ^ 2)
  red : ∀ (P : Nat.Primes) {W : Type} [AddCommMonoid W] (f : W → (A.res P).M.F) (a : ι → W), f 0 = 0 →
    (∀ u v, f (u + v) = f u ⊞₂ f v) →
    dist (A.pushforwardEqRes P Y) (f (∑ l ∈ s, a l)) ≤ ∑ l ∈ s, dist (A.pushforwardEqRes P (y l)) (f (a l)) + s.card * √(8 * ρ * err P)

theorem integralIn_card_mul_and {C : ℝ} (hA : d.Struct65 C) {r ρ : ℕ} (hρ : 1 ≤ ρ) (fin : ∀ l, A.RangeStepFinite (y l))
    (fn225 : ∀ l, ProjLine.IntegralIn (y l) r) (s : Finset ι) (hs : s.card * r ≤ ρ) :
    ∃ Y err, ProjLine.IntegralIn Y (s.card * r) ∧ Eq4 d y C ρ s Y err := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨0, 0, ProjLine.IntegralIn.trivObj.aux217 (Nat.zero_le _), .trivObj, by simp [RFiltration.zero_average_eq_zero], fun _ => le_rfl,
      fun T => by simp [d.zero_eq8], fun P W _ f a f₀ _ => ?_⟩
    have : A.pushforwardEqRes P 0 = 0 := by simpa using GlobalSystem.pushforwardEq_smul_eq_smul P 0 (0 : A.M.F)
    simp [this, f₀]
  | cons l s hl ih =>
    rw [Finset.card_cons, add_one_mul] at hs
    obtain ⟨Y, err, x2, h⟩ := ih (by omega)
    have i1 : ProjLine.IntegralIn (y l) ρ := (fn225 l).aux217 (by omega)
    have i2 : ProjLine.IntegralIn Y ρ := x2.aux217 (by omega)
    have col := fun P => GlobalSystem.zero_le_along P (y l) Y
    refine ⟨y l ⊞₂ Y, fun P => A.along P (y l) Y + err P, ((fn225 l).integralIn_add x2).aux217 ?_, (fin l).box h.fin, ?_,
      fun P => add_nonneg (col P) (h.zeroLeErr P), fun T => ?_, fun P W _ f a f₀ add => ?_⟩
    · rw [Finset.card_cons, add_one_mul, add_comm]
    · rw [RFiltration.average_eq_average_add_average, h.mean, Finset.sum_cons]
    · have step := add_sum_mem_along d hA hρ (fin l) h.fin i1 i2 T
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one]
      linarith [h.height T]
    · have step := (d.dist_pushforwardEq_pow_le one_pos (fin l) h.fin (stepEq_one_iff_integralIn.2 i1) (stepEq_one_iff_integralIn.2 i2) P).1
      have mono : ∀ {e : ℝ}, e ≤ A.along P (y l) Y + err P → √(8 * ρ * e) ≤ √(8 * ρ * (A.along P (y l) Y + err P)) :=
        fun he => Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he (by positivity))
      have new := (Real.le_sqrt_of_sq_le step).trans (mono (le_add_of_nonneg_right (h.zeroLeErr P)))
      have eq23 := mul_le_mul_of_nonneg_left (mono (le_add_of_nonneg_left (col P))) (Nat.cast_nonneg (α := ℝ) s.card)
      have both := dist_dist2 (A.pushforwardEqRes P (y l)) (A.pushforwardEqRes P Y) (f (a l)) (f (∑ l ∈ s, a l))
      have fn103 := dist_triangle (A.pushforwardEqRes P (y l ⊞₂ Y)) (A.pushforwardEqRes P (y l) ⊞₂ A.pushforwardEqRes P Y) (f (a l) ⊞₂ f (∑ l ∈ s, a l))
      simp only [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, add]
      linarith [h.red P f a f₀ add]

end CoreLib.NSAbsFinEq.NSEq21
