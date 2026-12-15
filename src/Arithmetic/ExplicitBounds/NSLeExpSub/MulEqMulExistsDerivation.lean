import Arithmetic.ExplicitBounds.NSLeExpSub.MulAlgebraMapMulEq

section

noncomputable section

open NS287.V IntermediateField
open scoped WithZero

namespace ExplicitBounds2.NSLeExpSub

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

theorem mul_eq_mul_existsDerivation2 {x t : F} (hx : TranscendentalAndIsSeparable k x) (_ht : TranscendentalAndIsSeparable k t) (P : fn3 k F)
    (h : F) : mul3 k t P h = mul3 k x P (h * existsDerivationEq k x t) := by
  unfold mul3
  rw [existsDerivation_eq_existsDerivation_mul (transcendentalAnd2 P) hx t]
  congr 1
  ring

private theorem mul_eq_mul_existsDerivation {x : F} (hx : TranscendentalAndIsSeparable k x) (P : fn3 k F) (h : F) :
    mul3 k x P h = mul3 k P.u P (h * existsDerivationEq k P.u x) :=
  mul_eq_mul_existsDerivation2 (transcendentalAnd2 P) hx P h

private theorem mul_eq_zero11 (P : fn3 k F) {g : F} (hg : P.1 g ≤ 1) :
    mul3 k P.u P g = 0 :=
  mul_eq_zero13 (transcendentalAnd2 P) P (by
    rw [existsDerivation_eq_one (transcendentalAnd2 P), mul_one]
    exact hg)

private theorem mul_algebraMap_mul_pow (P : fn3 k F) (a : k) {n : ℤ} (hn : n ≠ -1) :
    mul3 k P.u P (algebraMap k F a * P.u ^ n) = 0 := by
  rw [mul_algebraMap_mul_eq (transcendentalAnd2 P), mul_pow_eq_sub_one_zero]
  simp [hn]

private theorem mul_existsDerivation_eq_zero (P : fn3 k F) (n : ℕ) :
    ∀ f : F, P.1 (f * P.u ^ n) ≤ 1 → mul3 k P.u P (existsDerivationEq k P.u f) = 0 := by
  have hsep := transcendentalAnd2 P
  have hu0 : P.u ≠ 0 := P.one_eq_exp_sub_one_and_eq.2.2
  induction n with
  | zero =>
    intro f hf
    rw [pow_zero, mul_one] at hf
    exact mul_eq_zero11 P (one_existsDerivation_le_one P hf)
  | succ n ih =>
    intro f hf
    set a := P.ev (f * P.u ^ (n + 1)) with ha
    set g := f - algebraMap k F a * P.u ^ (-((n : ℤ) + 1)) with hg
    have h6 : P.u ^ (-((n : ℤ) + 1)) * (P.u ^ n * P.u) = 1 := by
      rw [← pow_succ, zpow_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hu0)]
    have hgu : g * P.u ^ n * P.u = f * P.u ^ (n + 1) - algebraMap k F a := by
      calc g * P.u ^ n * P.u
          = f * (P.u ^ n * P.u) -
              algebraMap k F a * (P.u ^ (-((n : ℤ) + 1)) * (P.u ^ n * P.u)) := by
            rw [hg]
            ring
        _ = f * P.u ^ (n + 1) - algebraMap k F a := by rw [h6, ← pow_succ, mul_one]
    have hreg : P.1 (g * P.u ^ n) ≤ 1 := by
      rcases eq_or_ne (g * P.u ^ n) 0 with h0 | h0
      · rw [h0, map_zero]
        exact zero_le
      · have hlt : P.1 (g * P.u ^ n * P.u) < 1 := by
          rw [hgu]
          exact P.one_sub_algebraMap_lt_one hf
        rw [← P.zero_lt_lt (mul_ne_zero h0 hu0), P.mul_eq_add3 h0 hu0, P.one_eq_exp_sub_one_and_eq.2.1] at hlt
        exact (P.zero_le_le _).1 (by omega)
    have hfg : f = g + algebraMap k F a * P.u ^ (-((n : ℤ) + 1)) := by
      rw [hg, sub_add_cancel]
    have hd : existsDerivationEq k P.u (algebraMap k F a * P.u ^ (-((n : ℤ) + 1))) =
        algebraMap k F (a * ((-((n : ℤ) + 1) : ℤ) : k)) * P.u ^ (-((n : ℤ) + 1) - 1) := by
      rw [← Algebra.smul_def, Derivation.map_smul, Derivation.leibniz_zpow, existsDerivation_eq_one hsep,
        smul_eq_mul, mul_one, zsmul_eq_mul, Algebra.smul_def, map_mul, map_intCast]
      ring
    rw [hfg, map_add, mul_add_eq_mul3 hsep, ih g hreg, hd,
      mul_algebraMap_mul_pow P _ (by omega), add_zero]

private theorem mul_existsDerivation_eq_zero2 (P : fn3 k F) (f : F) :
    mul3 k P.u P (existsDerivationEq k P.u f) = 0 := by
  refine mul_existsDerivation_eq_zero P (-P.fn66 f).toNat f ?_
  rcases eq_or_ne f 0 with rfl | hf
  · rw [zero_mul, map_zero]
    exact zero_le
  · rw [← P.zero_le_le, P.mul_eq_add3 hf (pow_ne_zero _ P.one_eq_exp_sub_one_and_eq.2.2), ← zpow_natCast, P.pow_eq_mul2,
      P.one_eq_exp_sub_one_and_eq.2.1]
    omega

theorem mul_existsDerivation_div_eq {x : F} (hx : TranscendentalAndIsSeparable k x) (P : fn3 k F) {f : F} (hf : f ≠ 0) :
    mul3 k x P (existsDerivationEq k x f / f) = (P.fn66 f : k) := by
  have hsep := transcendentalAnd2 P
  have hu0 : P.u ≠ 0 := P.one_eq_exp_sub_one_and_eq.2.2
  set m := P.fn66 f with hm
  set w := f * P.u ^ (-m) with hw
  have hw0 : w ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hu0)
  have hwv : P.1 w = 1 := by
    rw [P.one_eq10 hw0, hw, P.mul_eq_add3 hf (zpow_ne_zero _ hu0), P.pow_eq_mul2, P.one_eq_exp_sub_one_and_eq.2.1]
    simp [hm]
  have hfw : f = P.u ^ m * w := by
    rw [hw, ← mul_assoc, mul_comm (P.u ^ m), mul_assoc, ← zpow_add₀ hu0, add_neg_cancel,
      zpow_zero, mul_one]
  have h6 : existsDerivationEq k P.u f / f =
      existsDerivationEq k P.u w / w + algebraMap k F (m : k) * P.u ^ (-1 : ℤ) := by
    rw [hfw, Derivation.leibniz, Derivation.leibniz_zpow, existsDerivation_eq_one hsep, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_one, zsmul_eq_mul, map_intCast, zpow_sub_one₀ hu0,
      zpow_neg_one]
    field_simp
  rw [mul_eq_mul_existsDerivation hx, ← mul_div_right_comm, mul_comm,
    ← existsDerivation_eq_existsDerivation_mul hsep hx f, h6, mul_add_eq_mul3 hsep, mul_algebraMap_mul_eq hsep, mul_pow_eq_sub_one_zero,
    mul_eq_zero11 P ?_]
  · simp
  · rw [map_div₀, hwv, div_one]
    exact one_existsDerivation_le_one P hwv.le

theorem mul_existsDerivation_eq_zero3 {x : F} (hx : TranscendentalAndIsSeparable k x) (P : fn3 k F) (f : F) :
    mul3 k x P (existsDerivationEq k x f) = 0 := by
  rw [mul_eq_mul_existsDerivation hx, mul_comm, ← existsDerivation_eq_existsDerivation_mul (transcendentalAnd2 P) hx f]
  exact mul_existsDerivation_eq_zero2 P f

end ExplicitBounds2.NSLeExpSub
