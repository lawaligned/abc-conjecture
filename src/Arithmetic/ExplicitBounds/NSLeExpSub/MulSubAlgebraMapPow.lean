import Arithmetic.ExplicitBounds.NSLeExpSub.MulEqMulExistsDerivation
import Arithmetic.ExplicitBounds.NSLeExpSub.AddExistsDerivationDivLe

section

noncomputable section

open NS287.V IntermediateField
open scoped WithZero

namespace ExplicitBounds2.NSLeExpSub

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

variable {x : F} (hx : TranscendentalAndIsSeparable k x)
include hx

private theorem mul_pow_eq_sub {y : F} (hy : y ≠ 0) (hd : existsDerivationEq k x y = 1)
    (b : fn3 k F)
    (n : ℤ) : mul3 k x b (y ^ n) = if n = -1 then ((b.fn66 y : ℤ) : k) else 0 := by
  have t3 : TranscendentalAndIsSeparable k y := (transcendentalAnd_iff_existsDerivation_ne hx).2 (by rw [hd]; exact one_ne_zero)
  suffices key : ∀ N : ℕ, ∀ n : ℤ, (n + 1).natAbs = N →
      mul3 k x b (y ^ n) = if n = -1 then ((b.fn66 y : ℤ) : k) else 0 from key _ n rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n hN
  by_cases hn : n = -1
  · subst hn
    simp only [↓reduceIte]
    rw [zpow_neg_one, ← mul_existsDerivation_div_eq hx b hy, hd, one_div]
  simp only [hn, ↓reduceIte]
  by_cases hk : ((n + 1 : ℤ) : k) = 0
  · have h6 : n + 1 ≠ 0 := fun h => hn (by omega)
    set p := ringChar k with x2
    have hdvd : (p : ℤ) ∣ n + 1 := (CharP.intCast_eq_zero_iff k p _).1 hk
    have hp0 : p ≠ 0 := by
      rintro h0
      rw [h0, Nat.cast_zero, zero_dvd_iff] at hdvd
      exact h6 hdvd
    have hp : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right hp0
    have : Fact p.Prime := ⟨hp⟩
    have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
    obtain ⟨q, hq⟩ := hdvd
    have h8 : q ≠ 0 := by rintro rfl; exact h6 (by simpa using hq)
    have hsplit : y ^ n = (y ^ (q - 1)) ^ p * y ^ (p - 1) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_add₀ hy]
      congr 1
      push_cast [Nat.cast_sub hp.one_le]
      linear_combination hq
    have h9 : subOneSub_lt p x (y ^ n) = subOneSub_lt p y (y ^ n) := by
      have := subOne_mul_existsDerivation_eq p hx t3 (y ^ n)
      rwa [hd, mul_one, mul_one] at this
    have h10 : subOneSub_lt p x (y ^ n) = y ^ (q - 1) := by
      rw [h9, hsplit, subOne_pow_mul_eq p t3, subOne_pow_sub_one p t3, mul_one]
    have hlt : (q - 1 + 1).natAbs < N := by
      rw [sub_add_cancel, ← hN, hq, Int.natAbs_mul, Int.natAbs_natCast]
      have : 0 < q.natAbs := Int.natAbs_pos.2 h8
      nlinarith [hp.two_le]
    have h11 : q - 1 ≠ -1 := fun h => h8 (by omega)
    rw [← mul_subOne_pow_eq_mul p hx b, h10, ih _ hlt (q - 1) rfl]
    simp only [h11, ↓reduceIte]
    exact zero_pow hp.ne_zero
  · have hD : existsDerivationEq k x (y ^ (n + 1)) = ((n + 1 : ℤ) : F) * y ^ n := by
      rw [Derivation.leibniz_zpow, hd, add_sub_cancel_right, smul_eq_mul, mul_one, zsmul_eq_mul]
    have h14 : y ^ n = algebraMap k F ((n + 1 : ℤ) : k)⁻¹ * existsDerivationEq k x (y ^ (n + 1)) := by
      rw [hD, ← mul_assoc, ← map_intCast (algebraMap k F), ← map_mul, inv_mul_cancel₀ hk, map_one,
        one_mul]
    rw [h14, mul_algebraMap_mul_eq hx, mul_existsDerivation_eq_zero3 hx, mul_zero]

theorem mul_sub_algebraMap_pow (c : k) (n : ℕ) (b : fn3 k F) (hb : 0 < b.fn66 (x - algebraMap k F c)) :
    mul3 k x b (((x - algebraMap k F c) ^ n)⁻¹) =
      if n = 1 then ((b.fn66 (x - algebraMap k F c) : ℤ) : k) else 0 := by
  have hy : x - algebraMap k F c ≠ 0 := by
    intro h0
    rw [h0] at hb
    simp [fn3.fn66] at hb
  have hd : existsDerivationEq k x (x - algebraMap k F c) = 1 := by
    rw [map_sub, existsDerivation_eq_one hx, Derivation.map_algebraMap, sub_zero]
  rw [← zpow_natCast, ← zpow_neg, mul_pow_eq_sub hx hy hd]
  simp only [neg_inj, Nat.cast_eq_one]

theorem mul_pow_eq_sub2 (n : ℤ) (b : fn3 k F) (hb : b.fn66 x < 0) :
    mul3 k x b (x ^ n) = if n = -1 then ((b.fn66 x : ℤ) : k) else 0 := by
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hb
    simp [fn3.fn66] at hb
  exact mul_pow_eq_sub hx hx0 (existsDerivation_eq_one hx) b n

end ExplicitBounds2.NSLeExpSub
