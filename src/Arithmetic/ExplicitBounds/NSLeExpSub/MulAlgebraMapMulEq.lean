import Arithmetic.ExplicitBounds.NSLeExpSub.EqSubToNat
import Arithmetic.ExplicitBounds.NSLeExpSub.OneExistsDerivationLeOne

section

noncomputable section

open NS287.V IntermediateField
open scoped WithZero

namespace ExplicitBounds2.NSLeExpSub

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

omit [IsAlgClosed k] [Struct69 k F] in
private theorem one_le_one7 (P : fn3 k F) : P.1 P.u ≤ 1 := by
  rw [P.one_eq_exp_sub_one_and_eq.1]
  exact WithZero.exp_le_one_iff.2 (by norm_num)

omit [IsAlgClosed k] [Struct69 k F] in
private theorem algebraMap_eq2 (P : fn3 k F) (a : k) : P.ev (algebraMap k F a) = a :=
  P.eq233 (by simp)

omit [IsAlgClosed k] [Struct69 k F] in
private theorem one_div_le_one2 (P : fn3 k F) {y : F} (hy : P.1 y < 1) :
    P.1 (y / P.u) ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hu := P.one_eq_exp_sub_one_and_eq
  have hpos := (P.zero_lt_lt hy0).2 hy
  rw [← P.zero_le_le, div_eq_mul_inv, ← zpow_neg_one,
    P.mul_eq_add3 hy0 (zpow_ne_zero _ hu.2.2), P.pow_eq_mul2, hu.2.1]
  omega

private theorem one_absZero_le_one (P : fn3 k F) {r : F} (hr : P.1 r ≤ 1) (n : ℕ) :
    P.1 (absZeroEq11 P r n) ≤ 1 := by
  induction n with
  | zero => exact hr
  | succ n ih => exact one_div_le_one2 P (P.one_sub_algebraMap_lt_one ih)

omit [IsAlgClosed k] [Struct69 k F] in
private theorem absZero_add_eq_absZero (P : fn3 k F) (g : F) (a b : ℕ) :
    absZeroEq11 P g (a + b) = absZeroEq11 P (absZeroEq11 P g a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [absZeroEq11, ih]

omit [IsAlgClosed k] [Struct69 k F] in
private theorem absZero_zero_eq_zero (P : fn3 k F) (n : ℕ) : absZeroEq11 P 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (absZeroEq11 P 0 n - _) / P.u = 0
    rw [ih, show (0 : F) = algebraMap k F 0 from (map_zero _).symm, algebraMap_eq2]
    simp

private theorem absZero_mul_add_one (P : fn3 k F) {r : F} (hr : P.1 r ≤ 1) (n : ℕ) :
    absZeroEq11 P (r * P.u) (n + 1) = absZeroEq11 P r n := by
  have hu := P.one_eq_exp_sub_one_and_eq
  have hlt : P.1 (r * P.u) < 1 := by
    rw [map_mul, hu.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hr) (WithZero.exp_lt_one_iff.2 (by norm_num))
  have h1 : absZeroEq11 P (r * P.u) 1 = r := by
    change (r * P.u - algebraMap k F (P.ev (r * P.u))) / P.u = r
    rw [(P.eq_zero_iff_one hlt.le).2 hlt, map_zero, sub_zero, mul_div_cancel_right₀ _ hu.2.2]
  rw [add_comm, absZero_add_eq_absZero, h1]

private theorem absZero_add_eq_absZero_add_absZero (P : fn3 k F) {a b : F} (ha : P.1 a ≤ 1) (hb : P.1 b ≤ 1)
    (n : ℕ) : absZeroEq11 P (a + b) n = absZeroEq11 P a n + absZeroEq11 P b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (absZeroEq11 P (a + b) n - _) / P.u =
      (absZeroEq11 P a n - _) / P.u + (absZeroEq11 P b n - _) / P.u
    rw [ih, P.add_eq_add10 (one_absZero_le_one P ha n) (one_absZero_le_one P hb n),
      map_add]
    ring

private theorem absZero_algebraMap_mul_eq (P : fn3 k F) (c : k) {a : F} (ha : P.1 a ≤ 1) (n : ℕ) :
    absZeroEq11 P (algebraMap k F c * a) n = algebraMap k F c * absZeroEq11 P a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (absZeroEq11 P (algebraMap k F c * a) n - _) / P.u =
      algebraMap k F c * ((absZeroEq11 P a n - _) / P.u)
    rw [ih, P.mul_eq_mul3 (one_algebraMap_le_one2 P c) (one_absZero_le_one P ha n), algebraMap_eq2,
      map_mul]
    ring

private theorem absZero_mul_pow_add (P : fn3 k F) {g : F} {N : ℕ}
    (hg : P.1 (g * P.u ^ (N + 1)) ≤ 1) (j : ℕ) :
    absZeroEq11 P (g * P.u ^ (N + j + 1)) (N + j) = absZeroEq11 P (g * P.u ^ (N + 1)) N := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hreg : P.1 (g * P.u ^ (N + j + 1)) ≤ 1 := by
      rw [show N + j + 1 = N + 1 + j by omega, pow_add, ← mul_assoc, map_mul, map_pow]
      exact mul_le_one' hg (pow_le_one' (one_le_one7 P) j)
    rw [show g * P.u ^ (N + (j + 1) + 1) = g * P.u ^ (N + j + 1) * P.u by ring,
      show N + (j + 1) = N + j + 1 by omega, absZero_mul_add_one P hreg, ih]

omit [IsAlgClosed k] [Struct69 k F] in
private theorem one_mul_pow_sub (P : fn3 k F) (g : F) :
    P.1 (g * P.u ^ ((-P.fn66 g).toNat + 1)) ≤ 1 := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hu := P.one_eq_exp_sub_one_and_eq
  rw [← P.zero_le_le, P.mul_eq_add3 hg (pow_ne_zero _ hu.2.2), ← zpow_natCast, P.pow_eq_mul2,
    hu.2.1]
  omega

private theorem eqSub_eq_absZero_mul (P : fn3 k F) {g : F} {M : ℕ}
    (hM : P.1 (g * P.u ^ (M + 1)) ≤ 1) :
    eqSubToNat P g = P.ev (absZeroEq11 P (g * P.u ^ (M + 1)) M) := by
  have h0 := one_mul_pow_sub P g
  change P.ev (absZeroEq11 P (g * P.u ^ ((-P.fn66 g).toNat + 1)) ((-P.fn66 g).toNat + 1 - 1)) = _
  rw [Nat.add_sub_cancel]
  rcases le_total M (-P.fn66 g).toNat with h | h
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, absZero_mul_pow_add P hM j]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, absZero_mul_pow_add P h0 j]

private theorem eqSub_eq_zero (P : fn3 k F) {g : F} (hg : P.1 g ≤ 1) :
    eqSubToNat P g = 0 := by
  have hu := P.one_eq_exp_sub_one_and_eq
  have hlt : P.1 (g * P.u ^ (0 + 1)) < 1 := by
    rw [zero_add, pow_one, map_mul, hu.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hg) (WithZero.exp_lt_one_iff.2 (by norm_num))
  rw [eqSub_eq_absZero_mul P hlt.le]
  exact (P.eq_zero_iff_one hlt.le).2 hlt

theorem mul_add_eq_mul3 {x : F} (_hx : TranscendentalAndIsSeparable k x) (P : fn3 k F) (h h' : F) :
    mul3 k x P (h + h') = mul3 k x P h + mul3 k x P h' := by
  set D := existsDerivationEq k P.u x
  set M := max (-P.fn66 (h * D)).toNat (-P.fn66 (h' * D)).toNat
  have h1 : P.1 (h * D * P.u ^ (M + 1)) ≤ 1 := by
    have := one_mul_pow_sub P (h * D)
    rw [show M + 1 = (-P.fn66 (h * D)).toNat + 1 + (M - (-P.fn66 (h * D)).toNat) by omega,
      pow_add, ← mul_assoc, map_mul, map_pow]
    exact mul_le_one' this (pow_le_one' (one_le_one7 P) _)
  have h2 : P.1 (h' * D * P.u ^ (M + 1)) ≤ 1 := by
    have := one_mul_pow_sub P (h' * D)
    rw [show M + 1 = (-P.fn66 (h' * D)).toNat + 1 + (M - (-P.fn66 (h' * D)).toNat) by omega,
      pow_add, ← mul_assoc, map_mul, map_pow]
    exact mul_le_one' this (pow_le_one' (one_le_one7 P) _)
  have e : (h + h') * D * P.u ^ (M + 1) = h * D * P.u ^ (M + 1) + h' * D * P.u ^ (M + 1) := by
    ring
  have h3 : P.1 ((h + h') * D * P.u ^ (M + 1)) ≤ 1 := by
    rw [e]
    exact P.1.map_add_le h1 h2
  change eqSubToNat P ((h + h') * D) = eqSubToNat P (h * D) + eqSubToNat P (h' * D)
  rw [eqSub_eq_absZero_mul P h1, eqSub_eq_absZero_mul P h2, eqSub_eq_absZero_mul P h3, e,
    absZero_add_eq_absZero_add_absZero P h1 h2, P.add_eq_add10 (one_absZero_le_one P h1 M)
      (one_absZero_le_one P h2 M)]

theorem mul_algebraMap_mul_eq {x : F} (_hx : TranscendentalAndIsSeparable k x) (P : fn3 k F) (a : k) (h : F) :
    mul3 k x P (algebraMap k F a * h) = a * mul3 k x P h := by
  set D := existsDerivationEq k P.u x
  set M := (-P.fn66 (h * D)).toNat
  have h1 : P.1 (h * D * P.u ^ (M + 1)) ≤ 1 := one_mul_pow_sub P (h * D)
  have e : algebraMap k F a * h * D * P.u ^ (M + 1) =
      algebraMap k F a * (h * D * P.u ^ (M + 1)) := by ring
  have h2 : P.1 (algebraMap k F a * h * D * P.u ^ (M + 1)) ≤ 1 := by
    rw [e, map_mul]
    exact mul_le_one' (one_algebraMap_le_one2 P a) h1
  change eqSubToNat P (algebraMap k F a * h * D) = a * eqSubToNat P (h * D)
  rw [eqSub_eq_absZero_mul P h1, eqSub_eq_absZero_mul P h2, e, absZero_algebraMap_mul_eq P a h1,
    P.mul_eq_mul3 (one_algebraMap_le_one2 P a) (one_absZero_le_one P h1 M), algebraMap_eq2]

theorem mul_eq_zero13 {x : F} (_hx : TranscendentalAndIsSeparable k x) (P : fn3 k F) {h : F}
    (hh : P.1 (h * existsDerivationEq k P.u x) ≤ 1) : mul3 k x P h = 0 := by
  exact eqSub_eq_zero P hh

theorem mul_pow_eq_sub_one_zero (P : fn3 k F) (n : ℤ) :
    mul3 k P.u P (P.u ^ n) = if n = -1 then 1 else 0 := by
  have hu := P.one_eq_exp_sub_one_and_eq
  change eqSubToNat P (P.u ^ n * existsDerivationEq k P.u P.u) = _
  rw [existsDerivation_eq_one (transcendentalAnd2 P), mul_one]
  rcases le_or_gt 0 n with hn | hn
  · have h6 : n ≠ -1 := by omega
    simp only [h6, ↓reduceIte]
    apply eqSub_eq_zero
    rw [← P.zero_le_le, P.pow_eq_mul2,  hu.2.1]
    omega
  rcases eq_or_lt_of_le (show n ≤ -1 by omega) with rfl | hn'
  · have e : P.u ^ (-1 : ℤ) * P.u ^ (0 + 1) = 1 := by
      rw [zero_add, pow_one, zpow_neg_one, inv_mul_cancel₀ hu.2.2]
    simp only [↓reduceIte]
    rw [eqSub_eq_absZero_mul (M := 0) P (by rw [e, map_one]), e]
    change P.ev 1 = 1
    rw [← map_one (algebraMap k F), algebraMap_eq2]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m : ℤ) + 2) := ⟨(-n - 2).toNat, by omega⟩
  have e : P.u ^ (-((m : ℤ) + 2)) * P.u ^ (m + 1 + 1) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hu.2.2]
    push_cast
    rw [show -((m : ℤ) + 2) + (m + 1 + 1) = 0 by ring, zpow_zero]
  have h6 : -((m : ℤ) + 2) ≠ -1 := by omega
  simp only [h6, ↓reduceIte]
  rw [eqSub_eq_absZero_mul (M := m + 1) P (by rw [e, map_one]), e, add_comm m 1,
    absZero_add_eq_absZero]
  have h1 : absZeroEq11 P (1 : F) 1 = 0 := by
    change ((1 : F) - algebraMap k F (P.ev 1)) / P.u = 0
    rw [← map_one (algebraMap k F), algebraMap_eq2, sub_self, zero_div]
  rw [h1, absZero_zero_eq_zero, ← map_zero (algebraMap k F), algebraMap_eq2]

end ExplicitBounds2.NSLeExpSub
