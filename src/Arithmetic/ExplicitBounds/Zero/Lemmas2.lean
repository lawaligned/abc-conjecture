import Arithmetic.ExplicitBounds.Zero.HeightResidueShort

section

namespace ExplicitBounds2.NS393.Zero4

private lemma mul_add_le_pow2 (n : ℕ) : 2 * (n + 7) ≤ 2 ^ (n + 6) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 6 = n + 6 + 1 by omega, pow_succ]
    have : 1 ≤ 2 ^ (n + 6) := Nat.one_le_two_pow
    omega

private lemma mul_le_pow4 {c E : ℕ} (hc : 2 ≤ c) (hE : 7 ≤ E) : 2 * c * E ≤ c ^ E := by
  obtain ⟨n, rfl⟩ : ∃ n, E = n + 7 := ⟨E - 7, by omega⟩
  have h1 : 2 ^ (n + 6) ≤ c ^ (n + 6) := Nat.pow_le_pow_left hc _
  have h2 := mul_add_le_pow2 n
  calc 2 * c * (n + 7) = c * (2 * (n + 7)) := by ring
    _ ≤ c * c ^ (n + 6) := Nat.mul_le_mul_left _ (h2.trans h1)
    _ = c ^ (n + 7) := by ring

private lemma pow_mul_pow_le {y c m E : ℕ} (hy : 2 ≤ y) (hc : 2 ≤ c) (hm : m ≤ c) (hE : 7 ≤ E) :
    (y ^ m * c) ^ E ≤ y ^ c ^ E := by
  have hy1 : 1 ≤ y := by omega
  have h6 : c ≤ y ^ c := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hy c)
  calc (y ^ m * c) ^ E = y ^ (m * E) * c ^ E := by rw [mul_pow, pow_mul]
    _ ≤ y ^ (c * E) * (y ^ c) ^ E :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hy1 (Nat.mul_le_mul_right _ hm))
          (Nat.pow_le_pow_left h6 E)
    _ = y ^ (2 * c * E) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ y ^ c ^ E := Nat.pow_le_pow_right hy1 (mul_le_pow4 hc hE)

private lemma monotone_addPow (a : ℕ) : Monotone (addPowAdd a) := fun _ _ h =>
  Nat.pow_le_pow_left (by omega) _

private lemma le_add_pow (a : ℕ) : 7 ≤ (a + 10) ^ 2 :=
  (by norm_num : 7 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)

private lemma one_le_addPow_pow (a i b : ℕ) : 1 ≤ (addPowAdd a)^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact Nat.one_le_pow _ _ (by omega)

private lemma addPow_add_le_add (a b Q : ℕ) : addPowAdd a (b + Q) ≤ (Q + 2) ^ addPowAdd a b := by
  unfold addPowAdd
  have hle : a + (b + Q) + 2 ≤ (Q + 2) ^ 1 * (a + b + 2) := by rw [pow_one]; nlinarith
  exact (Nat.pow_le_pow_left hle _).trans
    (pow_mul_pow_le (by omega) (by omega) (by omega) (le_add_pow a))

private lemma addPow_le_pow_addPow (a : ℕ) {x y M : ℕ} (hy : 2 ≤ y) (hM : 1 ≤ M) (hx : x ≤ y ^ M) :
    addPowAdd a x ≤ y ^ addPowAdd a M := by
  have h6 : 2 ≤ y ^ M := hy.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ y) hM)
  have hle : a + y ^ M + 2 ≤ y ^ M * (a + M + 2) := by nlinarith
  calc addPowAdd a x ≤ addPowAdd a (y ^ M) := monotone_addPow a hx
    _ = (a + y ^ M + 2) ^ (a + 10) ^ 2 := rfl
    _ ≤ (y ^ M * (a + M + 2)) ^ (a + 10) ^ 2 := Nat.pow_le_pow_left hle _
    _ ≤ y ^ addPowAdd a M := pow_mul_pow_le hy (by omega) (by omega) (le_add_pow a)

theorem powAdd : PowAddOne := by
  intro a i b Q
  induction i with
  | zero => simpa using addPow_add_le_add a b Q
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (addPowAdd a) (i + 1) b]
    exact addPow_le_pow_addPow a (by omega) (one_le_addPow_pow a i b) ih

end ExplicitBounds2.NS393.Zero4
