import Arithmetic.ExplicitBounds.Curves.AevalOneDefEqMap

noncomputable section

namespace ExplicitBounds2.Curves

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (d4 : Derivation K B B)

private theorem mul_eq_mul_add_mul (a b : B) : d4 (a * b) = a * d4 b + b * d4 a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

private theorem absZero_add_eq_mul (g u : B) (j : ℕ) :
    absZeroEq23 d4 g u (j + 2) = g * d4 (absZeroEq23 d4 g u (j + 1)) -
      ((2 * j + 1 : ℕ) : B) * (d4 g * absZeroEq23 d4 g u (j + 1)) := rfl

private theorem absZero_mul_eq_mul {c : B} (hc : d4 c = 0) (g u : B) :
    ∀ j, absZeroEq23 d4 g (c * u) j = c * absZeroEq23 d4 g u j
  | 0 => rfl
  | 1 => by simp [absZeroEq23, hc]
  | j + 2 => by
    rw [absZero_add_eq_mul, absZero_add_eq_mul, absZero_mul_eq_mul hc g u (j + 1),
      mul_eq_mul_add_mul, hc]
    ring

private theorem absZero_add_eq_absZero2 (g u v : B) :
    ∀ j, absZeroEq23 d4 g (u + v) j = absZeroEq23 d4 g u j + absZeroEq23 d4 g v j
  | 0 => rfl
  | 1 => map_add d4 u v
  | j + 2 => by
    rw [absZero_add_eq_mul, absZero_add_eq_mul, absZero_add_eq_mul,
      absZero_add_eq_absZero2 g u v (j + 1), map_add]
    ring

theorem powMul_field_mul_eq (p : ℕ) (g field7 : B) {c : B} (hc : d4 c = 0) (u : B) :
    powMulAddSumMem p d4 g field7 (c * u) = c * powMulAddSumMem p d4 g field7 u := by
  simp only [powMulAddSumMem, absZero_mul_eq_mul d4 hc, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem powMul_field_add_eq (p : ℕ) (g field7 u v : B) :
    powMulAddSumMem p d4 g field7 (u + v) = powMulAddSumMem p d4 g field7 u + powMulAddSumMem p d4 g field7 v := by
  simp only [powMulAddSumMem, absZero_add_eq_absZero2, mul_add, Finset.sum_add_distrib]
  ring

theorem powMul_field_sub_pow (p : ℕ) (g field7 u : B) :
    powMulAddSumMem p d4 g field7 u - g ^ (2 * p) * u ∈ Ideal.span {field7} := by
  rw [powMulAddSumMem, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun j hj => Ideal.mem_span_singleton.mpr ?_
  have hj : j ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Ico.mp hj).1
  exact (((dvd_pow (dvd_neg.mpr dvd_rfl) hj).mul_right _).mul_right _).mul_right _

private theorem mem_span_field_pow {field7 x : B} (n : ℕ) (hx : x ∈ Ideal.span {field7 ^ n}) :
    d4 x ∈ Ideal.span {field7 ^ (n - 1)} := by
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [mul_eq_mul_add_mul, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
  · exact Ideal.mem_span_singleton.mpr ⟨(n : B) * d4 field7, by ring⟩
  · exact Ideal.mem_span_singleton.mpr (pow_dvd_pow field7 (Nat.sub_le n 1))

private theorem absZero_field_mul_one (g field7 E : B) (hw0 : d4 field7 = g) :
    absZeroEq23 d4 g (field7 * E) 1 = field7 * absZeroEq23 d4 g E 1 + g * E := by
  simp only [absZeroEq23, mul_eq_mul_add_mul, hw0]
  ring

private theorem absZero_field_mul_add (g field7 E : B) (hw0 : d4 field7 = g) :
    ∀ j, absZeroEq23 d4 g (field7 * E) (j + 2) =
      field7 * absZeroEq23 d4 g E (j + 2) + ((j + 2 : ℕ) : B) * g ^ 2 * absZeroEq23 d4 g E (j + 1)
  | 0 => by
    rw [absZero_add_eq_mul, absZero_add_eq_mul, absZero_field_mul_one d4 g field7 E hw0]
    simp only [absZeroEq23, map_add, mul_eq_mul_add_mul, hw0, sq]
    push_cast
    ring
  | j + 1 => by
    have hY := absZero_add_eq_mul d4 g E j
    rw [absZero_add_eq_mul, absZero_add_eq_mul d4 g E (j + 1),
      absZero_field_mul_add g field7 E hw0 j]
    simp only [map_add, mul_eq_mul_add_mul, hw0, Derivation.map_natCast, sq]
    push_cast at hY ⊢
    linear_combination (-((j : B) + 2) * (g * g)) * hY

private theorem absZero_powMul_mul_sub (p : ℕ) (g field7 powMulField E : B)
    (hw1 : d4 powMulField = -(field7 ^ (p - 1) * g)) :
    ∀ j, absZeroEq23 d4 g (powMulField * E) j - powMulField * absZeroEq23 d4 g E j ∈
      Ideal.span {field7 ^ (p - j)}
  | 0 => by simp [absZeroEq23]
  | 1 => by
    rw [absZeroEq23, absZeroEq23, mul_eq_mul_add_mul, hw1, add_sub_cancel_left]
    exact Ideal.mem_span_singleton.mpr ⟨-(E * g), by ring⟩
  | j + 2 => by
    have ih := absZero_powMul_mul_sub p g field7 powMulField E hw1 (j + 1)
    have hD := mem_span_field_pow d4 _ ih
    rw [Nat.sub_sub] at hD
    have hle : Ideal.span {field7 ^ (p - (j + 1))} ≤ Ideal.span {field7 ^ (p - (j + 2))} :=
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow field7 (by omega))
    have hw : d4 powMulField ∈ Ideal.span {field7 ^ (p - (j + 2))} := by
      rw [hw1]
      exact neg_mem (Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton.mpr (pow_dvd_pow field7 (by omega))))
    have heq : absZeroEq23 d4 g (powMulField * E) (j + 2) - powMulField * absZeroEq23 d4 g E (j + 2) =
        g * d4 (absZeroEq23 d4 g (powMulField * E) (j + 1) - powMulField * absZeroEq23 d4 g E (j + 1)) +
          g * absZeroEq23 d4 g E (j + 1) * d4 powMulField - ((2 * j + 1 : ℕ) : B) * d4 g *
          (absZeroEq23 d4 g (powMulField * E) (j + 1) - powMulField * absZeroEq23 d4 g E (j + 1)) := by
      rw [absZero_add_eq_mul, absZero_add_eq_mul, map_sub, mul_eq_mul_add_mul d4 powMulField]
      ring
    rw [heq]
    exact Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hD)
      (Ideal.mul_mem_left _ _ hw)) (Ideal.mul_mem_left _ _ (hle ih))

private theorem pow_mul_field_mul (p : ℕ) [CharP K p] (g field7 E : B) (hw0 : d4 field7 = g) :
    ∀ n, n + 2 ≤ p → g ^ (2 * p) * (field7 * E) + ∑ j ∈ Finset.Ico 1 (n + 2),
        (-field7) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) *
          absZeroEq23 d4 g (field7 * E) j =
      (-field7) ^ (n + 1) * field7 * algebraMap K B (((n + 1).factorial : K)⁻¹) *
        g ^ (2 * p + 1 - 2 * (n + 1)) * absZeroEq23 d4 g E (n + 1)
  | 0, hn => by
    have hg : g ^ (2 * p) = g ^ (2 * p + 1 - 2 * 1) * g := by
      rw [← pow_succ]
      congr 1
      omega
    rw [show Finset.Ico 1 (0 + 2) = {1} from rfl, Finset.sum_singleton,
      absZero_field_mul_one d4 g field7 E hw0, hg]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, map_one]
    ring
  | n + 1, hn => by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 2), ← add_assoc,
      pow_mul_field_mul p g field7 E hw0 n (by omega), absZero_field_mul_add d4 g field7 E hw0 n]
    have hn2 : ((n + 2 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      exact fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    have ha : algebraMap K B (((n + 2).factorial : K)⁻¹) * ((n + 2 : ℕ) : B) =
        algebraMap K B (((n + 1).factorial : K)⁻¹) := by
      rw [← map_natCast (algebraMap K B) (n + 2), ← map_mul, Nat.factorial_succ (n + 1),
        Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hn2, one_mul]
    have hg : g ^ (2 * p + 1 - 2 * (n + 1)) = g ^ (2 * p + 1 - 2 * (n + 2)) * g ^ 2 := by
      rw [← pow_add]
      congr 1
      omega
    rw [hg, ← ha]
    ring

theorem powMul_field_mul_mem (p : ℕ) [hp : Fact p.Prime] [CharP K p] (g field7 E : B)
    (hw0 : d4 field7 = g) :
    powMulAddSumMem p d4 g field7 (field7 * E) ∈ Ideal.span {field7 ^ p} := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  rw [powMulAddSumMem, pow_mul_field_mul d4 (q + 2) g field7 E hw0 q le_rfl, neg_pow]
  exact Ideal.mem_span_singleton.mpr ⟨(-1) ^ (q + 1) * algebraMap K B (((q + 1).factorial : K)⁻¹) *
    g ^ (2 * (q + 2) + 1 - 2 * (q + 1)) * absZeroEq23 d4 g E (q + 1), by ring⟩

theorem powMul_field_powMul_mul (p : ℕ) (g field7 powMulField E : B) (hw1 : d4 powMulField = -(field7 ^ (p - 1) * g)) :
    powMulAddSumMem p d4 g field7 (powMulField * E) ∈ Ideal.span {field7 ^ p, powMulField} := by
  have h1 : powMulField ∈ Ideal.span ({field7 ^ p, powMulField} : Set B) := Ideal.subset_span (by simp)
  have h0 : field7 ^ p ∈ Ideal.span ({field7 ^ p, powMulField} : Set B) := Ideal.subset_span (by simp)
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h1))
    (Ideal.sum_mem _ fun j hj => ?_)
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp
    (absZero_powMul_mul_sub d4 p g field7 powMulField E hw1 j)
  rw [eq_add_of_sub_eq' hz.symm, mul_add]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h1)) ?_
  have h6 : field7 ^ p = field7 ^ j * field7 ^ (p - j) := by
    rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_Ico.mp hj).2.le]
  convert Ideal.mul_mem_left _ ((-1) ^ j * algebraMap K B ((j.factorial : K)⁻¹) *
    g ^ (2 * p + 1 - 2 * j) * z) h0 using 1
  rw [h6, neg_pow]
  ring

end ExplicitBounds2.Curves
