import Arithmetic.ExplicitBounds.Curves.CoeffNeZero

noncomputable section
namespace ExplicitBounds2.Curves
open Polynomial

namespace CoeffNeZero
variable {K : Type} [Field K] {a : ℕ}

theorem trivObj (n : ℤ) : CoeffNeZero a n (0 : K[X][X]) := by
  intro i h
  simp at h

theorem mul {n m : ℤ} {u v : K[X][X]} (hu : CoeffNeZero a n u) (fn94 : CoeffNeZero a m v) :
    CoeffNeZero a (n + m) (u * v) := by
  intro k hk
  rw [coeff_mul] at hk ⊢
  have key : ∀ y ∈ Finset.HasAntidiagonal.antidiagonal k, u.coeff y.1 * v.coeff y.2 ≠ 0 →
      ((u.coeff y.1 * v.coeff y.2).natDegree + a * k : ℤ) ≤ n + m := by
    intro y hy hy0
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
    have h1 := hu y.1 (left_ne_zero_of_mul hy0)
    have h2 := fn94 y.2 (right_ne_zero_of_mul hy0)
    have h3 : ((u.coeff y.1 * v.coeff y.2).natDegree : ℤ) ≤
        (u.coeff y.1).natDegree + (v.coeff y.2).natDegree := by exact_mod_cast natDegree_mul_le
    rw [← hy]
    push_cast
    linarith
  obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hB : ((n + m - a * k).toNat : ℤ) = n + m - a * k :=
    Int.toNat_of_nonneg
      (by linarith [key x hx hx0, Int.natCast_nonneg (u.coeff x.1 * v.coeff x.2).natDegree])
  have hle := natDegree_sum_le_of_forall_le (Finset.HasAntidiagonal.antidiagonal k)
    (fun y ↦ u.coeff y.1 * v.coeff y.2) (n := (n + m - a * k).toNat) fun y hy ↦ by
      by_cases hy0 : u.coeff y.1 * v.coeff y.2 = 0
      · simp [hy0]
      · have := key y hy hy0
        zify
        linarith
  zify at hle
  linarith

theorem add {n : ℤ} {u v : K[X][X]} (hu : CoeffNeZero a n u) (fn94 : CoeffNeZero a n v) :
    CoeffNeZero a n (u + v) := by
  intro i hi
  rw [coeff_add] at hi ⊢
  by_cases h1 : u.coeff i = 0
  · rw [h1, zero_add] at hi ⊢
    exact fn94 i hi
  by_cases h2 : v.coeff i = 0
  · rw [h2, add_zero] at hi ⊢
    exact hu i hi
  have h := natDegree_add_le (u.coeff i) (v.coeff i)
  rw [max_def] at h
  split_ifs at h <;> zify at h <;> linarith [hu i h1, fn94 i h2]

theorem sub6 {n : ℤ} {u : K[X][X]} (hu : CoeffNeZero a n u) : CoeffNeZero a n (-u) := by
  intro i hi
  rw [coeff_neg, neg_ne_zero] at hi
  rw [coeff_neg, natDegree_neg]
  exact hu i hi

theorem aux36 {n : ℤ} {u v : K[X][X]} (hu : CoeffNeZero a n u) (fn94 : CoeffNeZero a n v) :
    CoeffNeZero a n (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add fn94.sub6

theorem mono {n m : ℤ} {u : K[X][X]} (h : n ≤ m) (hu : CoeffNeZero a n u) : CoeffNeZero a m u :=
  fun i hi ↦ (hu i hi).trans h

private theorem sumEq_coeff_eq_derivative_coeff (u : K[X][X]) (i : ℕ) :
    (sumEqGtMonomialDerivative u).coeff i = derivative (u.coeff i) := by
  rw [sumEqGtMonomialDerivative, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem coeffNe_sub_one_sumEq {n : ℤ} {u : K[X][X]} (hu : CoeffNeZero a n u) :
    CoeffNeZero a (n - 1) (sumEqGtMonomialDerivative u) := by
  intro i hi
  rw [sumEq_coeff_eq_derivative_coeff] at hi ⊢
  have hd : (u.coeff i).natDegree ≠ 0 := fun hd ↦ hi (derivative_of_natDegree_zero hd)
  have h1 := hu i fun h ↦ hi (by rw [h, derivative_zero])
  have h2 := natDegree_derivative_lt hd
  zify at h2
  linarith

theorem coeffNe_sub_derivative {n : ℤ} {u : K[X][X]} (hu : CoeffNeZero a n u) :
    CoeffNeZero a (n - a) (derivative u) := by
  intro i hi
  rw [coeff_derivative] at hi ⊢
  have h1 := hu (i + 1) (left_ne_zero_of_mul hi)
  have h2 : (u.coeff (i + 1) * (i + 1)).natDegree ≤ (u.coeff (i + 1)).natDegree :=
    natDegree_mul_le.trans (by rw [← Nat.cast_succ, natDegree_natCast, add_zero])
  zify at h2
  push_cast at h1
  linarith

theorem coeffNe_add_natDegree_mul {n : ℤ} {h : K[X]} {u : K[X][X]} (hh : h ≠ 0) :
    CoeffNeZero a (n + h.natDegree) (C h * u) ↔ CoeffNeZero a n u := by
  refine forall_congr' fun i ↦ ?_
  rw [coeff_C_mul, mul_ne_zero_iff, and_iff_right hh]
  refine imp_congr_right fun hi ↦ ?_
  rw [natDegree_mul hh hi]
  push_cast
  constructor <;> intro <;> linarith

theorem coeffNe_add_mul_pow (j e : ℕ) : CoeffNeZero a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]) := by
  intro i hi
  rw [coeff_C_mul_X_pow] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h
    simp
  · exact absurd rfl hi

private theorem sub_mul_and {N : ℕ} {G : K[X][X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : CoeffNeZero a (a * N) G) (k : ℕ) :
    ∀ (n : ℤ) (u : K[X][X]), u.natDegree = k → CoeffNeZero a n u →
      ∃ f r : K[X][X], CoeffNeZero a (n - a * N) f ∧ CoeffNeZero a n r ∧ r.degree < G.degree ∧
        r + G * f = u := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n u hk hu
  by_cases hb : u.degree < G.degree
  · exact ⟨0, u, trivObj _, hu, hb, by simp⟩
  rw [not_lt] at hb
  have h6 : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have h8 : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact h8 (degree_eq_bot.mp (le_bot_iff.mp (degree_zero (R := K[X]) ▸ hb)))
  have hlc : u.coeff k ≠ 0 := hk ▸ leadingCoeff_ne_zero.mpr hu0
  set w : K[X][X] := C (u.coeff k) * X ^ (k - N) with h9
  have c3 : CoeffNeZero a (n - a * N) w := by
    intro i hi
    rw [h9, coeff_C_mul_X_pow] at hi ⊢
    split_ifs at hi ⊢ with h
    · subst h
      have := hu k hlc
      rw [Nat.cast_sub h6]
      linarith
    · exact absurd rfl hi
  have c4 : CoeffNeZero a n (u - w * G) := hu.aux36 (by simpa using c3.mul hw)
  by_cases hu' : u - w * G = 0
  · refine ⟨w, 0, c3, trivObj _, ?_, ?_⟩
    · rw [degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]
      exact h8
    · linear_combination (-1 : K[X][X]) * hu'
  have h10 : (w * G).degree = u.degree := by
    rw [hG.degree_mul, h9, degree_C_mul_X_pow _ hlc, degree_eq_natDegree h8,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel h6]
  have hlead : u.leadingCoeff = (w * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, h9, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - w * G).degree < u.degree := degree_sub_lt_left h10.symm hu0 hlead
  obtain ⟨f, r, hf, hr, hrd, he⟩ :=
    ih _ (hk ▸ natDegree_lt_natDegree hu' hlt) n (u - w * G) rfl c4
  exact ⟨f + w, r, hf.add c3, hr, hrd, by linear_combination he⟩

theorem coeffNe_mod_and_coeffNe {N : ℕ} {n : ℤ} {G u : K[X][X]} (hG : G.Monic)
    (hN : G.natDegree = N) (hw : CoeffNeZero a (a * N) G) (hu : CoeffNeZero a n u) :
    CoeffNeZero a n (u %ₘ G) ∧ CoeffNeZero a (n - a * N) (u /ₘ G) := by
  obtain ⟨f, r, hf, hr, hrd, he⟩ := sub_mul_and hG hN hw _ n u rfl hu
  obtain ⟨hq, hm⟩ := div_modByMonic_unique f r hG ⟨he, hrd⟩
  rw [hq, hm]
  exact ⟨hr, hf⟩

end CoeffNeZero

theorem fieldCoeff : FieldCoeffNeImp := fun _ _ _ ↦
  ⟨fun _ _ _ _ ↦ CoeffNeZero.mul, fun _ _ _ hu fn94 ↦ ⟨hu.add fn94, hu.aux36 fn94⟩,
    fun _ _ _ h hu ↦ hu.mono h, fun _ _ hu ↦ hu.coeffNe_sub_one_sumEq, fun _ _ hu ↦ hu.coeffNe_sub_derivative,
    fun _ _ _ _ hG hN hw hu ↦ CoeffNeZero.coeffNe_mod_and_coeffNe hG hN hw hu,
    fun _ _ _ hh ↦ CoeffNeZero.coeffNe_add_natDegree_mul hh, fun j e ↦ CoeffNeZero.coeffNe_add_mul_pow j e⟩

end ExplicitBounds2.Curves
