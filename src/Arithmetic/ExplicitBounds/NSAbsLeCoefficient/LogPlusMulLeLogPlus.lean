import Arithmetic.Roth.EvalDefDefFact
import Arithmetic.ExplicitBounds.NSAbsLeCoefficient.Lemmas

section

noncomputable section
namespace ExplicitBounds2.NSAbsLeCoefficient
open Arithmetic2 Arithmetic2.Roth2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

namespace Liouville

theorem logPlus_mul_le_logPlus (u v : ℤ) : Arithmetic2.logPlus (u * v) ≤ Arithmetic2.logPlus u + Arithmetic2.logPlus v := by
  unfold Arithmetic2.logPlus
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  have h1 : (1 : ℝ) ≤ max 1 |(u : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(v : ℝ)| := le_max_left _ _
  have h3 : |(u : ℝ)| ≤ max 1 |(u : ℝ)| := le_max_right _ _
  have h4 : |(v : ℝ)| ≤ max 1 |(v : ℝ)| := le_max_right _ _
  apply max_le
  · nlinarith
  · exact mul_le_mul h3 h4 (abs_nonneg _) (by linarith)

theorem logPlus_eq_log_abs {c : ℤ} (h : c ≠ 0) : Arithmetic2.logPlus c = Real.log |(c : ℝ)| := by
  unfold Arithmetic2.logPlus
  rw [max_eq_right]
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs h

theorem logPlus_eq_zero {c : ℤ} (h : |c| ≤ 1) : Arithmetic2.logPlus c = 0 := by
  unfold Arithmetic2.logPlus
  rw [max_eq_left (by rw [← Int.cast_abs]; exact_mod_cast h), Real.log_one]

theorem logPlus_le_log2 {c : ℤ} {R : ℝ} (h1 : 1 ≤ R)
    (h : |(c : ℝ)| ≤ R) : Arithmetic2.logPlus c ≤ Real.log R :=
  Real.log_le_log (by positivity) (max_le h1 h)

theorem logPlus_le_mul_log {c : ℤ} {X : ℝ} {e : ℕ} (hX : 1 ≤ X) (h : |(c : ℝ)| ≤ X ^ e) :
    Arithmetic2.logPlus c ≤ e * Real.log X := by
  rw [← Real.log_pow]
  exact logPlus_le_log2 (one_le_pow₀ hX) h

theorem zero_le19 (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ fn205 Φ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_coeff_abs_le (Φ : MvPolynomial (Fin 2) ℤ)
    (d : Fin 2 →₀ ℕ) : |(Φ.coeff d : ℝ)| ≤ fn205 Φ := by
  by_cases hd : d ∈ Φ.support
  · exact Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hd
  · have h0 : Φ.coeff d = 0 := by
      by_contra h
      exact hd (MvPolynomial.mem_support_iff.2 h)
    rw [h0, Int.cast_zero, abs_zero]
    exact zero_le19 Φ

theorem aux128 (Φ : MvPolynomial (Fin 2) ℤ) (d : Fin 3 →₀ ℕ) :
    |((rename (Fin.castSucc : Fin 2 → Fin 3) Φ).coeff d : ℝ)| ≤ fn205 Φ := by
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain Fin.castSucc = d
  · obtain ⟨u, rfl⟩ := h
    rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 2)]
    exact abs_coeff_abs_le Φ u
  · push_neg at h
    rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun u hu => absurd hu (h u)), Int.cast_zero,
        abs_zero]
    exact zero_le19 Φ

theorem rename_castSucc_fin_imp (Φ : MvPolynomial (Fin 2) ℤ) :
    (rename (Fin.castSucc : Fin 2 → Fin 3) Φ).coeff (Finsupp.single 2 1) = 0 := by
  apply MvPolynomial.coeff_rename_eq_zero
  intro u hu
  have h2 : (2 : Fin 3) ∉ Set.range (Fin.castSucc : Fin 2 → Fin 3) := by
    rintro ⟨j, hj⟩
    fin_cases j <;> exact absurd hj (by decide)
  have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) hu
  simp only [Finsupp.mapDomain_notin_range _ _ h2, Finsupp.single_eq_same] at this
  exact absurd this (by decide)

theorem aux226 (Φ : MvPolynomial (Fin 2) ℤ) (hL : 1 ≤ fn205 Φ) (d : Fin 3 →₀ ℕ)
    (j : Unit) :
    |((subRenameCastSucc Φ j).coeff d : ℝ)| ≤ fn205 Φ := by
  simp only [subRenameCastSucc, MvPolynomial.coeff_sub, MvPolynomial.coeff_X']
  split_ifs with h
  · subst h
    rw [rename_castSucc_fin_imp, sub_zero, Int.cast_one, abs_one]
    exact hL
  · rw [zero_sub, Int.cast_neg, abs_neg]
    exact aux128 Φ d

theorem zero_mul_add_one {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (h : IsWeightedHomogeneous (wt a b) Φ δ)
    {d : Fin 2 →₀ ℕ} (hd : Φ.coeff d ≠ 0) : d 0 * a + d 1 * b = δ := by
  have hw := h hd
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hw
  simpa [Fin.sum_univ_two, wt] using hw

theorem totalDegree_le2 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (ha : 0 < a)
    (hb : 0 < b) (h : IsWeightedHomogeneous (wt a b) Φ δ) : Φ.totalDegree ≤ δ := by
  unfold totalDegree
  apply Finset.sup_le
  intro d hd
  have hw := zero_mul_add_one h (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  nlinarith

theorem subRename_totalDegree_le {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a) (hb : 0 < b)
    (hδ : 1 ≤ δ) (h : IsWeightedHomogeneous (wt a b) Φ δ) (j : Unit) :
        (subRenameCastSucc Φ j).totalDegree ≤ δ := by
  unfold subRenameCastSucc
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_X]
    exact hδ
  · exact (totalDegree_rename_le _ _).trans (totalDegree_le2 ha hb h)

theorem mul_eq_and_pow_dvd_evalDef_zero {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) (y : ℤ) (hm : evalDefMvPolynomial Φ 0 y ≠ 0) :
    ∃ j : ℕ, j * b = δ ∧ y ^ j ∣ evalDefMvPolynomial Φ 0 y := by
  have he : evalDefMvPolynomial Φ 0 y = ∑ d ∈ Φ.support, Φ.coeff d * (0 ^ d 0 * y ^ d 1) := by
    rw [evalDefMvPolynomial, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_two]
    rfl
  rw [he] at hm ⊢
  obtain ⟨d, hd, h6⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have h24 : d 0 = 0 := by
    by_contra h0
    rw [zero_pow h0, zero_mul, mul_zero] at h6
    exact h6 rfl
  have hw := zero_mul_add_one h (MvPolynomial.mem_support_iff.1 hd)
  rw [h24, zero_mul, zero_add] at hw
  refine ⟨d 1, hw, Finset.dvd_sum fun d' hd' => ?_⟩
  have hw' := zero_mul_add_one h (MvPolynomial.mem_support_iff.1 hd')
  by_cases h0 : d' 0 = 0
  · rw [h0, zero_mul, zero_add] at hw'
    have h1 : d' 1 = d 1 := Nat.eq_of_mul_eq_mul_right hb (hw'.trans hw.symm)
    rw [h0, h1, pow_zero, one_mul]
    exact dvd_mul_left _ _
  · rw [zero_pow h0, zero_mul, mul_zero]
    exact dvd_zero _

theorem mul_eq_and_pow {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) (x : ℤ) (hm : evalDefMvPolynomial Φ x 0 ≠ 0) :
    ∃ j : ℕ, j * a = δ ∧ x ^ j ∣ evalDefMvPolynomial Φ x 0 := by
  have he : evalDefMvPolynomial Φ x 0 = ∑ d ∈ Φ.support, Φ.coeff d * (x ^ d 0 * 0 ^ d 1) := by
    rw [evalDefMvPolynomial, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_two]
    rfl
  rw [he] at hm ⊢
  obtain ⟨d, hd, h6⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have h24 : d 1 = 0 := by
    by_contra h0
    rw [zero_pow h0, mul_zero, mul_zero] at h6
    exact h6 rfl
  have hw := zero_mul_add_one h (MvPolynomial.mem_support_iff.1 hd)
  rw [h24, zero_mul, add_zero] at hw
  refine ⟨d 0, hw, Finset.dvd_sum fun d' hd' => ?_⟩
  have hw' := zero_mul_add_one h (MvPolynomial.mem_support_iff.1 hd')
  by_cases h0 : d' 1 = 0
  · rw [h0, zero_mul, add_zero] at hw'
    have h1 : d' 0 = d 0 := Nat.eq_of_mul_eq_mul_right ha (hw'.trans hw.symm)
    rw [h0, h1, pow_zero, mul_one]
    exact dvd_mul_left _ _
  · rw [zero_pow h0, mul_zero, mul_zero]
    exact dvd_zero _

theorem zero_le_maxAbs (a b : ℕ) (x y : ℤ) : 0 ≤ maxAbsPow a b x y :=
  le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _)

theorem abs_le_maxAbs_pow {a : ℕ} (b : ℕ) (ha : 0 < a) (x y : ℤ) : |(x : ℝ)| ≤ maxAbsPow a b x y ^ a := by
  calc |(x : ℝ)| = (|(x : ℝ)| ^ ((1 : ℝ) / a)) ^ a := by
        rw [one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) ha.ne']
    _ ≤ maxAbsPow a b x y ^ a := by
        gcongr
        exact le_max_left _ _

theorem abs_le_maxAbs_pow2 (a : ℕ) {b : ℕ} (hb : 0 < b)
    (x y : ℤ) : |(y : ℝ)| ≤ maxAbsPow a b x y ^ b := by
  calc |(y : ℝ)| = (|(y : ℝ)| ^ ((1 : ℝ) / b)) ^ b := by
        rw [one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) hb.ne']
    _ ≤ maxAbsPow a b x y ^ b := by
        gcongr
        exact le_max_right _ _

theorem maxAbs_zero_pow_le {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a) (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) {y : ℤ} (hm : evalDefMvPolynomial Φ 0 y ≠ 0) :
    maxAbsPow a b 0 y ^ (δ : ℝ) ≤ |(evalDefMvPolynomial Φ 0 y : ℝ)| := by
  obtain ⟨j, hj, hdvd⟩ := mul_eq_and_pow_dvd_evalDef_zero hb h y hm
  have hX : maxAbsPow a b 0 y = |(y : ℝ)| ^ ((1 : ℝ) / b) := by
    unfold maxAbsPow
    rw [Int.cast_zero, abs_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.2 ha.ne'))]
    exact max_eq_right (Real.rpow_nonneg (abs_nonneg _) _)
  have hle : |y ^ j| ≤ |evalDefMvPolynomial Φ 0 y| := Int.le_of_dvd (abs_pos.2 hm) ((abs_dvd_abs _ _).2 hdvd)
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  have h8 : (1 : ℝ) / b * (δ : ℝ) = j := by
    rw [← hj]
    push_cast
    field_simp
  rw [hX, ← Real.rpow_mul (abs_nonneg _), h8, Real.rpow_natCast]
  have h2 : ((|y ^ j| : ℤ) : ℝ) ≤ ((|evalDefMvPolynomial Φ 0 y| : ℤ) : ℝ) := by exact_mod_cast hle
  push_cast at h2
  rwa [abs_pow] at h2

theorem maxAbs_zero_pow_le_abs_evalDef_zero {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a)
    (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) {x : ℤ} (hm : evalDefMvPolynomial Φ x 0 ≠ 0) :
    maxAbsPow a b x 0 ^ (δ : ℝ) ≤ |(evalDefMvPolynomial Φ x 0 : ℝ)| := by
  obtain ⟨j, hj, hdvd⟩ := mul_eq_and_pow ha h x hm
  have hX : maxAbsPow a b x 0 = |(x : ℝ)| ^ ((1 : ℝ) / a) := by
    unfold maxAbsPow
    rw [Int.cast_zero, abs_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.2 hb.ne'))]
    exact max_eq_left (Real.rpow_nonneg (abs_nonneg _) _)
  have hle : |x ^ j| ≤ |evalDefMvPolynomial Φ x 0| := Int.le_of_dvd (abs_pos.2 hm) ((abs_dvd_abs _ _).2 hdvd)
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have h8 : (1 : ℝ) / a * (δ : ℝ) = j := by
    rw [← hj]
    push_cast
    field_simp
  rw [hX, ← Real.rpow_mul (abs_nonneg _), h8, Real.rpow_natCast]
  have h2 : ((|x ^ j| : ℤ) : ℝ) ≤ ((|evalDefMvPolynomial Φ x 0| : ℤ) : ℝ) := by exact_mod_cast hle
  push_cast at h2
  rwa [abs_pow] at h2

theorem false10 {a b δ k K J₀ Q : ℕ} {e μ β : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h9 : a + b < δ)
    (h10 : δ ≤ k) (h11 : K ≤ k) (hμ : 0 < μ) (hβ : 0 < β) (h14 : (δ : ℝ) * μ ≤ a * K + e)
    (h15 : e + 4 * ((max δ b : ℕ) : ℝ) / k ≤ μ * (sqrtMulAdd a b δ + β))
    (hN : MvPolynomialFinData2 a b δ k K e μ) (hC : IntCriterion (Fin 3) Unit Unit 2 1 k J₀ Q)
    {Φ : MvPolynomial (Fin 2) ℤ} (hΦ : Data2 a b δ Φ) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : evalDefMvPolynomial Φ x y ≠ 0) (h16 : 1 ≤ fn205 Φ) (h17 : (J₀ : ℝ) + 1 ≤ Real.log (maxAbsPow a b x y))
    (hQ : (Q : ℝ) * Real.log (fn205 Φ) ≤ Real.log (maxAbsPow a b x y))
    (h18 : 1 + Real.log (fn205 Φ) ≤ Real.log (maxAbsPow a b x y))
    (i : Fin 2) (hai : a ≤ wt a b i) (hib : wt a b i ≤ b)
    (fn94 : |((![x, y] i : ℤ) : ℝ)| = maxAbsPow a b x y ^ (wt a b i))
    (h24 : |(evalDefMvPolynomial Φ x y : ℝ)| ≤ maxAbsPow a b x y ^ ((δ : ℝ) - sqrtMulAdd a b δ - β)) : False := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  obtain ⟨X, h25⟩ : ∃ X, X = maxAbsPow a b x y := ⟨_, rfl⟩
  have h26 : |(x : ℝ)| ≤ X ^ a := h25 ▸ abs_le_maxAbs_pow b ha x y
  have h27 : |(y : ℝ)| ≤ X ^ b := h25 ▸ abs_le_maxAbs_pow2 a hb x y
  have h28 : 0 ≤ X := h25 ▸ zero_le_maxAbs a b x y
  rw [← h25] at h17 hQ h18 fn94 h24
  obtain ⟨field84, h29⟩ : ∃ field84, field84 = Real.log X := ⟨_, rfl⟩
  rw [← h29] at h17 hQ h18
  have h30 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have h33 : 1 ≤ field84 := by linarith
  have h34 : 0 ≤ field84 := by linarith
  have h19 : 0 < X := by
    rcases h28.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at h29
      linarith
  have hX1 : 1 ≤ X := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos h19.le hc.le
    linarith
  have h20 : 0 ≤ Real.log (fn205 Φ) := Real.log_nonneg h16
  have h35 : Arithmetic2.logPlus x ≤ a * field84 := h29 ▸ logPlus_le_mul_log hX1 h26
  have h36 : Arithmetic2.logPlus y ≤ b * field84 := h29 ▸ logPlus_le_mul_log hX1 h27
  have h37 : 0 < |(evalDefMvPolynomial Φ x y : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hm)
  have h22 : 0 ≤ sqrtMulAdd a b δ := Real.sqrt_nonneg _
  have h38 : |(evalDefMvPolynomial Φ x y : ℝ)| ≤ X ^ δ := by
    rw [← Real.rpow_natCast]
    exact h24.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
  have h39 : Arithmetic2.logPlus (evalDefMvPolynomial Φ x y) ≤ δ * field84 := h29 ▸ logPlus_le_mul_log hX1 h38
  have h40 : Arithmetic2.logPlus (evalDefMvPolynomial Φ x y) ≤ ((δ : ℝ) - sqrtMulAdd a b δ - β) * field84 := by
    rw [logPlus_eq_log_abs hm, h29, ← Real.log_rpow h19]
    exact Real.log_le_log h37 h24
  obtain ⟨B, h41⟩ : ∃ B : ℝ, B = ((max δ b : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← h41] at h15
  have h42 : (δ : ℝ) ≤ B := by rw [h41]; exact_mod_cast le_max_left δ b
  have h43 : (b : ℝ) ≤ B := by rw [h41]; exact_mod_cast le_max_right δ b
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h44 : (3 : ℝ) ≤ δ := by exact_mod_cast (show 3 ≤ δ by omega)
  obtain ⟨J, h45⟩ : ∃ J : ℝ, J = 4 * B * field84 := ⟨_, rfl⟩
  have hB0 : 0 < B := by linarith
  have h46 : 0 < J := by rw [h45]; exact mul_pos (mul_pos (by norm_num) hB0) (by linarith)
  have h47 : J ≠ 0 := h46.ne'
  have h48 : 3 * field84 ≤ J := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * B - 3) h34
    rw [h45]
    linarith
  obtain ⟨s, h49⟩ : ∃ s : ℝ, s = field84 / J := ⟨_, rfl⟩
  obtain ⟨τ, h50⟩ : ∃ τ : Fin 3 → ℝ, τ = fun l => Arithmetic2.logPlus (evalDefDefFact Φ x y l) / J := ⟨_, rfl⟩
  obtain ⟨γ, h51⟩ : ∃ γ : ℝ, γ = s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ := ⟨_, rfl⟩
  have h52 : s * J = field84 := by rw [h49, div_mul_cancel₀ _ h47]
  have h53 : ∀ l, τ l * J = Arithmetic2.logPlus (evalDefDefFact Φ x y l) := fun l => by rw [h50, div_mul_cancel₀ _ h47]
  have h54 : evalDefDefFact Φ x y 0 = x := rfl
  have h55 : evalDefDefFact Φ x y 1 = y := rfl
  have hz2 : evalDefDefFact Φ x y 2 = evalDefMvPolynomial Φ x y := rfl
  have hzb : ∀ l, Arithmetic2.logPlus (evalDefDefFact Φ x y l) ≤ B * field84 := by
    intro l
    fin_cases l
    · exact h35.trans (mul_le_mul_of_nonneg_right (hab'.trans h43) h34)
    · exact h36.trans (mul_le_mul_of_nonneg_right h43 h34)
    · exact h39.trans (mul_le_mul_of_nonneg_right h42 h34)
  have h56 : ∀ l, 0 ≤ τ l := fun l => by
    rw [h50]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) h46.le
  obtain ⟨D, hD0, x2, x3⟩ := hN Φ hΦ
  have h57 : (![x, y] i : ℤ) ≠ 0 := by fin_cases i <;> assumption
  obtain ⟨σ, hσ, h58⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ σ * (![x, y] i : ℤ) = |(![x, y] i : ℤ)| := by
    rcases lt_or_gt_of_ne h57 with h | h
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [abs_of_pos h]; ring⟩
  have hzi : evalDefDefFact Φ x y (Fin.castSucc i) = ![x, y] i := by fin_cases i <;> rfl
  have h59 : ∀ j f, eval (evalDefDefFact Φ x y) (mulCastSuccDef i σ j f) = |(![x, y] i : ℤ)| := by
    intro j f
    simp only [mulCastSuccDef, eval_mul, eval_C, eval_X]
    rw [hzi, h58]
  have h60 : Arithmetic2.logPlus |(![x, y] i : ℤ)| = (wt a b i : ℝ) * field84 := by
    rw [logPlus_eq_log_abs (abs_ne_zero.2 h57), Int.cast_abs, abs_abs, fn94, Real.log_pow, h29]
  have hwB : ((wt a b i : ℕ) : ℝ) ≤ B :=
      (by exact_mod_cast hib : ((wt a b i : ℕ) : ℝ) ≤ b).trans h43
  have hwa : (a : ℝ) ≤ ((wt a b i : ℕ) : ℝ) := by exact_mod_cast hai
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have h61 : 0 ≤ γ := by
    have hs0 : 0 ≤ s := by rw [h49]; exact div_nonneg h34 h46.le
    have h1 : (a : ℝ) * K ≤ (wt a b i : ℝ) * K := mul_le_mul_of_nonneg_right hwa hK0
    have h2 : 0 ≤ s * ((a : ℝ) * K + e - δ * μ) := mul_nonneg hs0 (by linarith)
    have h3 : 0 ≤ τ 2 * μ := mul_nonneg (h56 2) hμ.le
    have h4 : s * ((a : ℝ) * K) ≤ s * ((wt a b i : ℝ) * K) := mul_le_mul_of_nonneg_left h1 hs0
    have e : s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ =
        s * ((a : ℝ) * K + e - δ * μ) +
            (s * ((wt a b i : ℝ) * K) - s * ((a : ℝ) * K)) + τ 2 * μ := by ring
    rw [h51, e]
    exact add_nonneg (add_nonneg h2 (sub_nonneg.2 h4)) h3
  have h62 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h63 : γ + 1 / (k : ℝ) ≤ (K : ℝ) * ((wt a b i : ℝ) * field84 / J) := by
    have e1 : (γ + 1 / (k : ℝ)) * J = field84 * ((wt a b i : ℝ) * K + e) -
        (field84 * δ - Arithmetic2.logPlus (evalDefMvPolynomial Φ x y)) * μ + J / k := by
      have h := h53 2
      rw [hz2] at h
      rw [h51, ← h52, ← h]
      ring
    have e2 : ((K : ℝ) * ((wt a b i : ℝ) * field84 / J)) * J = K * (wt a b i : ℝ) * field84 := by
      rw [mul_assoc, div_mul_cancel₀ _ h47]
      ring
    have g1 : field84 * (e + 4 * B / k) ≤ field84 *
        (μ * (sqrtMulAdd a b δ + β)) := mul_le_mul_of_nonneg_left h15 h34
    have g2 : Arithmetic2.logPlus (evalDefMvPolynomial Φ x y) * μ ≤
        ((δ : ℝ) - sqrtMulAdd a b δ - β) * field84 * μ := mul_le_mul_of_nonneg_right h40 hμ.le
    have h64 : J / k = field84 * (4 * B / k) := by rw [h45]; ring
    refine le_of_mul_le_mul_right ?_ h46
    rw [e1, e2, h64]
    linarith
  have h65 : x * y * evalDefMvPolynomial Φ x y * D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hm) hD0
  have h66 : Arithmetic2.logPlus (x * y * evalDefMvPolynomial Φ x y * D) ≤ k * J := by
    have h1 := logPlus_mul_le_logPlus (x * y * evalDefMvPolynomial Φ x y) D
    have h2 := logPlus_mul_le_logPlus (x * y) (evalDefMvPolynomial Φ x y)
    have h3 := logPlus_mul_le_logPlus x y
    have h4 : (k : ℝ) * (1 + Real.log (fn205 Φ)) ≤ k * field84 := mul_le_mul_of_nonneg_left h18 h62.le
    have h5 : ((a : ℝ) + b + δ) ≤ 2 * k := by exact_mod_cast (show a + b + δ ≤ 2 * k by omega)
    have h67 : ((a : ℝ) + b + δ) * field84 ≤ 2 * k * field84 := mul_le_mul_of_nonneg_right h5 h34
    have h7 : (k : ℝ) * (3 * field84) ≤ k * J := mul_le_mul_of_nonneg_left h48 h62.le
    linarith
  obtain ⟨p, hp, x4, hkp, hF⟩ := hC J (evalDefDefFact Φ x y) (subRenameCastSucc Φ) (mulCastSuccDef i σ) (fun _ _ => K) τ (fun _ => γ)
    (x * y * evalDefMvPolynomial Φ x y * D) (by linarith)
    (fun l => ⟨(h53 l).ge, by
      rw [h50]
      rw [div_le_iff₀ h46]
      have := hzb l
      rw [h45]
      linarith⟩)
    (fun j => ⟨⟨(subRename_totalDegree_le ha hb (by omega) hΦ.iso j).trans h10, fun d => by
      have h1 := logPlus_le_log2 h16 (aux226 Φ h16 d j)
      have h2 : (Q : ℝ) * Arithmetic2.logPlus ((subRenameCastSucc Φ j).coeff d) ≤ Q * Real.log (fn205 Φ) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      linarith⟩, by
      simp only [subRenameCastSucc, map_sub, eval_X, eval_rename]
      have h68 : (evalDefDefFact Φ x y ∘ Fin.castSucc : Fin 2 → ℤ) = ![x, y] := by
        funext j
        fin_cases j <;> rfl
      rw [h68]
      exact sub_self _⟩)
    (fun j _ => ⟨fun f => ⟨⟨by
        simp only [mulCastSuccDef]
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        omega, fun d => by
        have h : |(mulCastSuccDef i σ j f).coeff d| ≤ 1 := by
          simp only [mulCastSuccDef, coeff_C_mul, coeff_X']
          rcases hσ with rfl | rfl <;> split_ifs <;> simp
        rw [logPlus_eq_zero h, mul_zero]
        exact h46.le⟩, h11, by
        rw [h59]
        exact abs_pos.2 h57, by
        rw [h59, h60, h45]
        have := mul_le_mul_of_nonneg_right hwB h34
        linarith⟩,
      fun f f' h => absurd (Subsingleton.elim f f') h, h61, by
        rw [Fintype.sum_unique, h59, h60]
        exact h63⟩)
    h65 h66
  have hs0 : 0 ≤ s := by rw [h49]; exact div_nonneg h34 h46.le
  have h69 : ∀ l, ∀ c : ℕ, Arithmetic2.logPlus (evalDefDefFact Φ x y l) ≤ c * field84 → τ l ≤ c * s := fun l c h => by
    rw [h50, h49, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right h46).2 h
  obtain ⟨F, h70, h71⟩ := x3 i σ x y hσ hx hy hm p hp hkp x4 s τ hs0 (h56 0) (h69 0 a h35)
      (h56 1)
    (h69 1 b h36) (h56 2) (h69 2 δ h39)
  rw [← h51] at h70
  exact h71 (hF F h70)

end Liouville

open Liouville in
theorem zeroLt24 : ZeroLtImp7 := by
  intro a b δ n k K J₀ Q e μ ha hab h9 hG hN hC Φ hΦ x y hm hX
  obtain ⟨x2, h10, h11, hμ, h14, h15⟩ := hG
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hβ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h24 : Φ ≠ 0 := by
    rintro rfl
    exact hm (by simp [evalDefMvPolynomial])
  have h16 : 1 ≤ fn205 Φ := one_le6 h24
  have h20 : 0 ≤ Real.log (fn205 Φ) := Real.log_nonneg h16
  have h25 : (0 : ℝ) ≤ Q * Real.log (fn205 Φ) := mul_nonneg (Nat.cast_nonneg _) h20
  have h26 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  push_cast at hX
  have h17 : (J₀ : ℝ) + 1 ≤ Real.log (maxAbsPow a b x y) := by linarith
  have hQ : (Q : ℝ) * Real.log (fn205 Φ) ≤ Real.log (maxAbsPow a b x y) := by linarith
  have h18 : 1 + Real.log (fn205 Φ) ≤ Real.log (maxAbsPow a b x y) := by linarith
  have h27 : 1 ≤ Real.log (maxAbsPow a b x y) := by linarith
  have h19 : 0 < maxAbsPow a b x y := by
    rcases (zero_le_maxAbs a b x y).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at h27
      linarith
  have hX1 : 1 < maxAbsPow a b x y := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos h19.le hc
    linarith
  have h22 : 0 ≤ sqrtMulAdd a b δ := Real.sqrt_nonneg _
  have hlt : maxAbsPow a b x y ^ ((δ : ℝ) - sqrtMulAdd a b δ - 1 / ((n : ℝ) + 1)) < maxAbsPow a b x y ^ (δ : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hX1 (by linarith)
  by_cases hx0 : x = 0
  · subst hx0
    exact hlt.trans_le (maxAbs_zero_pow_le ha hb hΦ.iso hm)
  by_cases hy0 : y = 0
  · subst hy0
    exact hlt.trans_le (maxAbs_zero_pow_le_abs_evalDef_zero ha hb hΦ.iso hm)
  by_contra hcon
  push_neg at hcon
  by_cases hxy : |(y : ℝ)| ^ ((1 : ℝ) / b) ≤ |(x : ℝ)| ^ ((1 : ℝ) / a)
  · have h28 : maxAbsPow a b x y = |(x : ℝ)| ^ ((1 : ℝ) / a) := max_eq_left hxy
    refine false10 ha hab h9 h10 h11 hμ hβ h14 h15 hN hC hΦ hx0 hy0 hm h16 h17 hQ
        h18 0
      le_rfl hab ?_ hcon
    show |(x : ℝ)| = maxAbsPow a b x y ^ a
    rw [h28, one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) ha.ne']
  · have h29 : maxAbsPow a b x y = |(y : ℝ)| ^ ((1 : ℝ) / b) := max_eq_right (not_le.1 hxy).le
    refine false10 ha hab h9 h10 h11 hμ hβ h14 h15 hN hC hΦ hx0 hy0 hm h16 h17 hQ
        h18 1
      hab le_rfl ?_ hcon
    show |(y : ℝ)| = maxAbsPow a b x y ^ b
    rw [h29, one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) hb.ne']

end ExplicitBounds2.NSAbsLeCoefficient
