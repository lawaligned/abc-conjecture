import Arithmetic.ExplicitBounds.NSOneLeOne.FinrankEqFinrankEq

section

noncomputable section

namespace ExplicitBounds2.NSOneLeOne

open NumberField

open MvPolynomial

section Substitution

variable {F : Type} [Field F] {d : ℕ} {ι : Type}

private def sumFinPow (θ : 𝓞 F) (d : ℕ) (l : ι) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)

private def one4 (ι : Type) (d : ℕ) (q : ι × Fin d) : ι →₀ ℕ := Finsupp.single q.1 1

private theorem isWeightedHomogeneous_one_sumFin_single (θ : 𝓞 F) (l : ι) :
    IsWeightedHomogeneous (one4 ι d) (sumFinPow θ d l) (Finsupp.single l 1) :=
  IsWeightedHomogeneous.sum _ _ _ fun a _ =>
    (isWeightedHomogeneous_X (𝓞 F) _ (l, a)).C_mul _

private theorem isWeightedHomogeneous_one_aeval_sumFin (θ : 𝓞 F) (m : ι →₀ ℕ) :
    IsWeightedHomogeneous (one4 ι d)
      (aeval (sumFinPow θ d) (monomial m (1 : 𝓞 F))) m := by
  classical
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod]
  convert IsWeightedHomogeneous.prod m.support _ (fun l => m l • Finsupp.single l 1)
    fun l _ => (isWeightedHomogeneous_one_sumFin_single θ l).pow (m l)
  simp_rw [Finsupp.smul_single_one]
  exact (Finsupp.sum_single m).symm

private theorem sumMem_add_one_eq (Δ : 𝓞 F) {k : ℕ} {P : MvPolynomial ι (𝓞 F)}
    (hP : P.totalDegree ≤ k) : sumMem Δ (k + 1) P = C Δ * sumMem Δ k P := by
  unfold sumMem
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [C_mul_monomial, Nat.sub_add_comm ((le_totalDegree hm).trans hP), pow_succ]
  ring_nf

private theorem aeval_sumFin_sumMem_coeff (θ Δ : 𝓞 F) (e : ℕ) (P : MvPolynomial ι (𝓞 F))
    (n : ι × Fin d →₀ ℕ) :
    (aeval (sumFinPow θ d) (sumMem Δ e P)).coeff n =
      P.coeff (n.weight (one4 ι d)) *
        Δ ^ (e - (n.weight (one4 ι d)).degree) *
        (aeval (sumFinPow θ d)
          (monomial (n.weight (one4 ι d)) (1 : 𝓞 F))).coeff n := by
  classical
  have arg18 (m : ι →₀ ℕ) (c : 𝓞 F) : aeval (sumFinPow θ d) (monomial m c) =
      C c * aeval (sumFinPow θ d) (monomial m (1 : 𝓞 F)) := by
    rw [aeval_monomial, aeval_monomial, map_one, one_mul, algebraMap_eq]
  unfold sumMem
  rw [map_sum, coeff_sum, Finset.sum_eq_single (n.weight (one4 ι d))]
  · rw [arg18, coeff_C_mul]
    rfl
  · intro m _ hm
    rw [arg18, coeff_C_mul]
    exact mul_eq_zero_of_right _
      ((isWeightedHomogeneous_one_aeval_sumFin θ m).coeff_eq_zero n (Ne.symm hm))
  · intro hm
    rw [arg18, coeff_C_mul, notMem_support_iff.1 hm, zero_mul, zero_mul]

private theorem weight_one_degree_eq (n : ι × Fin d →₀ ℕ) :
    (n.weight (one4 ι d)).degree = n.degree := by
  induction n using Finsupp.induction_linear with
  | zero => simp
  | add => simp_all
  | single => simp [Finsupp.weight_apply, one4]

variable [NumberField F]

private def addOneMulMaxOne (θ : 𝓞 F) (d : ℕ) : ℝ := (d + 1) * max 1 (house (θ : F)) ^ d

private theorem one_le_addOne (θ : 𝓞 F) : 1 ≤ addOneMulMaxOne θ d :=
  one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (le_max_left _ _))

private theorem mul_sumFin_coeff_le (θ : 𝓞 F) {P : MvPolynomial (ι × Fin d) (𝓞 F)}
    {H : ℝ} (hP : ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H) (l : ι) (n : ι × Fin d →₀ ℕ) :
    house (((P * sumFinPow θ d l).coeff n : 𝓞 F) : F) ≤ addOneMulMaxOne θ d * H := by
  classical
  have hH : 0 ≤ H := (house_nonneg _).trans (hP 0)
  have arg18 (a : Fin d) : house ((((P * (C (θ ^ (a : ℕ)) * X (l, a))).coeff n : 𝓞 F) : F)) ≤
      max 1 (house (θ : F)) ^ d * H := by
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X']
    split_ifs
    · push_cast
      refine (house_mul_le _ _).trans (mul_le_mul ?_ (hP _) (house_nonneg _) (by positivity))
      rw [house_pow]
      exact (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) a.isLt.le)
    · simpa [house] using by positivity
  unfold sumFinPow addOneMulMaxOne
  rw [Finset.mul_sum, coeff_sum]
  push_cast
  refine (house_sum_le_sum_house _ _).trans ((Finset.sum_le_sum fun a _ => arg18 a).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (0 : ℝ) ≤ max 1 (house (θ : F)) ^ d * H := by positivity
  nlinarith

private theorem sumFin_pow_mul_coeff (θ : 𝓞 F) {P : MvPolynomial (ι × Fin d) (𝓞 F)}
    {H : ℝ} (hP : ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H) (l : ι) (b : ℕ) (n : ι × Fin d →₀ ℕ) :
    house (((sumFinPow θ d l ^ b * P).coeff n : 𝓞 F) : F) ≤ addOneMulMaxOne θ d ^ b * H := by
  induction b generalizing n with
  | zero => simpa using hP n
  | succ b ih =>
    rw [pow_succ, mul_right_comm, pow_succ', mul_assoc (addOneMulMaxOne θ d)]
    exact mul_sumFin_coeff_le θ ih l n

private theorem aeval_sumFin_monomial_one (θ : 𝓞 F) (m : ι →₀ ℕ) (n : ι × Fin d →₀ ℕ) :
    house (((aeval (sumFinPow θ d) (monomial m (1 : 𝓞 F))).coeff n : 𝓞 F) : F) ≤
      addOneMulMaxOne θ d ^ m.degree := by
  classical
  induction m using Finsupp.induction generalizing n with
  | zero => simpa [coeff_one, house] using by split_ifs <;> simp
  | single_add l b m _ _ ih =>
    rw [← one_mul (1 : 𝓞 F), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow,
      aeval_X, map_add, Finsupp.degree_single, pow_add]
    exact sumFin_pow_mul_coeff θ ih l b n

private theorem log_max_one_aeval (θ : 𝓞 F) (Δ : ℤ) {k : ℕ}
    {P : MvPolynomial ι (𝓞 F)} {B : ℝ} (h6 : P.totalDegree ≤ k)
    (hB : ∀ a, Real.log (max 1 (house ((P.coeff a : 𝓞 F) : F))) ≤ B) (n : ι × Fin d →₀ ℕ) :
    Real.log (max 1 (house
        (((aeval (sumFinPow θ d) (sumMem (Δ : 𝓞 F) k P)).coeff n : 𝓞 F) : F))) ≤
      B + k * (Arithmetic2.logPlus Δ + Real.log (addOneMulMaxOne θ d)) := by
  obtain ⟨m, hm⟩ : ∃ m, n.weight (one4 ι d) = m := ⟨_, rfl⟩
  set A := max 1 (house ((P.coeff m : 𝓞 F) : F))
  set D := max 1 |(Δ : ℝ)|
  have hA : 1 ≤ A := le_max_left _ _
  have hD : 1 ≤ D := le_max_left _ _
  have hE : 1 ≤ addOneMulMaxOne θ d := one_le_addOne θ
  have hbound : house (((aeval (sumFinPow θ d) (sumMem (Δ : 𝓞 F) k P)).coeff n : 𝓞 F) :
      F) ≤ A * D ^ k * addOneMulMaxOne θ d ^ k := by
    rw [aeval_sumFin_sumMem_coeff, hm]
    rcases eq_or_ne (P.coeff m) 0 with h | h
    · simp only [h, zero_mul]
      simpa [house] using by positivity
    have h8 : m.degree ≤ k := (le_totalDegree (mem_support_iff.2 h)).trans h6
    push_cast
    refine (house_mul_le _ _).trans (mul_le_mul ((house_mul_le _ _).trans
      (mul_le_mul (le_max_right _ _) ?_ (house_nonneg _) (by positivity)))
      ((aeval_sumFin_monomial_one θ m n).trans (pow_le_pow_right₀ hE h8))
      (house_nonneg _) (by positivity))
    rw [house_pow]
    exact (pow_le_pow_left₀ (house_nonneg _) (by simp [D]) _).trans
      (pow_le_pow_right₀ hD (Nat.sub_le _ _))
  calc Real.log (max 1 _) ≤ Real.log (A * D ^ k * addOneMulMaxOne θ d ^ k) :=
        Real.log_le_log (by positivity) (max_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hD)) (one_le_pow₀ hE)) hbound)
    _ = Real.log A + k * Arithmetic2.logPlus Δ + k * Real.log (addOneMulMaxOne θ d) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_pow, Real.log_pow, Arithmetic2.logPlus]
    _ ≤ B + k * (Arithmetic2.logPlus Δ + Real.log (addOneMulMaxOne θ d)) := by linarith [hB m]

end Substitution

theorem mvPolynomial_fin_totalDegree_le {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F}
    {f : Polynomial ℤ} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} (hT : Finrank_eqFinrankEq F d θ f Δ co)
    (k : ℕ) {ι κ : Type} (ρ : κ → MvPolynomial ι (𝓞 F)) (B : ℝ)
    (h6 : ∀ i, (ρ i).totalDegree ≤ k)
    (hcoeff : ∀ i a, Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ B) :
    ∃ ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ, (∀ q, (ρ' q).totalDegree ≤ k) ∧
      (∀ q a, Arithmetic2.logPlus ((ρ' q).coeff a) ≤ B + mulAddPowMulAdd d k * Arithmetic2.NSFactPrimeField.oneAddLog4 F) ∧
      ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
          (sumMem (Δ : 𝓞 F) (k + 1) (ρ i)) := by
  classical
  have hL : 1 ≤ Arithmetic2.NSFactPrimeField.oneAddLog4 F := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this, show Arithmetic2.NSFactPrimeField.oneAddLog4 F = 1 + Real.log |(discr F : ℝ)| from
        rfl]
  have hC : (k * mulAddOnePowDef d + k * d + k * d * mulAddOnePowDef d +
      mulAddOnePowDef d : ℝ) ≤ mulAddPowMulAdd d k := by
    unfold mulAddOnePowDef mulAddPowMulAdd
    exact_mod_cast (by ring_nf; omega)
  have hE : Real.log (addOneMulMaxOne θ d) ≤ d + d * (mulAddOnePowDef d *
      Arithmetic2.NSFactPrimeField.oneAddLog4 F) := by
    unfold addOneMulMaxOne
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < d + 1 by positivity),
      mul_le_mul_of_nonneg_left hT.logMaxOneLeMulAdd (Nat.cast_nonneg d)]
  let T (i : κ) := aeval (sumFinPow θ d) (sumMem (Δ : 𝓞 F) k (ρ i))
  obtain ⟨ρ', h8⟩ : ∃ ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ,
      ∀ q n, (ρ' q).coeff n = co ((T q.1).coeff n) q.2 :=
    ⟨fun q => ∑ n ∈ (T q.1).support, monomial n (co ((T q.1).coeff n) q.2), fun q n => by
      by_cases h : (T q.1).coeff n = 0 <;> simp [coeff_monomial, h]⟩
  refine ⟨ρ', fun q => ?_, fun q n => ?_, fun i => ?_⟩
  · refine Finset.sup_le fun n hn => ?_
    have h9 : (T q.1).coeff n ≠ 0 := fun h => mem_support_iff.1 hn (by simp [h8, h])
    rw [aeval_sumFin_sumMem_coeff] at h9
    change n.degree ≤ k
    rw [← weight_one_degree_eq]
    exact (le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul (left_ne_zero_of_mul h9)))).trans
      (h6 q.1)
  · rw [h8]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc Arithmetic2.logPlus (co ((T q.1).coeff n) q.2)
        ≤ B + k * (Arithmetic2.logPlus Δ + Real.log (addOneMulMaxOne θ d)) + mulAddOnePowDef d *
            Arithmetic2.NSFactPrimeField.oneAddLog4 F :=
          by linarith [hT.field74 ((T q.1).coeff n) q.2,
            log_max_one_aeval θ Δ (h6 q.1) (hcoeff q.1) n]
      _ ≤ B + (k * mulAddOnePowDef d + k * d + k * d * mulAddOnePowDef d +
          mulAddOnePowDef d) * Arithmetic2.NSFactPrimeField.oneAddLog4 F := by
          nlinarith [mul_le_mul_of_nonneg_left (add_le_add hT.logPlusLeMulAdd hE) hk,
            mul_le_mul_of_nonneg_left hL (mul_nonneg hk (Nat.cast_nonneg d))]
      _ ≤ B + mulAddPowMulAdd d k * Arithmetic2.NSFactPrimeField.oneAddLog4 F := by gcongr
  · change _ = aeval (sumFinPow θ d) _
    rw [sumMem_add_one_eq _ (h6 i), map_mul, aeval_C, algebraMap_eq]
    refine MvPolynomial.ext _ _ fun n => ?_
    rw [coeff_C_mul, hT.mul_eq_sum_mem, coeff_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [coeff_C_mul, coeff_map, h8, eq_intCast, zsmul_eq_mul, mul_comm]

end ExplicitBounds2.NSOneLeOne
