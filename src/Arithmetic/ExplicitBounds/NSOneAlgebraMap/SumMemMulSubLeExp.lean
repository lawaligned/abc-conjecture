import Arithmetic.ExplicitBounds.NSOneAlgebraMap.MulSubMulDerivativeSub
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.SumMemLeAddOnePowMulExp

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

private def CoeffNatDegreeLe (P : (𝓞 K)[X][X]) (d : ℕ) : Prop := ∀ i, (P.coeff i).natDegree ≤ d

omit [NumberField K] in
private lemma CoeffNatDegreeLe.mono {P : (𝓞 K)[X][X]} {a b : ℕ} (h : CoeffNatDegreeLe P a) (hab : a ≤ b) :
    CoeffNatDegreeLe P b :=
  fun i => (h i).trans hab

omit [NumberField K] in
private lemma CoeffNatDegreeLe.mul {P Q : (𝓞 K)[X][X]} {a b : ℕ} (hP : CoeffNatDegreeLe P a) (hQ : CoeffNatDegreeLe Q b) :
    CoeffNatDegreeLe (P * Q) (a + b) := fun j => by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ =>
    (natDegree_mul_le).trans (Nat.add_le_add (hP _) (hQ _))

omit [NumberField K] in
private lemma CoeffNatDegreeLe.aux36 {P Q : (𝓞 K)[X][X]} {d : ℕ} (hP : CoeffNatDegreeLe P d) (hQ : CoeffNatDegreeLe Q d) :
    CoeffNatDegreeLe (P - Q) d := fun i => by
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hP i) (hQ i))

omit [NumberField K] in
private lemma CoeffNatDegreeLe.add {P Q : (𝓞 K)[X][X]} {d : ℕ} (hP : CoeffNatDegreeLe P d) (hQ : CoeffNatDegreeLe Q d) :
    CoeffNatDegreeLe (P + Q) d := fun i => by
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le (hP i) (hQ i))

omit [NumberField K] in
private lemma coeffNat {p : (𝓞 K)[X]} {d : ℕ} (h : p.natDegree ≤ d) : CoeffNatDegreeLe (C p) d :=
    fun i => by
  rw [coeff_C]
  split_ifs
  · exact h
  · simp

omit [NumberField K] in
private lemma coeffNat_zero (m : ℕ) : CoeffNatDegreeLe (m : (𝓞 K)[X][X]) 0 := by
  rw [← map_natCast C m]
  exact coeffNat (natDegree_natCast m).le

omit [NumberField K] in
private lemma coeff_eq_derivative_coeff (P : (𝓞 K)[X][X]) (i : ℕ) : (fn95 P).coeff i =
    derivative (P.coeff i) := by
  rw [fn95, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

omit [NumberField K] in
private lemma natDegree_le_natDegree3 (P : (𝓞 K)[X][X]) : (fn95 P).natDegree ≤ P.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [coeff_eq_derivative_coeff, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), derivative_zero]

omit [NumberField K] in
private lemma CoeffNatDegreeLe.fn95 {P : (𝓞 K)[X][X]} {d : ℕ} (h : CoeffNatDegreeLe P d) : CoeffNatDegreeLe (fn95 P) d :=
    fun i => by
  rw [coeff_eq_derivative_coeff]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h i))

omit [NumberField K] in
private lemma CoeffNatDegreeLe.derivative2 {P : (𝓞 K)[X][X]} {d : ℕ} (h : CoeffNatDegreeLe P d) :
    CoeffNatDegreeLe (derivative P) d := fun i => by
  rw [coeff_derivative, ← C_eq_natCast, ← C_1, ← map_add, mul_comm]
  exact (natDegree_C_mul_le _ _).trans (h _)

omit [NumberField K] in
private lemma eq_derivative (p : (𝓞 K)[X]) : fn95 (C p) = C (derivative p) := by
  rw [fn95, ← monomial_zero_left, sum_monomial_index _ _ (by simp)]
  simp

theorem mulSub_natDegree_le_add (M : Struct30 K δ Λ) (e c k n : ℕ) (A : (𝓞 K)[X][X])
    (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    (mulSubMulDerivativeSub M e c k A).natDegree ≤ n + 6 * δ ^ 3 ∧
      ∀ j, ((mulSubMulDerivativeSub M e c k A).coeff j).natDegree ≤ n + 6 * δ ^ 3 := by
  obtain ⟨hg, hB, hΔ, hR⟩ := M.sized
  have h6 : M.Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (hΔ.2 0).1
  have h8 : M.R.natDegree ≤ 2 * δ ^ 3 := by simpa using (hR.2 0).1
  have hδ : δ ≤ δ ^ 3 := by
    rcases Nat.eq_zero_or_pos δ with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) δ
  generalize δ ^ 3 = D at hg hB hΔ hR h6 h8 hδ ⊢
  refine ⟨?_, fun j => ?_⟩
  · have t1 : (C M.Δ * fn95 A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_C _).le ((natDegree_le_natDegree3 A).trans hA)).trans
          (by omega)
    have t2 : (fn95 M.g * M.B * derivative A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le
          ((natDegree_le_natDegree3 M.g).trans M.degree) hB.1)
        ((natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans hA))).trans (by omega)
    have h9 : (((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le (natDegree_C _).le)
        hA).trans (by omega)
    have h10 : (C M.Δ * fn95 A - fn95 M.g * M.B * derivative A -
        ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A).natDegree ≤ n + 6 * D :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le t1 t2)) h9)
    unfold mulSubMulDerivativeSub
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le
          (natDegree_C _).le) h10).trans (by omega)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le
          (natDegree_natCast _).le (natDegree_C _).le) (natDegree_C _).le) hA).trans (by omega)
  · have c3 : CoeffNatDegreeLe A n := hA'
    have hgi : CoeffNatDegreeLe (fn95 M.g) (2 * D) := CoeffNatDegreeLe.fn95 fun i => (hg.2 i).1
    have hBi : CoeffNatDegreeLe M.B (2 * D) := fun i => (hB.2 i).1
    have c4 : CoeffNatDegreeLe (C M.R) (2 * D) := coeffNat h8
    have c5 : CoeffNatDegreeLe (C M.Δ) (2 * D) := coeffNat h6
    have c6 : CoeffNatDegreeLe (C (derivative M.R)) (2 * D) :=
      coeffNat ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h8))
    have c7 : CoeffNatDegreeLe (C (derivative M.Δ)) (2 * D) :=
      coeffNat ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h6))
    have hX : CoeffNatDegreeLe (C M.Δ * fn95 A - fn95 M.g * M.B * derivative A -
        ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A) (n + 4 * D) :=
      (((c5.mul c3.fn95).mono (by omega)).aux36
          (((hgi.mul hBi).mul c3.derivative2).mono (by omega))).aux36
        ((((coeffNat_zero _).mul c7).mul c3).mono (by omega))
    have hK : CoeffNatDegreeLe (mulSubMulDerivativeSub M e c k A) (n + 6 * D) :=
      ((((coeffNat_zero e).mul c4).mul hX).mono (by omega)).add
        (((((coeffNat_zero c).mul c6).mul c5).mul c3).mono (by omega))
    exact hK j

private lemma sumMem_le2 (m : ℕ) : sumMemSupportSumMem (m : (𝓞 K)[X][X]) ≤ m := by
  induction m with
  | zero => simp [sumMemSupportSumMem]
  | succ m ih =>
    have h1 : sumMemSupportSumMem (1 : (𝓞 K)[X][X]) ≤ 1 := by simpa using sumMem_pow_le_sumMem_pow (0 : (𝓞 K)[X][X]) 0
    push_cast
    exact (sumMem_add_le_sumMem_add_sumMem4 _ _).trans (add_le_add ih h1)

private lemma sumMem_sub_eq_sumMem5 (P : (𝓞 K)[X][X]) : sumMemSupportSumMem (-P) = sumMemSupportSumMem P := by
  simp [sumMemSupportSumMem, house]

private lemma sumMem_sub_le_sumMem_add_sumMem (P Q : (𝓞 K)[X][X]) : sumMemSupportSumMem (P - Q) ≤ sumMemSupportSumMem P + sumMemSupportSumMem Q := by
  rw [sub_eq_add_neg, ← sumMem_sub_eq_sumMem5 Q]
  exact sumMem_add_le_sumMem_add_sumMem4 _ _

private lemma sumMem_derivative_le_mul {p : (𝓞 K)[X]} {m : ℕ} (h : Sized (C p) m Λ) :
    sumMemSupportSumMem (C (derivative p)) ≤ m * ((m + 1) ^ 2 * Real.exp Λ) := by
  rw [← eq_derivative]
  exact (sumMem_sum_eq_gt (C p) m fun i => (h.2 i).1).trans
    (mul_le_mul_of_nonneg_left (sumMem_le_add_one_pow_mul_exp h) (Nat.cast_nonneg _))

theorem sumMem_mulSub_le_exp (M : Struct30 K δ Λ) (hδ : 1 ≤ δ) (e c k n : ℕ) (he : e ≤ δ)
    (hc : c ≤ 2 * δ ^ 4)
    (hk : k ≤ 2 * δ ^ 5) (hn : n ≤ 14 * δ ^ 8) (A : (𝓞 K)[X][X]) (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    sumMemSupportSumMem (mulSubMulDerivativeSub M e c k A) ≤ Real.exp (3 * Λ + 100 * δ) * sumMemSupportSumMem A := by
  obtain ⟨hg, hB, hΔ, hR⟩ := M.sized
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans ((hR.2 0).2 0)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = δ := ⟨_, rfl⟩
  have h6 : 1 ≤ d := by rw [hd]; exact_mod_cast hδ
  have h8 : 0 ≤ d := zero_le_one.trans h6
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (2 * d ^ 3 + 1) ^ 2 * Real.exp Λ := ⟨_, rfl⟩
  have h9 : 1 ≤ Q := by
    rw [hQ]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by nlinarith [one_le_pow₀ (n := 3) h6]))
      (Real.one_le_exp hΛ)
  have h10 : ∀ {P : (𝓞 K)[X][X]}, Sized P (2 * δ ^ 3) Λ → sumMemSupportSumMem P ≤ Q := fun h => by
    have := sumMem_le_add_one_pow_mul_exp h
    push_cast at this
    rwa [← hd, ← hQ] at this
  have h11 : ∀ {p : (𝓞 K)[X]}, Sized (C p) (2 * δ ^ 3) Λ → sumMemSupportSumMem (C (derivative p)) ≤
      2 * d ^ 3 * Q :=
    fun h => by
      have := sumMem_derivative_le_mul h
      push_cast at this
      rwa [← hd, ← hQ] at this
  have ha := zero_le_sumMem10 A
  have x2 := h10 hR
  have x3 := h10 hΔ
  have x4 := h10 hB
  have x5 := h11 hR
  have x6 := h11 hΔ
  have h14 : sumMemSupportSumMem (fn95 M.g) ≤ 2 * d ^ 3 * Q := by
    have := (sumMem_sum_eq_gt M.g _ fun i => (hg.2 i).1).trans
      (mul_le_mul_of_nonneg_left (h10 hg) (Nat.cast_nonneg _))
    push_cast at this
    rwa [← hd] at this
  have inclOfOneDef : sumMemSupportSumMem (fn95 A) ≤ n * sumMemSupportSumMem A := sumMem_sum_eq_gt A n hA'
  have h15 : sumMemSupportSumMem (derivative A) ≤ n * sumMemSupportSumMem A :=
    (sumMem_derivative_le_natDegree_mul_sumMem A).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hA) ha)
  have be : sumMemSupportSumMem (e : (𝓞 K)[X][X]) ≤ d :=
    (sumMem_le2 e).trans (by rw [hd]; exact_mod_cast he)
  have field31 : sumMemSupportSumMem (c : (𝓞 K)[X][X]) ≤ 2 * d ^ 4 :=
    (sumMem_le2 c).trans (by rw [hd]; exact_mod_cast hc)
  have mulZeroSection : sumMemSupportSumMem ((k + 1 : ℕ) : (𝓞 K)[X][X]) ≤ 2 * d ^ 5 + 1 :=
    (sumMem_le2 _).trans (by rw [hd]; push_cast; exact_mod_cast Nat.add_le_add_right hk 1)
  have h16 : (n : ℝ) ≤ 14 * d ^ 8 := by rw [hd]; exact_mod_cast hn
  have hs := zero_le_sumMem10 (K := K)
  have step : sumMemSupportSumMem (mulSubMulDerivativeSub M e c k A) ≤ sumMemSupportSumMem (e : (𝓞 K)[X][X]) * sumMemSupportSumMem (C M.R) *
      (sumMemSupportSumMem (C M.Δ) * sumMemSupportSumMem (fn95 A) + sumMemSupportSumMem (fn95 M.g) * sumMemSupportSumMem M.B * sumMemSupportSumMem
          (derivative A) +
        sumMemSupportSumMem ((k + 1 : ℕ) : (𝓞 K)[X][X]) * sumMemSupportSumMem (C (derivative M.Δ)) * sumMemSupportSumMem A) +
      sumMemSupportSumMem (c : (𝓞 K)[X][X]) * sumMemSupportSumMem (C (derivative M.R)) * sumMemSupportSumMem
          (C M.Δ) * sumMemSupportSumMem A := by
    unfold mulSubMulDerivativeSub
    refine (sumMem_add_le_sumMem_add_sumMem4 _ _).trans (add_le_add ?_ ?_)
    · refine (sumMem_mul_le_sumMem_mul_sumMem4 _ _).trans (mul_le_mul (sumMem_mul_le_sumMem_mul_sumMem4 _ _) ?_ (hs _)
        (mul_nonneg (hs _) (hs _)))
      refine (sumMem_sub_le_sumMem_add_sumMem _ _).trans (add_le_add ((sumMem_sub_le_sumMem_add_sumMem _ _).trans (add_le_add
        (sumMem_mul_le_sumMem_mul_sumMem4 _ _) ((sumMem_mul_le_sumMem_mul_sumMem4 _ _).trans
            (mul_le_mul_of_nonneg_right (sumMem_mul_le_sumMem_mul_sumMem4 _ _)
        (hs _))))) ((sumMem_mul_le_sumMem_mul_sumMem4 _ _).trans
            (mul_le_mul_of_nonneg_right (sumMem_mul_le_sumMem_mul_sumMem4 _ _) (hs _))))
    · exact (sumMem_mul_le_sumMem_mul_sumMem4 _ _).trans (mul_le_mul_of_nonneg_right ((sumMem_mul_le_sumMem_mul_sumMem4 _ _).trans
        (mul_le_mul_of_nonneg_right (sumMem_mul_le_sumMem_mul_sumMem4 _ _) (hs _))) (hs _))
  have h17 : sumMemSupportSumMem (mulSubMulDerivativeSub M e c k A) ≤ (d * Q * (Q * n + 2 * d ^ 3 * Q * Q * n +
      (2 * d ^ 5 + 1) * (2 * d ^ 3 * Q)) + 2 * d ^ 4 * (2 * d ^ 3 * Q) * Q) * sumMemSupportSumMem A := by
    have h18 : 0 ≤ Q := zero_le_one.trans h9
    have x7 := mul_le_mul be x2 (hs _) h8
    have hX1 := mul_le_mul x3 inclOfOneDef (hs _) h18
    have hX2 := mul_le_mul (mul_le_mul h14 x4 (hs _) (by positivity)) h15 (hs _) (by positivity)
    have x8 := mul_le_mul_of_nonneg_right (mul_le_mul mulZeroSection x6 (hs _) (by positivity)) ha
    have hY := mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul field31 x5 (hs _) (by positivity)) x3 (hs _)
      (by positivity)) ha
    refine step.trans (le_of_le_of_eq (add_le_add
        (mul_le_mul x7 (add_le_add (add_le_add hX1 hX2) x8)
      (add_nonneg (add_nonneg (mul_nonneg (hs _) (hs _))
          (mul_nonneg (mul_nonneg (hs _) (hs _)) (hs _)))
        (mul_nonneg (mul_nonneg (hs _) (hs _)) ha)) (by positivity)) hY) (by ring))
  have key : d * Q * (Q * n + 2 * d ^ 3 * Q * Q * n + (2 * d ^ 5 + 1) * (2 * d ^ 3 * Q)) +
      2 * d ^ 4 * (2 * d ^ 3 * Q) * Q ≤ 52 * d ^ 12 * Q ^ 3 := by
    have h18 : 0 ≤ Q := zero_le_one.trans h9
    have f1 : d ^ 9 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ h6 (by norm_num))
      (pow_le_pow_right₀ h9 (by norm_num)) (by positivity) (by positivity)
    have f2 : d ^ 4 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ h6 (by norm_num))
      (pow_le_pow_right₀ h9 (by norm_num)) (by positivity) (by positivity)
    have h19 : d ^ 7 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ h6 (by norm_num))
      (pow_le_pow_right₀ h9 (by norm_num)) (by positivity) (by positivity)
    have x9 := mul_le_mul_of_nonneg_left h16 (by positivity : (0 : ℝ) ≤ d * Q ^ 2)
    have x10 := mul_le_mul_of_nonneg_left h16 (by positivity : (0 : ℝ) ≤ d ^ 4 * Q ^ 3)
    nlinarith [f1, f2, h19, x9, x10]
  have h20 : 52 * d ^ 12 * Q ^ 3 ≤ Real.exp (3 * Λ + 100 * δ) := by
    have h3 : 2 * d ^ 3 + 1 ≤ 3 * d ^ 3 := by nlinarith [one_le_pow₀ (n := 3) h6]
    have hE : Real.exp (3 * Λ + 100 * d) = Real.exp Λ ^ 3 * Real.exp d ^ 100 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
    have h22 : d + 1 ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
    have h24 : 37908 * d ^ 30 ≤ Real.exp d ^ 100 := by
      calc 37908 * d ^ 30 ≤ 2 ^ 70 * d ^ 30 := by gcongr; norm_num
        _ ≤ (d + 1) ^ 70 * (d + 1) ^ 30 := by gcongr <;> linarith
        _ = (d + 1) ^ 100 := by ring
        _ ≤ Real.exp d ^ 100 := by gcongr
    calc 52 * d ^ 12 * Q ^ 3 = 52 * d ^ 12 * (2 * d ^ 3 + 1) ^ 6 * Real.exp Λ ^ 3 := by
          rw [hQ]; ring
      _ ≤ 52 * d ^ 12 * (3 * d ^ 3) ^ 6 * Real.exp Λ ^ 3 := by gcongr
      _ = 37908 * d ^ 30 * Real.exp Λ ^ 3 := by ring
      _ ≤ Real.exp d ^ 100 * Real.exp Λ ^ 3 := by gcongr
      _ = Real.exp (3 * Λ + 100 * δ) := by rw [← hd, hE]; ring
  exact h17.trans (mul_le_mul_of_nonneg_right (key.trans h20) ha)

end ExplicitBounds2.NSOneAlgebraMap
