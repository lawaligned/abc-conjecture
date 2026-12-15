import Arithmetic.ExplicitBounds.Zero.HeightResidueShort

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Polynomial

section norm
variable {σ : Type}

private def sumMemSupportCoeffNatAbs2 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem sumMem_add_le_sumMem (P Q : MvPolynomial σ ℤ) :
    sumMemSupportCoeffNatAbs2 (P + Q) ≤ sumMemSupportCoeffNatAbs2 P + sumMemSupportCoeffNatAbs2 Q := by
  classical
  have hP : sumMemSupportCoeffNatAbs2 P = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  have hQ : sumMemSupportCoeffNatAbs2 Q = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  calc sumMemSupportCoeffNatAbs2 (P + Q) = ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_subset MvPolynomial.support_add fun a _ ha => by
          rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = sumMemSupportCoeffNatAbs2 P + sumMemSupportCoeffNatAbs2 Q := by rw [Finset.sum_add_distrib, hP, hQ]

private theorem sumMem_sum_mem_le_sum_mem_sumMem {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sumMemSupportCoeffNatAbs2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sumMemSupportCoeffNatAbs2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sumMemSupportCoeffNatAbs2]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (sumMem_add_le_sumMem _ _).trans (Nat.add_le_add_left ih _)

private theorem sumMem_monomial_natAbs (d : σ →₀ ℕ) (r : ℤ) :
    sumMemSupportCoeffNatAbs2 (MvPolynomial.monomial d r) = r.natAbs := by
  classical
  by_cases h : r = 0 <;> simp [sumMemSupportCoeffNatAbs2, MvPolynomial.support_monomial, h]

private theorem sumMem_mvPolynomial_eq_natAbs2 (r : ℤ) :
    sumMemSupportCoeffNatAbs2 (MvPolynomial.C r : MvPolynomial σ ℤ) = r.natAbs := by
  rw [MvPolynomial.C_apply, sumMem_monomial_natAbs]

private theorem sumMem_one_mvPolynomial_eq_one2 : sumMemSupportCoeffNatAbs2 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← MvPolynomial.C_1, sumMem_mvPolynomial_eq_natAbs2]
  rfl

private theorem sumMem_mvPolynomial_eq (n : ℕ) : sumMemSupportCoeffNatAbs2 (n : MvPolynomial σ ℤ) = n := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ), sumMem_mvPolynomial_eq_natAbs2, Int.natAbs_natCast]

private theorem sumMem_sub_eq_sumMem3 (P : MvPolynomial σ ℤ) : sumMemSupportCoeffNatAbs2 (-P) = sumMemSupportCoeffNatAbs2 P := by
  simp [sumMemSupportCoeffNatAbs2, MvPolynomial.support_neg]

private theorem sumMem_mul_le_sumMem_mul_sumMem (P Q : MvPolynomial σ ℤ) :
    sumMemSupportCoeffNatAbs2 (P * Q) ≤ sumMemSupportCoeffNatAbs2 P * sumMemSupportCoeffNatAbs2 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [MvPolynomial.monomial_mul_monomial]
  rw [h]
  refine (sumMem_sum_mem_le_sum_mem_sumMem _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => sumMem_sum_mem_le_sum_mem_sumMem _ _).trans_eq ?_
  simp only [sumMem_monomial_natAbs, Int.natAbs_mul]
  rw [sumMemSupportCoeffNatAbs2, sumMemSupportCoeffNatAbs2, Finset.sum_mul_sum]

private theorem sumMem_prod_mem_le_prod_mem_sumMem3 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sumMemSupportCoeffNatAbs2 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, sumMemSupportCoeffNatAbs2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, sumMem_one_mvPolynomial_eq_one2]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (sumMem_mul_le_sumMem_mul_sumMem _ _).trans (Nat.mul_le_mul_left _ ih)

end norm

section Sec82
variable (N : ℕ)

private def ltEqOne (j : ℕ) : MvPolynomial (Fin N) ℤ :=
  if h : j < N then MvPolynomial.X ⟨j, h⟩ else if j = N then 1 else 0

private def leSubZero (j : ℕ) : MvPolynomial (Fin N) ℤ := if j ≤ N then ltEqOne N (N - j) else 0

private def absZeroEq5 : ℕ → MvPolynomial (Fin N) ℤ
  | 0 => N
  | m + 1 => -((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * leSubZero N (m + 1) -
      ∑ i ∈ Finset.range m, leSubZero N (i + 1) * absZeroEq5 (m - i)

private def sumFinImpFinAdd (E : ℕ) : MvPolynomial (Fin N) ℤ :=
  ∑ f : Fin E → Fin (N + 1),
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * ltEqOne N (f t + 1)) *
      absZeroEq5 N (∑ t, ((f t : ℕ) + 1))

end Sec82

section evaluation
variable {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S)

private theorem prod_sub_coeff_eq {k : ℕ} (hk : k ≤ N) :
    (∏ i, (X - C (ε i))).coeff k =
      (-1) ^ (N - k) * (Finset.univ.val.map ε).esymm (N - k) := by
  have h : ∏ i, (X - C (ε i)) = ((Finset.univ.val.map ε).map fun t => X - C t).prod := by
    rw [Multiset.map_map]
    rfl
  rw [h, Multiset.prod_X_sub_C_coeff _ (by simpa using hk)]
  simp

private theorem prod_sub_natDegree_le : (∏ i, (X - C (ε i))).natDegree ≤ N :=
  (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun i _ => natDegree_X_sub_C_le (ε i)).trans (by simp)

private theorem aeval_fin_eq_gt_prod_sub_coeff (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (ltEqOne N j) =
      (∏ i, (X - C (ε i))).coeff j := by
  unfold ltEqOne
  split_ifs with h h'
  · simp
  · subst h'
    rw [prod_sub_coeff_eq ε le_rfl]
    simp
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt
      ((prod_sub_natDegree_le ε).trans_lt (by omega))]

private theorem map_esymm_eq_zero {j : ℕ} (hj : N < j) : (Finset.univ.val.map ε).esymm j = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simpa using hj)]
  simp

private theorem aeval_fin_eq_gt4 (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (leSubZero N j) =
      (-1) ^ j * (Finset.univ.val.map ε).esymm j := by
  unfold leSubZero
  split_ifs with h
  · rw [aeval_fin_eq_gt_prod_sub_coeff, prod_sub_coeff_eq ε (Nat.sub_le N j), Nat.sub_sub_self h]
  · rw [map_zero, map_esymm_eq_zero ε (by omega), mul_zero]

private theorem sum_mem_antidiagonal_add {M : Type} [AddCommMonoid M] (m : ℕ) (F : ℕ × ℕ → M) :
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (m + 1) with a.1 ∈ Set.Ioo 0 (m + 1), F a =
      ∑ i ∈ Finset.range m, F (i + 1, m - i) := by
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ']
  simp only [Set.mem_Ioo, lt_self_iff_false, false_and, and_false, ite_false, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Finset.mem_range.mp hi]

private theorem sum_pow_add_one (m : ℕ) :
    ∑ i, ε i ^ (m + 1) =
      -((m + 1 : ℕ) : S) * ((-1) ^ (m + 1) * (Finset.univ.val.map ε).esymm (m + 1)) -
        ∑ i ∈ Finset.range m,
          (-1) ^ (i + 1) * (Finset.univ.val.map ε).esymm (i + 1) * ∑ l, ε l ^ (m - i) := by
  have h := congrArg (MvPolynomial.aeval ε)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℤ (m + 1) m.succ_pos)
  rw [sum_mem_antidiagonal_add] at h
  simp only [MvPolynomial.psum, map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast,
    MvPolynomial.aeval_X, MvPolynomial.aeval_esymm_eq_multiset_esymm] at h
  rw [h]
  ring

private theorem aeval_fin_eq_gt3 (k : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (absZeroEq5 N k) =
      ∑ i, ε i ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [absZeroEq5]
    | succ m =>
      rw [absZeroEq5, sum_pow_add_one ε m]
      simp only [map_sub, map_mul, map_neg, map_natCast, map_sum, aeval_fin_eq_gt4]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih (m - i) (by omega)]

private theorem weight_eq_sum_mul (j : Fin N) :
    NSCommRingFin.derivativeProdSub ε j = ∑ n : Fin (N + 1), (((n : ℕ) + 1 : ℕ) : S) *
      (∏ i, (X - C (ε i))).coeff ((n : ℕ) + 1) * ε j ^ ((n : ℕ) + 1) := by
  have hd : (derivative (∏ i, (X - C (ε i)))).natDegree < N + 1 :=
    (natDegree_derivative_le _).trans_lt (by have := prod_sub_natDegree_le ε; omega)
  rw [NSCommRingFin.derivativeProdSub, eval_eq_sum_range' hd, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_derivative]
  push_cast
  ring

private theorem commRing_sumFin (E : ℕ) : NSCommRingFin.CommRingFinImp E (sumFinImpFinAdd N
    E) := by
  intro S _ ε
  simp only [sumFinImpFinAdd, map_sum, map_mul, map_prod, map_natCast, aeval_fin_eq_gt_prod_sub_coeff,
    aeval_fin_eq_gt3, weight_eq_sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.prod_const E, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end evaluation

section le_le
variable (N : ℕ)

private theorem mvPolynomial_fin_totalDegree_eq (n : ℕ) : (n : MvPolynomial (Fin N) ℤ).totalDegree = 0 := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin N) ℤ), MvPolynomial.totalDegree_C]

private theorem ltEq_totalDegree_le_one (j : ℕ) : (ltEqOne N j).totalDegree ≤ 1 := by
  unfold ltEqOne
  split_ifs
  · exact (MvPolynomial.totalDegree_X _).le
  · simp
  · simp

private theorem sumMem_ltEq_le_one (j : ℕ) : sumMemSupportCoeffNatAbs2 (ltEqOne N j) ≤ 1 := by
  unfold ltEqOne
  split_ifs
  · rw [MvPolynomial.X, sumMem_monomial_natAbs]
    rfl
  · rw [sumMem_one_mvPolynomial_eq_one2]
  · simp [sumMemSupportCoeffNatAbs2]

private theorem leSub_totalDegree_le_one (j : ℕ) : (leSubZero N j).totalDegree ≤ 1 := by
  unfold leSubZero
  split_ifs
  · exact ltEq_totalDegree_le_one N _
  · simp

private theorem sumMem_leSub_le_one (j : ℕ) : sumMemSupportCoeffNatAbs2 (leSubZero N j) ≤ 1 := by
  unfold leSubZero
  split_ifs
  · exact sumMem_ltEq_le_one N _
  · simp [sumMemSupportCoeffNatAbs2]

private theorem absZero_totalDegree_le (k : ℕ) : (absZeroEq5 N k).totalDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [absZeroEq5, mvPolynomial_fin_totalDegree_eq]
    | succ m =>
      rw [absZeroEq5]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_neg, mvPolynomial_fin_totalDegree_eq]
        have := leSub_totalDegree_le_one N (m + 1)
        omega
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := leSub_totalDegree_le_one N (i + 1)
        have h2 := ih (m - i) (by omega)
        omega

private theorem sumMem_absZero_le_add (k : ℕ) :
    sumMemSupportCoeffNatAbs2 (absZeroEq5 N k) ≤ (N + 1) * (k + 1).factorial := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [absZeroEq5, sumMem_mvPolynomial_eq]
    | succ m =>
      have hsum : sumMemSupportCoeffNatAbs2 (∑ i ∈ Finset.range m, leSubZero N (i + 1) * absZeroEq5 N (m - i)) ≤
          m * ((N + 1) * (m + 1).factorial) := by
        refine (sumMem_sum_mem_le_sum_mem_sumMem _ _).trans ((Finset.sum_le_card_nsmul _ _
          ((N + 1) * (m + 1).factorial) fun i hi => ?_).trans (by simp))
        refine (sumMem_mul_le_sumMem_mul_sumMem _ _).trans ?_
        calc sumMemSupportCoeffNatAbs2 (leSubZero N (i + 1)) * sumMemSupportCoeffNatAbs2 (absZeroEq5 N (m - i))
            ≤ 1 * ((N + 1) * (m - i + 1).factorial) :=
              Nat.mul_le_mul (sumMem_leSub_le_one N _) (ih _ (by omega))
          _ ≤ (N + 1) * (m + 1).factorial := by
              rw [one_mul]
              exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
      have h6 :
          sumMemSupportCoeffNatAbs2 (-((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * leSubZero N (m + 1)) ≤ m + 1 := by
        refine (sumMem_mul_le_sumMem_mul_sumMem _ _).trans ?_
        rw [sumMem_sub_eq_sumMem3, sumMem_mvPolynomial_eq]
        simpa using Nat.mul_le_mul_left (m + 1) (sumMem_leSub_le_one N (m + 1))
      rw [absZeroEq5, sub_eq_add_neg]
      refine (sumMem_add_le_sumMem _ _).trans ?_
      rw [sumMem_sub_eq_sumMem3, Nat.factorial_succ (m + 1)]
      have hf := Nat.self_le_factorial (m + 1)
      generalize (m + 1).factorial = F at hf hsum ⊢
      nlinarith

private theorem prod_add_one_mvPolynomial {E : ℕ} (f : Fin E → Fin (N + 1)) :
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * ltEqOne N (f t + 1)).totalDegree ≤ E ∧
      sumMemSupportCoeffNatAbs2 (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * ltEqOne N (f t + 1)) ≤
        (N + 1) ^ E ∧ ∑ t, ((f t : ℕ) + 1) ≤ E * (N + 1) := by
  refine ⟨(MvPolynomial.totalDegree_finsetProd _ _).trans ?_,
    (sumMem_prod_mem_le_prod_mem_sumMem3 _ _).trans ?_, (Finset.sum_le_card_nsmul _ _ (N + 1) fun t _ => ?_).trans ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ => ?_).trans (by simp)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [mvPolynomial_fin_totalDegree_eq, zero_add]
    exact ltEq_totalDegree_le_one N _
  · refine (Finset.prod_le_pow_card _ _ (N + 1) fun t _ => ?_).trans (by simp)
    refine (sumMem_mul_le_sumMem_mul_sumMem _ _).trans ?_
    rw [sumMem_mvPolynomial_eq]
    have := (f t).isLt
    have := sumMem_ltEq_le_one N ((f t : ℕ) + 1)
    nlinarith
  · exact Nat.succ_le_of_lt (f t).isLt
  · simp

private theorem sumFin_totalDegree_le_add (E : ℕ) :
    (sumFinImpFinAdd N E).totalDegree ≤ E + E * (N + 1) := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun f _ => ?_)
  obtain ⟨h1, -, h3⟩ := prod_add_one_mvPolynomial N f
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have := absZero_totalDegree_le N (∑ t, ((f t : ℕ) + 1))
  omega

private theorem sumMem_sumFin_le_add (E : ℕ) :
    sumMemSupportCoeffNatAbs2 (sumFinImpFinAdd N E) ≤
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) := by
  refine (sumMem_sum_mem_le_sum_mem_sumMem _ _).trans ((Finset.sum_le_card_nsmul _ _
    ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) fun f _ => ?_).trans (by simp))
  obtain ⟨-, h2, h3⟩ := prod_add_one_mvPolynomial N f
  refine (sumMem_mul_le_sumMem_mul_sumMem _ _).trans (Nat.mul_le_mul h2 ?_)
  exact (sumMem_absZero_le_add N _).trans
    (Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.succ_le_succ h3)))

private theorem add_mul_add_one (N E : ℕ) :
    E + E * (N + 1) ≤ (N + E + 2) ^ 5 ∧
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) ≤
        2 ^ (N + E + 2) ^ 5 := by
  have hN : N + 1 ≤ N + E + 2 := by omega
  have hE : E + 1 ≤ N + E + 2 := by omega
  have hA : (N + 1) * E ≤ (N + E + 2) * (N + E + 2) := Nat.mul_le_mul hN (by omega)
  have hK : E * (N + 1) + 1 ≤ (N + E + 2) * (N + E + 2) := by nlinarith
  have h6 : (E * (N + 1) + 1) * (E * (N + 1) + 1) ≤
      (N + E + 2) * (N + E + 2) * ((N + E + 2) * (N + E + 2)) := Nat.mul_le_mul hK hK
  generalize hc : N + E + 2 = c at hN hE hA hK h6 ⊢
  have h8 : 2 ≤ c := by omega
  have h9 : 2 * 2 ≤ c * c := Nat.mul_le_mul h8 h8
  have hcc : 2 * c ≤ c * c := Nat.mul_le_mul_right c h8
  have h10 : 4 * (c * c) ≤ c * c * (c * c) := Nat.mul_le_mul_right (c * c) h9
  have h4 : 2 * (c * c) + c ≤ c * c * (c * c) := by linarith
  have h5 : c * c * (c * c) * 2 ≤ c ^ 5 := by
    have : c ^ 5 = c * c * (c * c) * c := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ h8
  refine ⟨by nlinarith, ?_⟩
  have h2 : ∀ n : ℕ, n ≤ 2 ^ n := fun n => Nat.lt_two_pow_self.le
  calc _ ≤ (2 ^ (N + 1)) ^ E * ((2 ^ (N + 1)) ^ E *
        (2 ^ (N + 1) * (2 ^ (E * (N + 1) + 1)) ^ (E * (N + 1) + 1))) := by
        gcongr
        · exact h2 _
        · exact h2 _
        · exact h2 _
        · exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (h2 _) _)
    _ = 2 ^ ((N + 1) * E + ((N + 1) * E +
        ((N + 1) + (E * (N + 1) + 1) * (E * (N + 1) + 1)))) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ c ^ 5 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private theorem add_pow_le_addPow (a b : ℕ) : (b + 2) ^ 5 ≤ addPowAdd a b := by
  unfold addPowAdd
  calc (b + 2) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by norm_num : 5 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))

private theorem le147 {a : ℕ} {G G' : ℕ → ℕ} (h : Pred28 a G G') (b : ℕ) : G b ≤ G' b := by
  obtain ⟨⟨hmono, x2⟩, x3⟩ := h
  have hle : ∀ x, x ≤ G x := fun x => by
    refine le_trans ?_ (x2 x)
    unfold addPowAdd
    exact (by omega : x ≤ a + x + 2).trans (Nat.le_self_pow (by positivity) _)
  have x4 := hmono.monotone_iterate_of_le_map (hle b)
  calc G b = G^[1] b := rfl
    _ ≤ G^[9] b := x4 (by norm_num : 1 ≤ 9)
    _ ≤ G' b := x3 b

end le_le

theorem HeightResidueShort.predImp_existsMv : PredImpStructure NSAddCardAdd.ExistsMvPolynomialFinBounded2Add := by
  intro a G G' hS N E
  have hG : (N + E + 2) ^ 5 ≤ G' (N + E) :=
    (add_pow_le_addPow a (N + E)).trans ((hS.1.2 (N + E)).trans (le147 hS (N + E)))
  obtain ⟨h6, hnorm⟩ := add_mul_add_one N E
  refine ⟨sumFinImpFinAdd N E, ⟨?_, ?_⟩, commRing_sumFin E⟩
  · exact (sumFin_totalDegree_le_add N E).trans (h6.trans hG)
  · exact (sumMem_sumFin_le_add N E).trans
      (hnorm.trans (Nat.pow_le_pow_right (by norm_num) hG))

end ExplicitBounds2.NS393.Zero4
