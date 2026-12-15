import Arithmetic.ExplicitBounds.Curves.IsLtDefRenameEq
import Arithmetic.ExplicitBounds.Curves.MemSpanFieldPow
import Arithmetic.ExplicitBounds.Curves.PderivOneEqPderivOne
import Arithmetic.ExplicitBounds.MvPolynomialEqSumMul

noncomputable section
namespace ExplicitBounds2.Curves
open MvPolynomial

section Helpers
variable {K : Type} [Field K]

private theorem rename_zero_fin_eq (Δ : MvPolynomial (Fin 2) K) :
    fn146 K (rename ![(0 : Fin 3), 2] Δ) =
      rename (fun i => (![(0 : Fin 3), 2] i, (0 : Fin 2))) Δ := by
  change rename (fun j => (j, (0 : Fin 2))) (rename ![(0 : Fin 3), 2] Δ) = _
  rw [rename_rename]
  rfl

private theorem pderivOne_rename_zero_fin (p : ℕ) (Δ : MvPolynomial (Fin 2) K) :
    pderivOneFin p K (fn146 K (rename ![(0 : Fin 3), 2] Δ)) = 0 := by
  classical
  refine derivation_eq_zero_of_forall_mem_vars fun v fn94 => ?_
  rw [rename_zero_fin_eq] at fn94
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ fn94)
  fin_cases i <;> simp [pderivOne_eq_pderiv_one, pderiv_X]

private theorem rename_zero_fin_isWeightedHomogeneous (a p : ℕ) {Δ : MvPolynomial (Fin 2) K}
    {δ : ℕ} (hΔ : Δ.IsHomogeneous δ) :
    (fn146 K (rename ![(0 : Fin 3), 2] Δ)).IsWeightedHomogeneous (eqZeroOneMulOne a p) δ := by
  classical
  rw [rename_zero_fin_eq]
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← hΔ hu, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun v c => c • eqZeroOneMulOne a p v)
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun i _ => ?_
  fin_cases i <;> simp [eqZeroOneMulOne, oneDefEqZero]

end Helpers

private theorem mul_mulPow_add_one (p a M : ℕ) (ha : 1 ≤ a) :
    p * (mulPowMulAdd a (M + 1) + 1) ≤
      (mulAddDef p a (M + 1) + addMulSub p (M + 1)) *
        mulPowDefEqMul a (M + 1) := by
  have hk : p ≤ 4 * (M + 1) * addMulSub p (M + 1) := by
    have h := Nat.lt_div_mul_add (a := p + 4 * (M + 1) - 1) (show 0 < 4 * (M + 1) by omega)
    rw [addMulSub]
    generalize (p + 4 * (M + 1) - 1) / (4 * (M + 1)) = q at h ⊢
    generalize hs : q * (4 * (M + 1)) = s at h
    rw [mul_comm, hs]
    omega
  simp only [mulPowMulAdd, mulAddDef, mulPowDefEqMul, Nat.add_sub_cancel]
  nlinarith [Nat.mul_le_mul_right (2 * a * (M + 1)) hk]

theorem isWeightedHomogeneous_eqZero_mul_mulPow {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {a N δ : ℕ}
    {field7 powMulField Q : mvPolynomialFinDefEqGtCommRing K} {Δ : MvPolynomial (Fin 2) K} (ha : 1 ≤ a) (hN : 1 ≤ N)
    (hg : pderivOneFin p K field7 ≠ 0) (hw1 : pderivOneFin p K powMulField = -(field7 ^ (p - 1) * pderivOneFin p K field7))
    (h6 : (pderivOneFin p K field7).IsWeightedHomogeneous (eqZeroOneMulOne a p) (a * (N - 1)))
    (h8 : field7.IsWeightedHomogeneous (eqZeroOneMulOne a p) (a * N))
    (h9 : powMulField.IsWeightedHomogeneous (eqZeroOneMulOne a p) (p * (a * N)))
    (hQ : Q.IsWeightedHomogeneous (eqZeroOneMulOne a p) (mulAddDef p a N))
    (hΔ : Δ.IsHomogeneous δ)
    (hmem : fn146 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ p * Q ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (mulAddDef p a N + addMulSub p N), field7,
        powMulField}) :
    ∃ P A m2 m3 : mvPolynomialFinDefEqGtCommRing K, P.IsWeightedHomogeneous (eqZeroOneMulOne a p) (p
      * mulPowMulAdd a N) ∧
      (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ field7 = 0 →
        MvPolynomial.eval ξ P = MvPolynomial.eval ξ (pderivOneFin p K field7) ^ (2 * p) *
          MvPolynomial.eval ξ Q ^ mulPowDefEqMul a N) ∧
      fn146 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ (p * mulPowDefEqMul a N) * P =
        A * MvPolynomial.X (0, 0) ^ (p * (mulPowMulAdd a N + 1)) + m2 * field7 ^ p + m3 * powMulField ∧
      A.IsWeightedHomogeneous (eqZeroOneMulOne a p)
        (p * (mulPowDefEqMul a N * δ + mulPowMulAdd a N) - p * (mulPowMulAdd a N + 1)) ∧
      m2.IsWeightedHomogeneous (eqZeroOneMulOne a p)
        (p * (mulPowDefEqMul a N * δ + mulPowMulAdd a N) - p * (a * N)) ∧
      m3.IsWeightedHomogeneous (eqZeroOneMulOne a p)
        (p * (mulPowDefEqMul a N * δ + mulPowMulAdd a N) - p * (a * N)) := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hL : pderivOneFin p K (fn146 K (rename ![(0 : Fin 3), 2] Δ) ^
      (p * mulPowDefEqMul a (M + 1))) = 0 := by
    rw [Derivation.leibniz_pow, pderivOne_rename_zero_fin, smul_zero, smul_zero]
  have hX : ∀ k, pderivOneFin p K (X ((0 : Fin 3), (0 : Fin 2)) ^ k) = 0 := fun k => by
    simp [Derivation.leibniz_pow, pderivOne_eq_pderiv_one, pderiv_X]
  have h10 : (powMulAddSumMem p (pderivOneFin p K) (pderivOneFin p K field7) field7
      (Q ^ mulPowDefEqMul a (M + 1))).IsWeightedHomogeneous (eqZeroOneMulOne a p)
        (p * mulPowMulAdd a (M + 1)) := by
    have h11 : field7.IsWeightedHomogeneous (fun v => (eqZeroOneMulOne a p v : ℤ))
        (((a * (M + 1 - 1) : ℕ) : ℤ) + a) := by
      convert (isWeightedHomogeneous_eq_gt_iff _ _ _).2 h8 using 1
      push_cast [Nat.add_sub_cancel]
      ring
    have h := powMul_pderivOne_field_isWeightedHomogeneous hp a ((isWeightedHomogeneous_eq_gt_iff _ _ _).2 h6)
      h11 ((isWeightedHomogeneous_eq_gt_iff _ _ _).2 (hQ.pow (mulPowDefEqMul a (M + 1))))
    rw [← isWeightedHomogeneous_eq_gt_iff]
    convert h using 1
    simp only [mulPowMulAdd, mulAddDef, smul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring
  have h14 : ∀ ξ : Fin 3 × Fin 2 → K, eval ξ field7 = 0 →
      eval ξ (powMulAddSumMem p (pderivOneFin p K) (pderivOneFin p K field7) field7 (Q ^ mulPowDefEqMul a (M + 1))) =
        eval ξ (pderivOneFin p K field7) ^ (2 * p) * eval ξ Q ^ mulPowDefEqMul a (M + 1) := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1
      (powMul_field_sub_pow (pderivOneFin p K) p (pderivOneFin p K field7) field7 (Q ^ mulPowDefEqMul a (M + 1)))
    have h := congrArg (eval ξ) hr
    simp only [map_mul, map_sub, map_pow, hξ, mul_zero] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, h15⟩ := Ideal.mem_span_insert.1 hmem
  have hdiff : (fn146 K (rename ![(0 : Fin 3), 2] Δ) ^ p * Q) ^ mulPowDefEqMul a (M + 1) -
      (α * X ((0 : Fin 3), (0 : Fin 2)) ^ (mulAddDef p a (M + 1) +
        addMulSub p (M + 1))) ^ mulPowDefEqMul a (M + 1) ∈ Ideal.span {field7, powMulField} :=
    Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ _) (by rwa [h15, add_sub_cancel_left])
  obtain ⟨m2, m3, hE⟩ := Ideal.mem_span_pair.1 hdiff
  have f3 : fn146 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * mulPowDefEqMul a (M + 1)) *
      powMulAddSumMem p (pderivOneFin p K) (pderivOneFin p K field7) field7 (Q ^ mulPowDefEqMul a (M + 1)) =
      X ((0 : Fin 3), (0 : Fin 2)) ^ ((mulAddDef p a (M + 1) +
        addMulSub p (M + 1)) * mulPowDefEqMul a (M + 1)) *
          powMulAddSumMem p (pderivOneFin p K) (pderivOneFin p K field7) field7 (α ^ mulPowDefEqMul a (M + 1)) +
        (powMulAddSumMem p (pderivOneFin p K) (pderivOneFin p K field7) field7 (field7 * m2) +
          powMulAddSumMem p (pderivOneFin p K) (pderivOneFin p K field7) field7 (powMulField * m3)) := by
    rw [← powMul_field_mul_eq _ _ _ _ hL, ← powMul_field_mul_eq _ _ _ _ (hX _),
      ← powMul_field_add_eq, ← powMul_field_add_eq]
    congr 1
    rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    linear_combination -hE
  set I := Ideal.span (Set.range
    ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (mulPowMulAdd a (M + 1) + 1)), field7 ^ p, powMulField])
  have h0 : X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (mulPowMulAdd a (M + 1) + 1)) ∈ I :=
    Ideal.subset_span ⟨0, rfl⟩
  have h1 : Ideal.span {field7 ^ p, powMulField} ≤ I :=
    Ideal.span_le.2 (Set.insert_subset_iff.2 ⟨Ideal.subset_span ⟨1, rfl⟩,
      Set.singleton_subset_iff.2 (Ideal.subset_span ⟨2, rfl⟩)⟩)
  have f4 : fn146 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * mulPowDefEqMul a (M + 1)) *
      powMulAddSumMem p (pderivOneFin p K) (pderivOneFin p K field7) field7 (Q ^ mulPowDefEqMul a (M + 1)) ∈ I := by
    rw [f3]
    refine add_mem (Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (pow_dvd_pow _
      (mul_mulPow_add_one p a M ha)) h0)) (add_mem ?_ (h1 ?_))
    · exact h1 (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
        (powMul_field_mul_mem _ p _ field7 m2 rfl))
    · exact powMul_field_powMul_mul _ p _ field7 powMulField m3 hw1
  have h16 : ∀ i, (![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (mulPowMulAdd a (M + 1) + 1)),
      field7 ^ p, powMulField] i).IsWeightedHomogeneous (eqZeroOneMulOne a p)
        (![p * (mulPowMulAdd a (M + 1) + 1), p * (a * (M + 1)), p * (a * (M + 1))] i) := by
    intro i
    fin_cases i
    · simpa [eqZeroOneMulOne, oneDefEqZero] using
        (isWeightedHomogeneous_X K (eqZeroOneMulOne a p) ((0 : Fin 3), (0 : Fin 2))).pow
          (p * (mulPowMulAdd a (M + 1) + 1))
    · simpa using h8.pow p
    · exact h9
  have hLP := ((rename_zero_fin_isWeightedHomogeneous a p hΔ).pow
    (p * mulPowDefEqMul a (M + 1))).mul h10
  rw [smul_eq_mul, mul_assoc, ← mul_add] at hLP
  obtain ⟨c, hc, x2⟩ := mvPolynomial_eq_sum_mul _ _ _ h16 hLP f4
  refine ⟨_, c 0, c 1, c 2, h10, h14, ?_, (x2 0).1, (x2 1).1, (x2 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end ExplicitBounds2.Curves
