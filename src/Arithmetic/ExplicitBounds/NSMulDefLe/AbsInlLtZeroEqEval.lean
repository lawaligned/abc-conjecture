import Arithmetic.ExplicitBounds.NSMulDefLe.UnitFinAbbrev

noncomputable section
namespace ExplicitBounds2.NSMulDefLe
open CoreLib MvPolynomial

section Height

private theorem logPlus_eq_zero {a : ℤ} (h : |(a : ℝ)| ≤ 1) : Arithmetic2.logPlus a = 0 := by
  rw [Arithmetic2.logPlus, max_eq_left h, Real.log_one]

private theorem logPlus_add_le_logPlus (a b : ℤ) : Arithmetic2.logPlus (a + b) ≤ Arithmetic2.logPlus a + Arithmetic2.logPlus b + Real.log 2 := by
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  have ha' := le_max_right 1 |(a : ℝ)|
  have hb' := le_max_right 1 |(b : ℝ)|
  unfold Arithmetic2.logPlus
  rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) two_ne_zero]
  refine Real.log_le_log (by positivity) (max_le (by nlinarith) ?_)
  push_cast
  calc |(a : ℝ) + b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_add_le _ _
    _ ≤ _ := by nlinarith

private theorem logPlus_sub_le_logPlus (a b : ℤ) : Arithmetic2.logPlus (a - b) ≤ Arithmetic2.logPlus a + Arithmetic2.logPlus b + Real.log 2 := by
  have h : Arithmetic2.logPlus (-b) = Arithmetic2.logPlus b := by rw [Arithmetic2.logPlus, Arithmetic2.logPlus, Int.cast_neg, abs_neg]
  rw [sub_eq_add_neg, ← h]
  exact logPlus_add_le_logPlus a (-b)

variable {σ : Type}

private theorem logPlus_mul_mvPolynomial_coeff (i j : σ) (m : σ →₀ ℕ) :
    Arithmetic2.logPlus ((X i * X j : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply logPlus_eq_zero
  rw [coeff_mul_X', coeff_X]
  split_ifs <;> simp

private theorem logPlus_one_mvPolynomial_coeff (m : σ →₀ ℕ) : Arithmetic2.logPlus ((1 : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply logPlus_eq_zero
  rw [coeff_one]
  split_ifs <;> simp

private theorem logPlus_sub_mul_coeff (F : MvPolynomial σ ℤ) (i j : σ) (m : σ →₀ ℕ) :
    Arithmetic2.logPlus ((F - X i * X j).coeff m) ≤ Arithmetic2.logPlus (F.coeff m) + Real.log 2 := by
  have h := logPlus_sub_le_logPlus (F.coeff m) ((X i * X j : MvPolynomial σ ℤ).coeff m)
  rw [logPlus_mul_mvPolynomial_coeff, add_zero] at h
  rwa [coeff_sub]

private theorem logPlus_mul_add_mul (a b c d : σ) (m : σ →₀ ℕ) :
    Arithmetic2.logPlus ((X a * X b + X c * X d - 1 : MvPolynomial σ ℤ).coeff m) ≤ 2 * Real.log 2 := by
  have h1 := logPlus_sub_le_logPlus ((X a * X b + X c * X d : MvPolynomial σ ℤ).coeff m)
    ((1 : MvPolynomial σ ℤ).coeff m)
  have h2 := logPlus_add_le_logPlus ((X a * X b : MvPolynomial σ ℤ).coeff m) ((X c * X d).coeff m)
  rw [logPlus_mul_mvPolynomial_coeff, logPlus_mul_mvPolynomial_coeff] at h2
  rw [logPlus_one_mvPolynomial_coeff] at h1
  rw [coeff_sub]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply] at h1 ⊢
  linarith

private theorem mul_mvPolynomial_totalDegree_le (i j : σ) :
    (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

end Height

section Homogenize
variable {ι φ : Type} {s : ℕ}

private theorem sumMem_eq_sum_mem_support_rename_inl (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) :
    sumMem (φ := φ) (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X inrInlDef ^ (E - Finsupp.weight w a) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

private theorem sumMem_coeff_eq_zero (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ)
    (m : UnitFinAbbrev ι φ s →₀ ℕ) :
    (sumMem w E U).coeff m = 0 ∨ ∃ a, (sumMem w E U).coeff m = U.coeff a := by
  classical
  unfold sumMem
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : ∃ a ∈ U.support, Finsupp.mapDomain Sum.inl a +
      Finsupp.single (inrInlDef : UnitFinAbbrev ι φ s) (E - Finsupp.weight w a) = m
  · obtain ⟨a, ha, rfl⟩ := hm
    refine Or.inr ⟨a, (Finset.sum_eq_single a (fun b _ hba => ite_eq_right fun h => hba ?_)
      (fun h => absurd ha h)).trans (ite_eq_left rfl)⟩
    ext i
    simpa [Finsupp.mapDomain_apply, Sum.inl_injective, inrInlDef, Finsupp.single_apply] using
      congrArg (fun m => m (Sum.inl i)) h
  · exact Or.inl (Finset.sum_eq_zero fun a ha => ite_eq_right fun h => hm ⟨a, ha, h⟩)

private theorem sumMem_eq_totalDegree_le {d : ℕ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ)
    (hU : U.totalDegree ≤ d) : (sumMem (φ := φ) (s := s) w E U).totalDegree ≤ d + E := by
  rw [sumMem_eq_sum_mem_support_rename_inl]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · refine (totalDegree_rename_le _ _).trans ?_
    rw [totalDegree_monomial _ (mem_support_iff.mp ha)]
    exact (le_totalDegree ha).trans hU
  · rw [totalDegree_X_pow]
    exact Nat.sub_le _ _

private theorem supEq_le_mul {B d : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (U : MvPolynomial ι ℤ)
    (hU : U.totalDegree ≤ d) : supEqGtWeightDef w U ≤ B * d := by
  refine Finset.sup_le fun a ha =>
    le_trans ?_ (Nat.mul_le_mul le_rfl ((le_totalDegree ha).trans hU))
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul (hw i) le_rfl

private theorem aeval_eq_gt_mul {R : Type} [CommRing R] (x : ι → R) (T : R) (w : ι → ℕ)
    (a : ι →₀ ℕ) (c : ℤ) :
    aeval (fun i => x i * T ^ w i) (monomial a c) =
      aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply,
    Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul, Finset.prod_pow_eq_pow_sum,
    mul_comm (w _)]
  ring

private theorem aeval_sumMem_eq_pow_mul_aeval {R : Type} [CommRing R] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι ℤ) (x : UnitFinAbbrev ι φ s → R) (y : ι → R)
    (hx : ∀ i, x (Sum.inl i) = y i * x inrInlDef ^ w i)
    (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (sumMem (φ := φ) (s := s) w E U) = x inrInlDef ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x inrInlDef ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [sumMem_eq_sum_mem_support_rename_inl, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, aeval_eq_gt_mul, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Homogenize

private theorem aeval_eq_gt_eq_eval {ι : Type} (z : ι → ℤ) (U : MvPolynomial ι ℤ) :
    aeval (fun i => (z i : ℚ)) U = ((eval z U : ℤ) : ℚ) := by
  induction U using MvPolynomial.induction_on <;> simp [*]

private theorem mulDef_le_add_one_mul_pow {ι : Type} {n k : ℕ} {τ : ι → ℝ} (hτ : ∀ l, τ l ≤ 1 / 4)
    (l : ι) :
    mulDefSupEq n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [mulDefSupEq, Nat.ceil_le, mulAddOneMulPow]
  push_cast
  have h0 : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [hτ l]

section Values

private theorem one_div_pow_mul (q a b E : ℕ) (hq : (q : ℚ) ≠ 0) (z1 : ℤ) :
    (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) ^ E * (z1 : ℚ) -
      (z1 : ℚ) / (q : ℚ) ^ b * ((((q : ℤ) ^ b : ℤ) : ℚ) / (q : ℚ) ^ (a * E)) = 0 := by
  have hb : (q : ℚ) ^ b ≠ 0 := pow_ne_zero _ hq
  rw [Int.cast_one, Int.cast_pow, Int.cast_natCast, div_mul_div_comm,
    mul_comm (z1 : ℚ) ((q : ℚ) ^ b), mul_div_mul_left _ _ hb, div_pow, one_pow, ← pow_mul]
  ring

private theorem pow_mul_pow_add_one_mod_div (q a b : ℕ) (hq : (q : ℚ) ≠ 0) (z1 : ℤ) (hu : z1 ≠ 0) :
    ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % z1 : ℤ) : ℚ) / (q : ℚ) ^ (b + 1) *
        (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) +
      ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1) - (q : ℤ) ^ a * (q : ℤ) ^ (b + 1) % z1) / z1 : ℤ) : ℚ) /
        (q : ℚ) ^ (a + 1) * ((z1 : ℚ) / (q : ℚ) ^ b) - 1 = 0 := by
  generalize hA : (q : ℤ) ^ a * (q : ℤ) ^ (b + 1) = A
  have h6 : (A : ℚ) = (q : ℚ) ^ a * (q : ℚ) ^ (b + 1) := by
    rw [← hA]
    push_cast
    ring
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hu]
  generalize A / z1 = B
  push_cast
  rw [h6]
  field_simp
  ring

end Values

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

omit [Fintype ι] [Fintype κ] in
private theorem smallPoly_mulPow_mulDef_mul_absInl {n2 Q' : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (hk : 1 ≤ k) (hnk : n ≤ k) (h6 : (Q' : ℝ) ≤ J) (hQ : Q' ≤ n2)
    (hC : Arithmetic2.ConstantTuple.LogPlusLeMul s k n2 J z ρ u g τ γ) (i : FinSectionVariable κ φ s) :
    Arithmetic2.SmallPoly (mulPowDef k) Q' (mulDefMulDef k * J) (absInlEqGtSumMem n k τ ρ u i) := by
  have h8 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have h9 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h10 : 3 * J ≤ (mulDefMulDef k : ℝ) * J := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [mulDefMulDef]
    push_cast
    nlinarith
  have h11 : (Q' : ℝ) * Real.log 2 ≤ J := (mul_le_mul_of_nonneg_left h9 h8).trans (by linarith)
  have h14 : k ≤ k ^ 8 := Nat.le_self_pow (by norm_num) k
  have h4 : k ^ 4 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h15 : k + (n + 1) * k ^ 2 * k ≤ mulPowDef k := by
    have : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 4 := by
      calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
        _ = 2 * k ^ 4 := by ring
    rw [mulPowDef]
    omega
  have h2 : 2 ≤ mulPowDef k := by
    rw [mulPowDef]
    have := Nat.one_le_pow 8 k hk
    omega
  have hhom : ∀ P : MvPolynomial ι ℤ, Arithmetic2.SmallPoly k n2 J P →
      Arithmetic2.SmallPoly (mulPowDef k) Q' J (sumMem (φ := φ) (s := s) (mulDefSupEq n k τ)
        (supEqGtWeightDef (mulDefSupEq n k τ) P) P) := fun P hP =>
    ⟨(sumMem_eq_totalDegree_le _ _ _ hP.1).trans <| (Nat.add_le_add_left
      (supEq_le_mul _ (mulDef_le_add_one_mul_pow fun l => (hC.1 l).2) _ hP.1) k).trans h15,
      fun m => by
        rcases sumMem_coeff_eq_zero (mulDefSupEq n k τ) (supEqGtWeightDef (mulDefSupEq n k τ) P) P m
          with h | ⟨a, h⟩
        · rw [h, logPlus_eq_zero (by simp), mul_zero]
          exact h8.trans h6
        · rw [h]
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (Real.log_nonneg
            (le_max_left _ _))).trans (hP.2 a)⟩
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · obtain ⟨hd, hc⟩ := hhom _ (hC.2.1 i).1
    exact ⟨hd, fun m => (hc m).trans (by linarith)⟩
  · obtain ⟨hd, hc⟩ := hhom _ ((hC.2.2 j j.isLt).1 f).1
    fin_cases a
    · change Arithmetic2.SmallPoly _ _ _ (sumMem _ _ (u j f) - X (inrDefMulAdd j f 0) * X (inrDefMulAdd
        j f 1))
      refine ⟨(totalDegree_sub _ _).trans (max_le hd ((mul_mvPolynomial_totalDegree_le _ _).trans h2)),
        fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (logPlus_sub_mul_coeff (sumMem (φ := φ) (s := s)
        (mulDefSupEq n k τ) (supEqGtWeightDef (mulDefSupEq n k τ) (u j f)) (u j f))
        (inrDefMulAdd j f 0) (inrDefMulAdd j f 1) m) h8
      have := hc m
      nlinarith
    · change Arithmetic2.SmallPoly _ _ _ (X (inrDefMulAdd j f 2) * X inrInlDef +
        X (inrDefMulAdd j f 3) * X (inrDefMulAdd j f 0) - 1)
      refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ((mul_mvPolynomial_totalDegree_le _ _).trans h2) ((mul_mvPolynomial_totalDegree_le _ _).trans h2)))
        (by rw [totalDegree_one]; exact Nat.zero_le _)), fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (logPlus_mul_add_mul
        (inrDefMulAdd j f 2 : UnitFinAbbrev ι φ s) inrInlDef (inrDefMulAdd j f 3) (inrDefMulAdd j f 0) m)
        h8
      nlinarith

omit [Fintype ι] [Fintype κ] in
private theorem aeval_eq_gt_absInl {n2 : ℕ} {J : ℝ} {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ}
    {γ : ℕ → ℝ} {q : ℕ} (hq : q ≠ 0) (hC : Arithmetic2.ConstantTuple.LogPlusLeMul s k n2 J z ρ u g τ γ)
    (i : FinSectionVariable κ φ s) :
    aeval (fun l => (absInlEq9 n k q J z u l : ℚ) / (q : ℚ) ^ absInlEqGtDivMul n k q J τ z u l)
      (absInlEqGtSumMem n k τ ρ u i) = 0 := by
  have h6 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  set x : UnitFinAbbrev ι φ s → ℚ :=
    fun l => (absInlEq9 n k q J z u l : ℚ) / (q : ℚ) ^ absInlEqGtDivMul n k q J τ z u l
  have hx : ∀ i, x (Sum.inl i) = (z i : ℚ) * x inrInlDef ^ mulDefSupEq n k τ i := fun i => by
    change (z i : ℚ) / (q : ℚ) ^ (divMulLog n k q J * mulDefSupEq n k τ i) =
      (z i : ℚ) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ divMulLog n k q J) ^ mulDefSupEq n k τ i
    rw [pow_mul, Int.cast_one, div_pow, one_pow, mul_one_div]
  have hU := fun U => aeval_sumMem_eq_pow_mul_aeval (φ := φ) (s := s) (mulDefSupEq n k τ)
    (supEqGtWeightDef (mulDefSupEq n k τ) U) U x (fun i => (z i : ℚ)) hx
    (fun a ha => Finset.le_sup (f := fun a => Finsupp.weight _ a) ha)
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · change aeval x (sumMem _ _ (ρ i)) = 0
    rw [hU, aeval_eq_gt_eq_eval, (hC.2.1 i).2, Int.cast_zero, mul_zero]
  · fin_cases a
    · change aeval x (sumMem _ _ (u j f) - X (inrDefMulAdd j f 0) * X (inrDefMulAdd j f 1)) = 0
      rw [map_sub, map_mul, aeval_X, aeval_X, hU, aeval_eq_gt_eq_eval]
      exact one_div_pow_mul q _ _ _ h6 _
    · change aeval x (X (inrDefMulAdd j f 2) * X inrInlDef +
        X (inrDefMulAdd j f 3) * X (inrDefMulAdd j f 0) - 1) = 0
      rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one]
      exact pow_mul_pow_add_one_mod_div q _ _ h6 _ ((hC.2.2 j j.isLt).1 f).2.2.1.ne'

theorem smallPoly_mulPow_mulDef_mul (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {n2 Q' : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (tendstoAtTop : ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J)
    (hQ : Q' + 1 ≤ n2) (hC : Arithmetic2.ConstantTuple.LogPlusLeMul s k n2 J z ρ u g τ γ) (hq : q.Prime)
    (h6 : (q : ℝ) ≤ 2 * (mulDefMulDef k * J) ^ 10) (i : FinSectionVariable κ φ s) :
    Arithmetic2.SmallPoly (mulPowDef k) Q' (mulDefMulDef k * J) (absInlEqGtSumMem n k τ ρ u i) ∧
      aeval (fun l => (absInlEq9 n k q J z u l : ℚ) / (q : ℚ) ^ absInlEqGtDivMul n k q J τ z u l)
        (absInlEqGtSumMem n k τ ρ u i) = 0 := by
  have hk : 0 < k := by omega
  have hN : Q' ≤ (10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_self_pow two_ne_zero _))
  exact ⟨smallPoly_mulPow_mulDef_mul_absInl hk hnk (le_trans (by exact_mod_cast hN) tendstoAtTop) (by omega) hC i,
    aeval_eq_gt_absInl hq.ne_zero hC i⟩

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem absInl_ltZero_eq_eval {q : ℕ} {J : ℝ} (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {j : ℕ} (hj : j < s) (f : φ) :
    absInlEq9 n k q J z u (ltZeroInrInl s j f) = eval z (u j f) := by
  simp only [ltZeroInrInl, hj, ↓reduceDIte]
  rfl

end ExplicitBounds2.NSMulDefLe
