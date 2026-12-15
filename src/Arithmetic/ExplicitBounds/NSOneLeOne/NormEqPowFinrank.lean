import Arithmetic.ExplicitBounds.NSOneLeOne.FinrankEqFinrankEq

section

noncomputable section

namespace ExplicitBounds2.NSOneLeOne

open CoreLib CoreLib.JetTheory.Jet MvPolynomial NumberField

private theorem logPlus_zero_eq_zero : Arithmetic2.logPlus 0 = 0 := by simp [Arithmetic2.logPlus]

private theorem logPlus_mul_le_logPlus_add_logPlus (x y : ℤ) : Arithmetic2.logPlus (x * y) ≤ Arithmetic2.logPlus x + Arithmetic2.logPlus y := by
  unfold Arithmetic2.logPlus
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

private theorem logPlus_le_logPlus3 {x y : ℤ} (h : |x| ≤ |y|) : Arithmetic2.logPlus x ≤ Arithmetic2.logPlus y := by
  unfold Arithmetic2.logPlus
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  exact_mod_cast h

private theorem logPlus_pow_le_mul_logPlus (x : ℤ) (n : ℕ) : Arithmetic2.logPlus (x ^ n) ≤ n * Arithmetic2.logPlus x := by
  induction n with
  | zero => simp [Arithmetic2.logPlus]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith [logPlus_mul_le_logPlus_add_logPlus (x ^ n) x]

private theorem logPlus_abs_eq_logPlus (x : ℤ) : Arithmetic2.logPlus |x| = Arithmetic2.logPlus x := by simp [Arithmetic2.logPlus]

private theorem logPlus_one_sub_one (b : Prop) [Decidable b] (x : ℤ) :
    Arithmetic2.logPlus ((if b then 1 else -1) * x) = Arithmetic2.logPlus x := by
  split_ifs <;> simp [Arithmetic2.logPlus]

private theorem one_le_oneAdd2 (F : Type) [Field F] [NumberField F] : 1 ≤ Arithmetic2.NSFactPrimeField.oneAddLog4 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold Arithmetic2.NSFactPrimeField.oneAddLog4
  linarith [Real.log_nonneg h]

private theorem mul_pow_mul_mulAdd {d k : ℕ} (hdk : d ≤ k) :
    20 * k ^ 2 * mulAddOnePowDef d ≤ mulAddOne10 k ∧
      mulAddPowMulAdd d k + 1 ≤ mulAddOne10 k ∧
      mulAddPowDefMulAdd d ≤ mulAddOne10 k ∧
      20 * d * mulAddOnePowDef d ≤ mulAddOne10 k ∧
      2 * k + 2 ≤ mulAddOne10 k ∧
      mulAddOnePowDef d ≤ mulAddOne10 k := by
  have hP : mulAddOnePowDef d ≤ mulAddOnePowDef k := by
    unfold mulAddOnePowDef; gcongr
  have hN : mulAddPowDefMulAdd d ≤ mulAddPowDefMulAdd k := by unfold mulAddPowDefMulAdd; gcongr
  have hB : mulAddPowMulAdd d k ≤ mulAddPowMulAdd k k := by
    unfold mulAddPowMulAdd; gcongr
  have h1 : 0 < mulAddOnePowDef k := by unfold mulAddOnePowDef; positivity
  have hS : mulAddPowMulAdd k k + mulAddPowDefMulAdd k + mulAddOnePowDef k ≤
      mulAddOne10 k := Nat.le_mul_of_pos_left _ (by positivity)
  have hk : 20 * k ^ 2 * mulAddOnePowDef d ≤ mulAddOne10 k :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  have hd : 20 * d * mulAddOnePowDef d ≤ 20 * k ^ 2 * mulAddOnePowDef d := by
    gcongr; exact hdk.trans (Nat.le_self_pow two_ne_zero k)
  have h2 : 2 * k + 2 ≤ 32 * (k + 1) ^ 2 * 1 := by nlinarith
  have h2' : 32 * (k + 1) ^ 2 * 1 ≤ mulAddOne10 k := Nat.mul_le_mul_left _ (by omega)
  exact ⟨hk, by omega, by omega, hd.trans hk, h2.trans h2', by omega⟩

private theorem eval_eq_eval_eq {σ R : Type} [CommRing R] (x : σ → ℤ) (P : MvPolynomial σ ℤ) :
    ((eval x P : ℤ) : R) = eval (fun s => (x s : R)) (map (Int.castRingHom R) P) :=
  (eval₂_comp (Int.castRingHom R) x P).trans (eval_map _ _ P).symm

private theorem eval_aeval_eq_eval_eq_gt_eval {σ τ R : Type} [CommRing R] (x : τ → R) (h : σ → MvPolynomial τ R)
    (P : MvPolynomial σ R) : eval x (aeval h P) = eval (fun l => eval x (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

private theorem eval_eq_gt_mul {σ R : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R)
    (x : σ → R) (hP : P.totalDegree ≤ e) :
    eval (fun l => Δ * x l) (sumMem Δ e P) = Δ ^ e * eval x P := by
  unfold sumMem
  rw [map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial]
  have h6 : ∑ i ∈ m.support, m i ≤ e := (le_totalDegree hm).trans hP
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have : Δ ^ e = Δ ^ (e - ∑ i ∈ m.support, m i) * Δ ^ (∑ i ∈ m.support, m i) := by
    rw [← pow_add, Nat.sub_add_cancel h6]
  rw [this]
  ring

private theorem norm_eq_pow_finrank {F : Type} [Field F] [NumberField F] (Δ : ℤ) :
    Algebra.norm ℤ (Δ : 𝓞 F) = Δ ^ Module.finrank ℚ F := by
  rw [← RingOfIntegers.rank, ← Algebra.norm_algebraMap, algebraMap_int_eq, eq_intCast]

theorem not_dvd_mul_and (F : Type) [Field F] [NumberField F] (d : ℕ)
    (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (n s k J₀ Q : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ)
    (hT : Finrank_eqFinrankEq F d θ f Δ co) (hdk : d ≤ k) (h6 : 0 < n) (hnk : n ≤ k)
    (h8 : Nf.totalDegree ≤ d) (h9 : ∀ a, Arithmetic2.logPlus (Nf.coeff a) ≤ mulAddPowDefMulAdd d *
        Arithmetic2.NSFactPrimeField.oneAddLog4 F)
    (h10 : ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)))
    (h11 : ∀ q, (ρ' q).totalDegree ≤ k)
    (h14 : ∀ q a, Arithmetic2.logPlus ((ρ' q).coeff a) ≤
      J / (((Q + 1) * mulAddOne10 k : ℕ) : ℝ) + mulAddPowMulAdd d k *
          Arithmetic2.NSFactPrimeField.oneAddLog4 F)
    (h15 : ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
        (sumMem (Δ : 𝓞 F) (k + 1) (ρ i)))
    (hC : Arithmetic2.IntCriterion (ι × Fin d) (κ × Fin d) Unit n s (mulAddOne10 k) J₀ Q)
    (hJ₀ : J₀ ≤ J) (tendstoAtTop : (((Q + 1) * mulAddOne10 k : ℕ) : ℝ) * Arithmetic2.NSFactPrimeField.oneAddLog4 F ≤ J)
    (hz : ∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5)
    (hρ : ∀ i, (ρ i).totalDegree ≤ k ∧
      (∀ a, (((Q + 1) * mulAddOne10 k : ℕ) : ℝ) *
        Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      eval z (ρ i) = 0)
    (hu : ∀ j < s, g j ≤ k ∧ Arithmetic2.logPlus (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (Arithmetic2.logPlus (Algebra.norm ℤ (z (u j))) / J))
    (hM : M ≠ 0) (h16 : Arithmetic2.logPlus M ≤ k * J) :
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M * Δ ∧ mulAddOne10 k < p ∧
      MemNullEqUnitFbar p n s (mulAddOne10 k) ρ' (fun q => τ q.1 + oneDivMul k)
        (fun j => γ j + oneDivMul k * k) (zeroLeEval co Nf z u) g
        (fun q => co (z q.1) q.2) := by
  have hk : 1 ≤ k := by omega
  obtain ⟨x2, hrel, h17, x3, x4, hpe⟩ := mul_pow_mul_mulAdd hdk
  set B := mulAddOne10 k
  set z' : ι × Fin d → ℤ := fun q => co (z q.1) q.2
  have hD := one_le_oneAdd2 F
  have hW : (0 : ℝ) < (((Q + 1) * B : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos Q.succ_pos (by omega))
  set x := J / (((Q + 1) * B : ℕ) : ℝ) with hx
  have h18 : Arithmetic2.NSFactPrimeField.oneAddLog4 F ≤ x := by rw [hx, le_div_iff₀ hW]; linarith
  have hJx : Q * (B * x) + B * x = J := by
    have : (((Q + 1) * B : ℕ) : ℝ) * x = J := mul_div_cancel₀ J hW.ne'
    push_cast at this
    linear_combination this
  have h19 : 0 ≤ (B : ℝ) * x := mul_nonneg B.cast_nonneg (by linarith)
  have h20 : (Q : ℝ) * (B * x) ≤ J := by linarith
  have h22 : (B : ℝ) * x ≤ J := by linarith [mul_nonneg Q.cast_nonneg h19]
  have hc : ∀ c : ℕ, c ≤ B → (c : ℝ) * Arithmetic2.NSFactPrimeField.oneAddLog4 F ≤ B * x := fun c hc =>
    mul_le_mul (by exact_mod_cast hc) h18 (by linarith) (by positivity)
  have h24 : 0 ≤ J := by linarith
  have hQ : ∀ y : ℝ, y ≤ B * x → (Q : ℝ) * y ≤ J := fun y hy =>
    (mul_le_mul_of_nonneg_left hy Q.cast_nonneg).trans h20
  have hws : oneDivMul k * (20 * k ^ 2) = 1 := by unfold oneDivMul; field_simp
  have h25 : 0 ≤ oneDivMul k := by unfold oneDivMul; positivity
  have h26 : oneDivMul k ≤ 1 / 20 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [this])
  have h27 : Arithmetic2.logPlus (M * Δ) ≤ B * J := by
    have := hc _ hpe
    have h28 : ((k : ℝ) + 1) * J ≤ B * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ B)) h24
    linarith [logPlus_mul_le_logPlus_add_logPlus M Δ, hT.logPlusLeMulAdd]
  have h29 : ∀ j, eval z' (zeroLeEval co Nf z u j) = |Δ ^ d * Algebra.norm ℤ (z (u j))| := by
    intro j
    have h30 : eval (co (z (u j))) Nf = Δ ^ d * Algebra.norm ℤ (z (u j)) := by
      rw [h10, ← hT.mul_eq_sum_mem, map_mul, norm_eq_pow_finrank, hT.finrank_eq]
    rw [zeroLeEval, map_mul, eval_C, eval_rename]
    change _ * eval (co (z (u j))) Nf = _
    rw [h30]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h), neg_one_mul]
  refine hC J z' ρ' (fun j _ => zeroLeEval co Nf z u j) (fun j _ => g j)
    (fun q => τ q.1 + oneDivMul k) (fun j => γ j + oneDivMul k * k) (M * Δ) hJ₀ ?_ ?_ ?_
    (mul_ne_zero hM hT.ne_zero) h27
  ·
    intro q
    have h1 : (mulAddOnePowDef d : ℝ) * Arithmetic2.NSFactPrimeField.oneAddLog4 F ≤ oneDivMul k * J := by
      have := hc _ x2
      push_cast at this
      have e : (mulAddOnePowDef d : ℝ) * Arithmetic2.NSFactPrimeField.oneAddLog4 F =
          oneDivMul k * (20 * k ^ 2 * mulAddOnePowDef d * Arithmetic2.NSFactPrimeField.oneAddLog4 F) := by
        linear_combination (-(mulAddOnePowDef d * Arithmetic2.NSFactPrimeField.oneAddLog4 F)) * hws
      rw [e]
      exact mul_le_mul_of_nonneg_left (this.trans h22) h25
    exact ⟨by linarith [hT.field74 (z q.1) q.2, (hz q.1).1],
      by linarith [(hz q.1).2]⟩
  ·
    intro q
    refine ⟨⟨(h11 q).trans (by omega), fun m => hQ _ ?_⟩, ?_⟩
    · have h1 : (mulAddPowMulAdd d k : ℝ) * Arithmetic2.NSFactPrimeField.oneAddLog4 F ≤ mulAddPowMulAdd d k *
        x := by
        gcongr
      have h2 : ((mulAddPowMulAdd d k + 1 : ℕ) : ℝ) * x ≤ B * x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hrel) (by linarith)
      push_cast at h2
      linarith [h14 q m]
    · obtain ⟨i, b⟩ := q
      have H := congrArg (eval fun q => (z' q : 𝓞 F)) (h15 i)
      have hl : (fun l => eval (fun q => (z' q : 𝓞 F)) (∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))) =
          fun l => (Δ : 𝓞 F) * z l := by
        funext l
        simp [z', hT.mul_eq_sum_mem, mul_comm]
      rw [eval_aeval_eq_eval_eq_gt_eval, hl, eval_eq_gt_mul _ _ _ _ ((hρ i).1.trans k.le_succ), (hρ i).2.2,
        mul_zero, map_sum] at H
      refine Fintype.linearIndependent_iff.1 hT.linearIndependent
        (fun c => eval z' (ρ' (i, c))) (Eq.trans ?_ H) b
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, eval_C, zsmul_eq_mul, eval_eq_eval_eq, mul_comm]
  ·
    intro j hj
    obtain ⟨hgk, x5, x6, h33⟩ := hu j hj
    have h34 : Algebra.norm ℤ (z (u j)) ≠ 0 := by
      intro h0
      rw [h0, logPlus_zero_eq_zero, zero_div, mul_zero] at h33
      have : (0 : ℝ) < 1 / k := by positivity
      linarith
    have h35 : Arithmetic2.logPlus (Algebra.norm ℤ (z (u j))) ≤ Arithmetic2.logPlus (Δ ^ d * Algebra.norm ℤ (z (u j))) :=
        by
      apply logPlus_le_logPlus3
      rw [abs_mul, abs_pow]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (Int.one_le_abs hT.ne_zero))
    have h36 : Arithmetic2.logPlus (Δ ^ d * Algebra.norm ℤ (z (u j))) ≤ J / 4 := by
      have e1 : (d : ℝ) * Arithmetic2.logPlus Δ ≤ d * (mulAddOnePowDef d * Arithmetic2.NSFactPrimeField.oneAddLog4 F) := by
        gcongr; exact hT.logPlusLeMulAdd
      have e2 := hc _ x3
      push_cast at e2
      linarith [logPlus_mul_le_logPlus_add_logPlus (Δ ^ d) (Algebra.norm ℤ (z (u j))), logPlus_pow_le_mul_logPlus Δ d]
    refine ⟨fun _ => ⟨⟨?_, fun m => hQ _ ?_⟩, by omega, ?_, ?_⟩,
      fun a b h => (h (Subsingleton.elim a b)).elim, by positivity, ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_rename_le _ _).trans (by omega)
    · unfold zeroLeEval
      rw [coeff_C_mul, logPlus_one_sub_one]
      have hinj : Function.Injective fun a : Fin d => (u j, a) := fun a b h => congrArg Prod.snd h
      have hb : Arithmetic2.logPlus ((rename
          (fun a => (u j, a)) Nf).coeff m) ≤ mulAddPowDefMulAdd d * Arithmetic2.NSFactPrimeField.oneAddLog4 F := by
        by_cases h : ∃ b : Fin d →₀ ℕ, b.mapDomain (fun a => (u j, a)) = m
        · obtain ⟨b, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          exact h9 b
        · rw [coeff_rename_eq_zero _ Nf m fun b hb => (h ⟨b, hb⟩).elim, logPlus_zero_eq_zero]
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      exact hb.trans (hc _ h17)
    · rw [h29]
      exact abs_pos.2 (mul_ne_zero (pow_ne_zero _ hT.ne_zero) h34)
    · rw [h29, logPlus_abs_eq_logPlus]
      exact h36
    · rw [Fintype.sum_unique, h29, logPlus_abs_eq_logPlus]
      have e1 : oneDivMul k * k = 1 / 20 * (1 / k) := by unfold oneDivMul; field_simp
      have e2 : 1 / (B : ℝ) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 2 * k ≤ B))
      have h37 : 1 / (2 * (k : ℝ)) = 1 / 2 * (1 / k) := by ring
      have hmono : (g j : ℝ) * (Arithmetic2.logPlus (Algebra.norm ℤ (z (u j))) / J) ≤
          g j * (Arithmetic2.logPlus (Δ ^ d * Algebra.norm ℤ (z (u j))) / J) := by
        gcongr
      have : (0 : ℝ) < 1 / k := by positivity
      linarith

end ExplicitBounds2.NSOneLeOne
