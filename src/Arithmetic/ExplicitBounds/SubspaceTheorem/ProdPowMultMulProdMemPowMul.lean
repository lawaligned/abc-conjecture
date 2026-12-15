import Arithmetic.ExplicitBounds.SubspaceTheorem.EqGtEqGtCastLE
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSFintypeImpZero
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem eqGt_eq_zero_of_mem_carrierEq {R k : ℕ} {L : Fin R → Fin n → K} {om f3 : Fin (n.choose k) → K} :
    f3 ∈ carrierEqAbsFinImp L om ↔
      ∀ J : Fin k → Fin R, eqGtDefFinImp L J ⬝ᵥ om = 0 → eqGtDefFinImp L J ⬝ᵥ f3 = 0 := Iff.rfl

theorem prod_pow_mult_mul_prod_mem_powMul {G : Type} [Fintype G] [DecidableEq G]
    (f3 : InfinitePlace K → G) (T : Finset (FinitePlace K)) (f4 : FinitePlace K → G)
    (u₁ v₁ : InfinitePlace K → ℝ) (powMulAddPowAdd v₂ : FinitePlace K → ℝ) {q : ℝ}
    (h : ∀ γ : G, (∏ w ∈ Finset.univ.filter (fun w => f3 w = γ), u₁ w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => f4 v = γ), powMulAddPowAdd v ≤
      ((∏ w ∈ Finset.univ.filter (fun w => f3 w = γ), v₁ w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => f4 v = γ), v₂ v) * q)
    (hu₁ : ∀ w, 0 ≤ u₁ w) (hu₂ : ∀ v, 0 ≤ powMulAddPowAdd v) :
    (∏ w, u₁ w ^ w.mult) * ∏ v ∈ T, powMulAddPowAdd v ≤
      ((∏ w, v₁ w ^ w.mult) * ∏ v ∈ T, v₂ v) * q ^ Fintype.card G := by
  calc (∏ w, u₁ w ^ w.mult) * ∏ v ∈ T, powMulAddPowAdd v
      = ∏ γ : G, ((∏ w ∈ Finset.univ.filter (fun w => f3 w = γ), u₁ w ^ w.mult) *
          ∏ v ∈ T.filter (fun v => f4 v = γ), powMulAddPowAdd v) := by
        rw [Finset.prod_mul_distrib, Finset.prod_fiberwise, Finset.prod_fiberwise]
    _ ≤ ∏ γ : G, (((∏ w ∈ Finset.univ.filter (fun w => f3 w = γ), v₁ w ^ w.mult) *
          ∏ v ∈ T.filter (fun v => f4 v = γ), v₂ v) * q) :=
        Finset.prod_le_prod₀ (fun γ _ => mul_nonneg
          (Finset.prod_nonneg fun w _ => pow_nonneg (hu₁ w) _)
          (Finset.prod_nonneg fun v _ => hu₂ v)) fun γ _ => h γ
    _ = ((∏ w, v₁ w ^ w.mult) * ∏ v ∈ T, v₂ v) * q ^ Fintype.card G := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_fiberwise,
          Finset.prod_fiberwise, Finset.prod_const, Finset.card_univ]

theorem prod_fin_castLE_mul {k : ℕ} {lam : Fin n → ℝ} (isHomogeneousSubOne2 : ∀ j, 0 < lam j) (hmono : Monotone lam)
    (hk : k < n) (h6 : 1 ≤ k) {I : Fin (n.choose k)} (hI : I ≠ equivFinMapCastTheorem n k hk.le) :
    (∏ b : Fin k, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩ ≤
      (∏ b, lam (fn207 n k I b)) * lam ⟨k - 1, by omega⟩ := by
  set last : Fin k := ⟨k - 1, by omega⟩ with hlast
  rw [← Finset.mul_prod_erase _ (fun b => lam (Fin.castLE hk.le b)) (Finset.mem_univ last),
    ← Finset.mul_prod_erase _ (fun b => lam (fn207 n k I b)) (Finset.mem_univ last)]
  have h1 : ∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b) ≤
      ∏ b ∈ Finset.univ.erase last, lam (fn207 n k I b) :=
    Finset.prod_le_prod₀ (fun b _ => (isHomogeneousSubOne2 _).le) fun b _ =>
      hmono (Fin.le_def.mpr (by simpa using le36 (strictMono3 I) b))
  have h2 : lam ⟨k, hk⟩ ≤ lam (fn207 n k I last) :=
    hmono (Fin.le_def.mpr (le_sub_one_omega hk.le h6 hI))
  have h3 : Fin.castLE hk.le last = ⟨k - 1, by omega⟩ := Fin.ext rfl
  rw [h3]
  calc lam ⟨k - 1, by omega⟩ * (∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b)) *
        lam ⟨k, hk⟩
      = lam ⟨k - 1, by omega⟩ *
          ((∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩) := by ring
    _ ≤ lam ⟨k - 1, by omega⟩ *
          ((∏ b ∈ Finset.univ.erase last, lam (fn207 n k I b)) * lam (fn207 n k I last)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (isHomogeneousSubOne2 _).le
          (Finset.prod_nonneg fun b _ => (isHomogeneousSubOne2 _).le)) (isHomogeneousSubOne2 _).le
    _ = _ := by ring

theorem log_le2 (n k : ℕ) : Real.log (n.choose k : ℝ) ≤ n := by
  rcases Nat.eq_zero_or_pos (n.choose k) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Nat.cast_nonneg n
  · calc Real.log (n.choose k : ℝ) ≤ Real.log ((2 : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.choose_le_two_pow n k)
      _ = n * Real.log 2 := Real.log_pow _ _
      _ ≤ n * 1 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg n)
      _ = n := mul_one _

theorem log_factorial_le_log (m : ℕ) : Real.log (m.factorial : ℝ) ≤ m * Real.log m := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos m)
    (by exact_mod_cast Nat.factorial_le_pow m)

theorem log_factorial_le_pow (m : ℕ) : Real.log (m.factorial : ℝ) ≤ (m : ℝ) ^ 2 :=
  (log_factorial_le_log m).trans (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg m)) (Nat.cast_nonneg m))

theorem prod_pow_mult_mul {k : ℕ} (T : Finset (FinitePlace K))
    (p₁ p₂ p₃ P : InfinitePlace K → ℝ) (q₁ q₂ q₃ Q : FinitePlace K → ℝ)
    (hp₁ : ∀ w, 0 ≤ p₁ w) (hp₂ : ∀ w, 0 ≤ p₂ w) (hp₃ : ∀ w, 0 ≤ p₃ w)
    (hq₁ : ∀ v, 0 ≤ q₁ v) (hq₂ : ∀ v, 0 ≤ q₂ v) (h6 : ∀ v, 0 ≤ q₃ v)
    (hP : ∀ w, p₁ w ^ k * p₂ w * p₃ w ≤ P w) (hQ : ∀ v ∈ T, q₁ v ^ k * q₂ v * q₃ v ≤ Q v) :
    ((∏ w, p₁ w ^ w.mult) * ∏ v ∈ T, q₁ v) ^ k * ((∏ w, p₂ w ^ w.mult) * ∏ v ∈ T, q₂ v) *
      ((∏ w, p₃ w ^ w.mult) * ∏ v ∈ T, q₃ v) ≤ (∏ w, P w ^ w.mult) * ∏ v ∈ T, Q v := by
  have hw : ∀ w, 0 ≤ p₁ w ^ k * p₂ w * p₃ w := fun w =>
    mul_nonneg (mul_nonneg (pow_nonneg (hp₁ w) _) (hp₂ w)) (hp₃ w)
  have fn94 : ∀ v, 0 ≤ q₁ v ^ k * q₂ v * q₃ v := fun v =>
    mul_nonneg (mul_nonneg (pow_nonneg (hq₁ v) _) (hq₂ v)) (h6 v)
  have e : ((∏ w, p₁ w ^ w.mult) * ∏ v ∈ T, q₁ v) ^ k * ((∏ w, p₂ w ^ w.mult) * ∏ v ∈ T, q₂ v) *
      ((∏ w, p₃ w ^ w.mult) * ∏ v ∈ T, q₃ v) =
      (∏ w, (p₁ w ^ k * p₂ w * p₃ w) ^ w.mult) * ∏ v ∈ T, (q₁ v ^ k * q₂ v * q₃ v) := by
    simp only [mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow]
    have h : ∀ w : InfinitePlace K, (p₁ w ^ w.mult) ^ k = (p₁ w ^ k) ^ w.mult :=
      fun w => pow_right_comm _ _ _
    simp only [h]
    ring
  rw [e]
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (hw w) _) fun w _ =>
      pow_le_pow_left₀ (hw w) (hP w) _)
    (Finset.prod_le_prod₀ (fun v _ => fn94 v) hQ) (Finset.prod_nonneg fun v _ => fn94 v)
    (Finset.prod_nonneg fun w _ => pow_nonneg ((hw w).trans (hP w)) _)

theorem log_relativeLogHeight2_add_mul {k d R₁ R₂ : ℕ} {relativeLogHeight2 r3 Θ Δ D r4 Pred12 ρ x2 M c₂ eqGtOneSubWindowInd field32 : ℝ}
    (h6 : 0 < relativeLogHeight2) (h8 : 0 < field32) (h9 : 0 < r4) (h10 : 0 < Pred12) (h11 : 0 ≤ ρ)
    (h14 : 0 ≤ x2) (h15 : 0 < M) (hc₂ : 0 < c₂) (h16 : 0 < eqGtOneSubWindowInd) (h17 : 0 ≤ Θ) (hD0 : 0 ≤ D)
    (hrel : relativeLogHeight2 ≤ r3) (hΘ : r3 ≤ Θ * (c₂ ^ d * relativeLogHeight2) ^ R₁) (hΔ : 1 ≤ Δ)
    (hD : 1 ≤ D * (eqGtOneSubWindowInd ^ d) ^ R₂) (h18 : D ^ k * Δ * Θ ≤ r4 ^ d * Pred12 ^ d * ρ ^ d * x2 ^ k)
    (hM : x2 ≤ M) (hρ : ρ * field32 ≤ 1) :
    Real.log relativeLogHeight2 + d * Real.log field32 ≤ d * Real.log r4 + d * Real.log Pred12 + k * Real.log M +
      R₁ * (d * Real.log c₂ + Real.log relativeLogHeight2) + k * (R₂ * (d * Real.log eqGtOneSubWindowInd)) := by
  have hq₁ : 0 < (c₂ ^ d * relativeLogHeight2) ^ R₁ := by positivity
  have hq₂ : 0 < (eqGtOneSubWindowInd ^ d) ^ R₂ := by positivity
  have h1 : relativeLogHeight2 ≤ (D ^ k * Δ * Θ) * (c₂ ^ d * relativeLogHeight2) ^ R₁ * ((eqGtOneSubWindowInd ^ d) ^ R₂) ^ k := by
    have h19 : (1 : ℝ) ≤ Δ * (D * (eqGtOneSubWindowInd ^ d) ^ R₂) ^ k :=
      one_le_mul_of_one_le_of_one_le hΔ (one_le_pow₀ hD)
    calc relativeLogHeight2 ≤ Θ * (c₂ ^ d * relativeLogHeight2) ^ R₁ := hrel.trans hΘ
      _ ≤ Θ * (c₂ ^ d * relativeLogHeight2) ^ R₁ * (Δ * (D * (eqGtOneSubWindowInd ^ d) ^ R₂) ^ k) :=
        le_mul_of_one_le_right (mul_nonneg h17 hq₁.le) h19
      _ = _ := by ring
  have h2 : relativeLogHeight2 ≤ (r4 ^ d * Pred12 ^ d * ρ ^ d * M ^ k) * (c₂ ^ d * relativeLogHeight2) ^ R₁ *
      ((eqGtOneSubWindowInd ^ d) ^ R₂) ^ k := by
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (h18.trans ?_) hq₁.le) (by positivity))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h14 hM k) (by positivity)
  have h3 : relativeLogHeight2 * field32 ^ d ≤
      r4 ^ d * Pred12 ^ d * M ^ k * (c₂ ^ d * relativeLogHeight2) ^ R₁ * ((eqGtOneSubWindowInd ^ d) ^ R₂) ^ k := by
    calc relativeLogHeight2 * field32 ^ d ≤ (r4 ^ d * Pred12 ^ d * ρ ^ d * M ^ k) * (c₂ ^ d * relativeLogHeight2) ^ R₁ *
          ((eqGtOneSubWindowInd ^ d) ^ R₂) ^ k * field32 ^ d := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (r4 ^ d * Pred12 ^ d * M ^ k * (c₂ ^ d * relativeLogHeight2) ^ R₁ * ((eqGtOneSubWindowInd ^ d) ^ R₂) ^ k) *
          (ρ * field32) ^ d := by ring
      _ ≤ (r4 ^ d * Pred12 ^ d * M ^ k * (c₂ ^ d * relativeLogHeight2) ^ R₁ * ((eqGtOneSubWindowInd ^ d) ^ R₂) ^ k) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (mul_nonneg h11 h8.le) hρ) (by positivity)
      _ = _ := mul_one _
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (by positivity : relativeLogHeight2 ≠ 0) (by positivity : field32 ^ d ≠ 0),
    Real.log_mul (by positivity : r4 ^ d * Pred12 ^ d * M ^ k * (c₂ ^ d * relativeLogHeight2) ^ R₁ ≠ 0)
      (by positivity : ((eqGtOneSubWindowInd ^ d) ^ R₂) ^ k ≠ 0),
    Real.log_mul (by positivity : r4 ^ d * Pred12 ^ d * M ^ k ≠ 0)
      (by positivity : (c₂ ^ d * relativeLogHeight2) ^ R₁ ≠ 0),
    Real.log_mul (by positivity : r4 ^ d * Pred12 ^ d ≠ 0) (by positivity : M ^ k ≠ 0),
    Real.log_mul (by positivity : r4 ^ d ≠ 0) (by positivity : Pred12 ^ d ≠ 0)] at h4
  simp only [Real.log_pow] at h4
  rw [Real.log_mul (by positivity : c₂ ^ d ≠ 0) (by positivity : relativeLogHeight2 ≠ 0), Real.log_pow] at h4
  linarith

theorem log_pow_mul_factorial {n k R : ℕ} (hk : k ≤ n) (hR : 1 ≤ R) {h₁ : ℝ} (hh₁ : 0 ≤ h₁) :
    Real.log ((n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
        Real.exp h₁ ^ k) +
      Real.log (((n.choose k - 1).factorial : ℝ) *
        ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1)) +
      (R : ℝ) ^ k * Real.log ((n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k)) +
      k * ((R : ℝ) ^ n * Real.log ((n.factorial : ℝ) * Real.exp h₁ ^ n)) ≤
    16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 * (1 + h₁) := by
  have hN : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h6 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h8 : (0 : ℝ) < (n.choose k - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have he : (0 : ℝ) < Real.exp h₁ := Real.exp_pos h₁
  have e1 : Real.log ((n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
      Real.exp h₁ ^ k) = 2 * Real.log (n.choose k) + 3 * Real.log k.factorial +
        k * Real.log n.factorial + k * h₁ := by
    rw [Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 *
        (n.factorial : ℝ) ^ k ≠ 0) (by positivity : Real.exp h₁ ^ k ≠ 0),
      Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 ≠ 0)
        (by positivity : (n.factorial : ℝ) ^ k ≠ 0),
      Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 ≠ 0)
        (by positivity : (k.factorial : ℝ) ^ 3 ≠ 0)]
    simp only [Real.log_pow, Real.log_exp, Nat.cast_ofNat]
  have e2 : Real.log (((n.choose k - 1).factorial : ℝ) *
      ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1)) =
      Real.log (n.choose k - 1).factorial +
        ((n.choose k - 1 : ℕ) : ℝ) * (Real.log k.factorial + k * h₁) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  have h9 : Real.log ((n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k)) =
      Real.log (n.choose k) + Real.log k.factorial + k * h₁ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    ring
  have h10 : Real.log ((n.factorial : ℝ) * Real.exp h₁ ^ n) = Real.log n.factorial + n * h₁ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  rw [e1, e2, h9, h10]
  have ha0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h11 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hr1 : (1 : ℝ) ≤ (R : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hR)
  have f1 : Real.log (n.choose k) ≤ n := log_le2 n k
  have h14 : 0 ≤ Real.log (n.choose k) := Real.log_natCast_nonneg _
  have h15 : Real.log n.factorial ≤ (n : ℝ) ^ 2 := log_factorial_le_pow n
  have h16 : 0 ≤ Real.log n.factorial := Real.log_natCast_nonneg _
  have f2 : Real.log k.factorial ≤ (n : ℝ) ^ 2 :=
    (Real.log_le_log hkf (by exact_mod_cast Nat.factorial_le hk)).trans h15
  have h17 : 0 ≤ Real.log k.factorial := Real.log_natCast_nonneg _
  have h18 : ((n.choose k - 1 : ℕ) : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (Nat.sub_le _ _).trans (Nat.choose_le_two_pow n k)
  have h19 : Real.log ((n.choose k - 1 : ℕ) : ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos (n.choose k - 1) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact ha0
    · exact (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Nat.sub_le _ _)).trans f1
  have h20 : Real.log (n.choose k - 1).factorial ≤ 2 ^ n * n :=
    (log_factorial_le_log _).trans (mul_le_mul h18 h19 (Real.log_natCast_nonneg _) (by linarith))
  have h22 : (k : ℝ) ≤ n := by exact_mod_cast hk
  have h24 : (R : ℝ) ^ k ≤ (R : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hR) hk
  have h25 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have mulPowLe2 : (k : ℝ) * Real.log n.factorial ≤ n * (n : ℝ) ^ 2 := mul_le_mul h22 h15 h16 ha0
  have mulPow2 : (k : ℝ) * h₁ ≤ n * h₁ := mul_le_mul_of_nonneg_right h22 hh₁
  have cardFinPowLePow : ((n.choose k - 1 : ℕ) : ℝ) * (Real.log k.factorial + k * h₁) ≤
      2 ^ n * ((n : ℝ) ^ 2 + n * h₁) :=
    mul_le_mul h18 (add_le_add f2 mulPow2) (add_nonneg h17 (mul_nonneg h25 hh₁)) (by linarith)
  have addMulAddFieldAdd : (R : ℝ) ^ k * (Real.log (n.choose k) + Real.log k.factorial + k * h₁) ≤
      (R : ℝ) ^ n * (n + (n : ℝ) ^ 2 + n * h₁) :=
    mul_le_mul h24 (add_le_add (add_le_add f1 f2) mulPow2)
      (add_nonneg (add_nonneg h14 h17) (mul_nonneg h25 hh₁)) (by linarith)
  have fieldLePow : (k : ℝ) * ((R : ℝ) ^ n * (Real.log n.factorial + n * h₁)) ≤
      n * ((R : ℝ) ^ n * ((n : ℝ) ^ 2 + n * h₁)) :=
    mul_le_mul h22 (mul_le_mul_of_nonneg_left (add_le_add h15 le_rfl) (by linarith))
      (mul_nonneg (by linarith) (add_nonneg h16 (mul_nonneg ha0 hh₁))) ha0
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 := ⟨_, rfl⟩
  have key : ∀ x y z : ℝ, 0 ≤ x → x ≤ (R : ℝ) ^ n + 1 → 0 ≤ y → y ≤ 2 ^ n → 0 ≤ z →
      z ≤ ((n : ℝ) + 1) ^ 3 → x * y * z ≤ P := fun x y z hx hxr hy x2 hz hza => by
    rw [hP]
    exact mul_le_mul (mul_le_mul hxr x2 hy (by linarith)) hza hz (by positivity)
  have h26 : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith
  have mulDefEqFieldSub : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith
  have h27 : (n : ℝ) ^ 3 ≤ ((n : ℝ) + 1) ^ 3 := pow_le_pow_left₀ ha0 (by linarith) 3
  have m1 := key 1 1 n zero_le_one (by linarith) zero_le_one h11 ha0 h26
  have x3 := key 1 1 ((n : ℝ) ^ 2) zero_le_one (by linarith) zero_le_one h11 (by positivity) mulDefEqFieldSub
  have x4 := key 1 1 ((n : ℝ) ^ 3) zero_le_one (by linarith) zero_le_one h11 (by positivity) h27
  have x5 := key 1 (2 ^ n) n zero_le_one (by linarith) (by linarith) le_rfl ha0 h26
  have x6 := key 1 (2 ^ n) ((n : ℝ) ^ 2) zero_le_one (by linarith) (by linarith) le_rfl
    (by positivity) mulDefEqFieldSub
  have x7 := key ((R : ℝ) ^ n) 1 n (by linarith) (by linarith) zero_le_one h11 ha0 h26
  have x8 := key ((R : ℝ) ^ n) 1 ((n : ℝ) ^ 2) (by linarith) (by linarith) zero_le_one h11
    (by positivity) mulDefEqFieldSub
  have x9 := key ((R : ℝ) ^ n) 1 ((n : ℝ) ^ 3) (by linarith) (by linarith) zero_le_one h11
    (by positivity) h27
  have hm1 := mul_le_mul_of_nonneg_right m1 hh₁
  have h28 := mul_le_mul_of_nonneg_right x5 hh₁
  have x10 := mul_le_mul_of_nonneg_right x7 hh₁
  have x11 := mul_le_mul_of_nonneg_right x8 hh₁
  have hgoal : 16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 * (1 + h₁) =
      16 * P * (1 + h₁) := by
    rw [hP]
    ring
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have h29 : 0 ≤ P * h₁ := mul_nonneg hP0 hh₁
  rw [hgoal]
  linarith [hP0, h29, hm1, h28, x10, x11, m1, x3, x4, x5, x6, x7, x8, x9, mulPowLe2, mulPow2, cardFinPowLePow, addMulAddFieldAdd, fieldLePow, h20]

end ExplicitBounds2.SubspaceTheorem2.NSFintypeImpZero
