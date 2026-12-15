import Arithmetic.ExplicitBounds.NSDominates.SumMemRangeNatDegreeSub
import Arithmetic.ExplicitBounds.FintypeAdd2
import Arithmetic.ExplicitBounds.FintypeAdd

noncomputable section

namespace ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize

open NumberField Module Polynomial
open ExplicitBounds2.NSZeroLeOne (logMax_mul_le_logMax_add_logMax logMax_add_le_max_logMax_add_one logMax_sub_eq_logMax logMax_one_eq_zero logMax_pow_le_mul_logMax logMax_eq_logPlus)
open NSOneLeOne (mulAddOnePowDef Finrank_eqFinrankEq)

variable {F : Type} [Field F] [NumberField F]

def eqSumFin {d : ℕ} {μ : Type} (θ : 𝓞 F) : (μ × Fin d → ℤ) →+ (μ → 𝓞 F) where
  toFun m i := ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ)
  map_zero' := by funext i; simp
  map_add' m m' := by funext i; simp [add_smul, Finset.sum_add_distrib]

def mk'ImpEq {μ : Type} (y : μ → 𝓞 F) (w : ℕ) : AddSubgroup (μ → 𝓞 F) :=
  (AddMonoidHom.mk' (fun p : 𝓞 F × (μ → 𝓞 F) => fun i => p.1 * y i + (w : 𝓞 F) * p.2 i)
    (fun p q => by funext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)).range

omit [NumberField F] in
theorem eqSum_eq_sum_fin {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) :
    eqSumFin θ m i = ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ) := rfl

omit [NumberField F] in
theorem mul_add_mul_eq_of_mem_mkImp {μ : Type} (y : μ → 𝓞 F) (w : ℕ) (z : μ → 𝓞 F) :
    z ∈ mk'ImpEq y w ↔
      ∃ t : 𝓞 F, ∃ v : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * v i = z i := by
  simp [mk'ImpEq, funext_iff]

theorem logMax_eqSum_le_add {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) {E : ℝ}
    (hE : 0 ≤ E) (hm : ∀ a, |(m (i, a) : ℝ)| ≤ Real.exp E) :
    Arithmetic2.NSFactPrimeField.logMaxOne (eqSumFin θ m i) ≤ E + d * Arithmetic2.NSFactPrimeField.logMaxOne θ + d := by
  have h := logMax_sum_mem_le_add_card Finset.univ (fun a : Fin d => m (i, a) • θ ^ (a : ℕ))
    (add_nonneg hE (mul_nonneg d.cast_nonneg (zero_le_logMax3 θ))) fun a _ => by
      have := mul_le_mul_of_nonneg_right (Nat.cast_le.2 a.isLt.le) (zero_le_logMax3 θ)
      linarith [logMax_smul_le_logPlus (m (i, a)) (θ ^ (a : ℕ)), logPlus_le hE (hm a),
        logMax_pow_le_mul_logMax θ a]
  rwa [Finset.card_univ, Fintype.card_fin] at h

private theorem logMax_sumMem_le_add {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : Finrank_eqFinrankEq F d θ f Δ co) (a : ℕ) :
    Arithmetic2.NSFactPrimeField.logMaxOne (sumMemRangeNatDegreeSub f θ a) ≤
      (d + 1) * mulAddOnePowDef d * Arithmetic2.NSFactPrimeField.oneAddLog4 F + d := by
  have hθ : Arithmetic2.NSFactPrimeField.logMaxOne θ ≤ mulAddOnePowDef d * Arithmetic2.NSFactPrimeField.oneAddLog4 F := hT.logMaxOneLeMulAdd
  have hK : 0 ≤ (d + 1) * (mulAddOnePowDef d : ℝ) * Arithmetic2.NSFactPrimeField.oneAddLog4 F :=
    mul_nonneg (by positivity) (by linarith [one_le_oneAdd2 (F := F)])
  have h := logMax_sum_mem_le_add_card (Finset.range (f.natDegree - a)) (fun i => f.coeff (a + 1 + i) • θ ^ i)
    (B := (d + 1) * mulAddOnePowDef d * Arithmetic2.NSFactPrimeField.oneAddLog4 F) hK fun i hi => by
      rw [Finset.mem_range, hT.natDegree_eq] at hi
      have := mul_le_mul (Nat.cast_le.2 (by omega : i ≤ d)) hθ (zero_le_logMax3 θ) d.cast_nonneg
      have : Arithmetic2.logPlus (f.coeff (a + 1 + i)) ≤ mulAddOnePowDef d * Arithmetic2.NSFactPrimeField.oneAddLog4 F :=
        hT.logPlusCoeffLe (a + 1 + i)
      linarith [logMax_smul_le_logPlus (f.coeff (a + 1 + i)) (θ ^ i), logMax_pow_le_mul_logMax θ i]
  have : ((f.natDegree - a : ℕ) : ℝ) ≤ d := by rw [hT.natDegree_eq]; exact_mod_cast d.sub_le a
  rw [Finset.card_range] at h
  exact h.trans (by linarith)

theorem impAbs_mkImp_comap_eqSum {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : Finrank_eqFinrankEq F d θ f Δ co) {μ : Type} [Fintype μ]
    (y : μ → 𝓞 F) (w B : ℕ) {L Y : ℝ} (hB : 1 ≤ B) (hY : ∀ i, Arithmetic2.NSFactPrimeField.logMaxOne (y i) ≤ Y)
    (hsize : (Fintype.card (μ × Fin d) : ℝ) * B *
        Real.exp (Y + (d + 1) * mulAddOnePowDef d * Arithmetic2.NSFactPrimeField.oneAddLog4 F) < w)
    (h6 : Real.log B + (d + 1) * mulAddOnePowDef d * Arithmetic2.NSFactPrimeField.oneAddLog4 F + 2 * d ≤ L)
    (hrel : ∀ c : μ → 𝓞 F, (∀ i, Arithmetic2.NSFactPrimeField.logMaxOne (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) :
    ImpAbsLe ((mk'ImpEq y w).comap (eqSumFin (d := d) θ)) w B := by
  classical
  intro l hl x3
  have hD := one_le_oneAdd2 (F := F)
  have hθ : Arithmetic2.NSFactPrimeField.logMaxOne θ ≤ mulAddOnePowDef d * Arithmetic2.NSFactPrimeField.oneAddLog4 F := hT.logMaxOneLeMulAdd
  have h8 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hK : 0 ≤ (d + 1) * (mulAddOnePowDef d : ℝ) * Arithmetic2.NSFactPrimeField.oneAddLog4 F :=
    mul_nonneg (by positivity) (by linarith)
  have h9 : ∀ (j : Fin d) (p : μ × Fin d),
      |(co (θ ^ (j : ℕ) * y p.1) p.2 : ℝ)| ≤
        Real.exp (Y + (d + 1) * mulAddOnePowDef d * Arithmetic2.NSFactPrimeField.oneAddLog4 F) := by
    intro j p
    refine (abs_le_exp_logPlus _).trans (Real.exp_le_exp.2 ?_)
    have : Arithmetic2.logPlus (co (θ ^ (j : ℕ) * y p.1) p.2) ≤ Arithmetic2.NSFactPrimeField.logMaxOne (θ ^ (j : ℕ) * y p.1) +
        mulAddOnePowDef d * Arithmetic2.NSFactPrimeField.oneAddLog4 F :=
      hT.field74 _ _
    have := mul_le_mul (Nat.cast_le.2 j.isLt.le) hθ (zero_le_logMax3 θ) d.cast_nonneg
    linarith [logMax_mul_le_logMax_add_logMax (θ ^ (j : ℕ)) (y p.1), logMax_pow_le_mul_logMax θ j, hY p.1]
  have h10 : ∀ j : Fin d, ∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 = 0 := by
    intro j
    refine Int.eq_zero_of_abs_lt_dvd (x3 _ ?_) ?_
    · rw [AddSubgroup.mem_comap, mul_add_mul_eq_of_mem_mkImp]
      refine ⟨Δ * θ ^ (j : ℕ), 0, fun i => ?_⟩
      rw [eqSum_eq_sum_fin, Pi.zero_apply, mul_zero, add_zero, mul_assoc, hT.mul_eq_sum_mem]
    · have : |∑ p : μ × Fin d, (l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2| < w := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_lt (lt_of_le_of_lt ?_ hsize)
        calc ∑ p, |(l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2|
            ≤ ∑ _p : μ × Fin d, (B : ℝ) *
                Real.exp (Y + (d + 1) * mulAddOnePowDef d * Arithmetic2.NSFactPrimeField.oneAddLog4 F) := by
              gcongr with p
              rw [abs_mul]
              exact mul_le_mul (by exact_mod_cast hl p) (h9 j p) (abs_nonneg _) (by positivity)
          _ = _ := by simp [mul_assoc]
      exact_mod_cast this
  obtain ⟨hsum, x4⟩ := sum_fin_smul_sumMem hT y l h10
  by_contra h11
  refine x4 h11 (hrel _ (fun i => ?_) hsum)
  have h := logMax_sum_mem_le_add_card Finset.univ (fun a : Fin d => l (i, a) • sumMemRangeNatDegreeSub f θ a)
    (B := Real.log B + ((d + 1) * mulAddOnePowDef d * Arithmetic2.NSFactPrimeField.oneAddLog4 F + d))
    (by linarith [Real.log_nonneg h8, (d.cast_nonneg : (0 : ℝ) ≤ d)]) fun a _ => by
      linarith [logMax_smul_le_logPlus (l (i, a)) (sumMemRangeNatDegreeSub f θ a), logMax_sumMem_le_add hT a,
        logPlus_le_log3 h8 (by exact_mod_cast hl (i, a))]
  rw [Finset.card_univ, Fintype.card_fin] at h
  linarith

theorem fin_eq_gt_eqSum {d : ℕ} {θ : 𝓞 F}
    (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ))) (hd : finrank ℚ F = d)
    {μ : Type} [Fintype μ] [DecidableEq μ] (v : μ × Fin d → μ × Fin d → ℤ)
    (fn94 : (Matrix.of v).det ≠ 0) :
    ∃ e : μ → μ × Fin d, (Matrix.of fun k i => eqSumFin θ (v (e k)) i).det ≠ 0 := by
  classical
  let φ : (μ × Fin d → ℚ) →ₗ[ℚ] (μ → F) := LinearMap.pi fun i =>
    ∑ a : Fin d, (LinearMap.proj (i, a) : (μ × Fin d → ℚ) →ₗ[ℚ] ℚ).smulRight ((θ : F) ^ (a : ℕ))
  have hφ : ∀ m i, φ m i = ∑ a : Fin d, m (i, a) • (θ : F) ^ (a : ℕ) := fun m i => by simp [φ]
  have hinj : LinearMap.ker φ = ⊥ := LinearMap.ker_eq_bot'.2 fun m hm => funext fun p => by
    have h := congrFun hm p.1
    rw [hφ, Pi.zero_apply] at h
    exact Fintype.linearIndependent_iff.1 hind (fun a => m (p.1, a)) h p.2
  let r : μ × Fin d → (μ → F) := fun b => φ fun p => (v b p : ℚ)
  have hr : LinearIndependent ℚ r := by
    refine LinearIndependent.map' ?_ φ hinj
    have h : ((Int.castRingHom ℚ).mapMatrix (Matrix.of v)).det ≠ 0 := by
      rw [← RingHom.map_det, eq_intCast]
      exact Int.cast_ne_zero.2 fn94
    exact Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h.isUnit)
  have hcard : Fintype.card (μ × Fin d) = finrank ℚ (μ → F) := by
    simp [Module.finrank_pi_fintype, hd, Fintype.card_prod, mul_comm]
  have h9 : ∀ z : μ → F, z ∈ Submodule.span F (Set.range r) := fun z =>
    Submodule.span_le_restrictScalars ℚ F _
      (by rw [hr.span_eq_top_of_card_eq_finrank' hcard]; trivial)
  obtain ⟨s, hs, h10, hli⟩ := exists_linearIndependent F (Set.range r)
  let bs : Basis s F (μ → F) :=
    Basis.mk hli (by rw [Subtype.range_coe, h10]; exact fun z _ => h9 z)
  let e₀ : s ≃ μ := bs.indexEquiv (Pi.basisFun F μ)
  choose e he using fun k : μ => hs (e₀.symm k).2
  have x2 := (Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 (hli.comp _ e₀.symm.injective))
  refine ⟨e, fun h0 => x2.ne_zero ?_⟩
  have h11 : (algebraMap (𝓞 F) F).mapMatrix (Matrix.of fun k i => eqSumFin θ (v (e k)) i) =
      Matrix.of fun k => ((e₀.symm k : s) : μ → F) := by
    ext k i
    rw [Matrix.of_apply, ← he k]
    simp [eqSum_eq_sum_fin, r, hφ, Rat.smul_def, zsmul_eq_mul]
  have h1 := congrArg (algebraMap (𝓞 F) F) h0
  rw [RingHom.map_det, h11, map_zero] at h1
  exact h1

theorem eq_gt_mul_add_of_exists_field (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ] : ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ),
      0 ≤ L → (∀ i, Arithmetic2.NSFactPrimeField.logMaxOne (y i) ≤ Y) → L + Y + C * Arithmetic2.NSFactPrimeField.oneAddLog4 F ≤ Real.log w →
      (∀ c : μ → 𝓞 F, (∀ i, Arithmetic2.NSFactPrimeField.logMaxOne (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
      ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
        (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
          Arithmetic2.NSFactPrimeField.logMaxOne (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * Arithmetic2.NSFactPrimeField.oneAddLog4 F ∧
          Arithmetic2.NSFactPrimeField.logMaxOne (t b) ≤ 2 * Real.log w ∧ Arithmetic2.NSFactPrimeField.logMaxOne (v b i) ≤ 2 * Real.log w := by
  classical
  obtain ⟨x3, x4⟩ := dvd_sub_and_logMax_of_exists_field d
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (mulAddOnePowDef d : ℝ)
  set C₁ : ℝ := (d + 1) * K + 2 * d + M + 2 with hC₁
  set C₂ : ℝ := max x3 0
  refine ⟨C₁ + d * K + 3 * M + 2 * d + C₂ + 3, fun F _ _ hd y w L Y hL hY hw hrel => ?_⟩
  set C : ℝ := C₁ + d * K + 3 * M + 2 * d + C₂ + 3 with hC
  set D : ℝ := Arithmetic2.NSFactPrimeField.oneAddLog4 F
  have hD1 : 1 ≤ D := one_le_oneAdd2
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have h9 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h10 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hCD : C * D = C₁ * D + d * K * D + 3 * M * D + 2 * d * D + C₂ * D + 3 * D := by
    rw [hC]; ring
  have h11 : (d + 1) * K * D + (2 * d + M + 2) ≤ C₁ * D := by
    rw [hC₁]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * d + M + 2) (sub_nonneg.2 hD1)]
  have h14 : 0 ≤ C₁ * D := le_trans (by positivity) h11
  have h15 : (M : ℝ) ≤ M * D := le_mul_of_one_le_right h9 hD1
  have h16 : (d : ℝ) ≤ d * D := le_mul_of_one_le_right h10 hD1
  have h17 : 0 ≤ d * K * D := by positivity
  have h18 : x3 * D ≤ C₂ * D := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have h19 : 0 ≤ C₂ * D := mul_nonneg (le_max_right _ _) (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i₀⟩⟩
  · exact ⟨0, 0, by simp, isEmptyElim⟩
  have h20 : 0 ≤ Y := (zero_le_logMax3 (y i₀)).trans (hY i₀)
  have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.2 fun h => by simp [h] at hw; linarith
  have h22 : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have h24 : 0 ≤ Real.log w := Real.log_nonneg h22
  set B : ℕ := ⌊Real.exp (L - C₁ * D)⌋₊
  obtain hB0 | hB1 := Nat.eq_zero_or_pos B
  ·
    have h25 : L < C₁ * D := by
      have := Nat.floor_eq_zero.1 hB0
      rw [← Real.exp_zero, Real.exp_lt_exp] at this
      linarith
    have h26 : Arithmetic2.NSFactPrimeField.logMaxOne (w : 𝓞 F) = Real.log w := by
      have := logMax_eq_logPlus (F := F) w
      rwa [Int.cast_natCast, logPlus_eq_log hw1] at this
    refine ⟨0, fun b i => (1 : Matrix μ μ (𝓞 F)) b i, ?_, fun b i => ?_⟩
    · have : (Matrix.of fun b i => (0 : μ → 𝓞 F) b * y i + w * (1 : Matrix μ μ (𝓞 F)) b i) =
          (w : 𝓞 F) • (1 : Matrix μ μ (𝓞 F)) := by
        ext b i
        simp
      rw [this, Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ (by exact_mod_cast (by omega : w ≠ 0))
    · obtain rfl | h := eq_or_ne b i
      · simp only [Pi.zero_apply, zero_mul, zero_add, Matrix.one_apply_eq, mul_one, h26, logMax_zero_eq_zero,
          logMax_one_eq_zero]
        refine ⟨?_, ?_, ?_⟩ <;> linarith
      · simp only [Pi.zero_apply, zero_mul, zero_add, Matrix.one_apply_ne h, mul_zero, logMax_zero_eq_zero]
        refine ⟨?_, ?_, ?_⟩ <;> linarith
  have h8 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have h27 : (B : ℝ) ≤ Real.exp (L - C₁ * D) := Nat.floor_le (Real.exp_pos _).le
  have h28 : Real.exp (L - C₁ * D) < B + 1 := Nat.lt_floor_add_one _
  obtain ⟨θ, f, Δ, co, hT⟩ := finrankEq F d hd
  have hθ : Arithmetic2.NSFactPrimeField.logMaxOne θ ≤ K * D := hT.logMaxOneLeMulAdd
  have hsize : (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) < w := calc
    _ ≤ Real.exp M * Real.exp (L - C₁ * D) * Real.exp (Y + (d + 1) * K * D) := by
        gcongr
        linarith [Real.add_one_le_exp (M : ℝ)]
    _ = Real.exp (M + (L - C₁ * D) + (Y + (d + 1) * K * D)) := by
      rw [← Real.exp_add, ← Real.exp_add]
    _ < Real.exp (Real.log w) := Real.exp_lt_exp.2 (by linarith)
    _ = w := Real.exp_log (by linarith)
  have h6 : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by
    linarith [(Real.log_le_iff_le_exp (by linarith)).2 h27]
  have hU : ∀ m : μ × Fin d → ℤ,
      (w : ℤ) • m ∈ (mk'ImpEq y w).comap (eqSumFin (d := d) θ) := by
    intro m
    rw [AddSubgroup.mem_comap, mul_add_mul_eq_of_mem_mkImp, map_zsmul]
    exact ⟨0, eqSumFin θ m, fun i => by simp⟩
  obtain ⟨v, x5, x2, h29⟩ := fintypeAdd3
    fintypeAdd2 (μ × Fin d) _ w B (by omega) hB1 hU
    (impAbs_mkImp_comap_eqSum hT y w B hB1 hY hsize h6 hrel)
  rw [← hM] at h29
  obtain ⟨e, he⟩ := fin_eq_gt_eqSum (NSAbsLeMul2.linearIndependent_fin_eq_gt d θ
      hT.linearIndependent) hd v x2
  choose P U hP using fun k => (mul_add_mul_eq_of_mem_mkImp y w _).1 (AddSubgroup.mem_comap.1 (x5 (e k)))
  choose T x6 x7 using fun k => x4 F hd (P k) w (by exact_mod_cast (by omega : w ≠ 0))
  choose Q hQ using x6
  have hentry : ∀ k i, T k * y i + w * (U k i + Q k * y i) = eqSumFin θ (v (e k)) i := by
    intro k i
    rw [← hP k i]
    linear_combination (-(y i)) * (by simpa using hQ k : P k - T k = w * Q k)
  have hsq : √((M : ℝ) / B) ≤ Real.exp (M + (C₁ * D - L) / 2) := by
    rw [show (M : ℝ) + (C₁ * D - L) / 2 = (2 * M + (C₁ * D - L)) / 2 by ring, Real.exp_half]
    gcongr
    rw [div_le_iff₀ (by linarith), Real.exp_add]
    have hu := Real.exp_pos (C₁ * D - L)
    have huv : Real.exp (C₁ * D - L) * Real.exp (L - C₁ * D) = 1 := by rw [← Real.exp_add]; simp
    have h2 : 1 ≤ 2 * (Real.exp (C₁ * D - L) * B) := by
      linarith [mul_lt_mul_of_pos_left h28 hu, mul_le_mul_of_nonneg_left h8 hu.le]
    linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * (M : ℝ)))
      (by positivity : 0 ≤ Real.exp (C₁ * D - L) * B), mul_le_mul_of_nonneg_left h2 h9]
  have h30 : ∀ k i,
      Arithmetic2.NSFactPrimeField.logMaxOne (eqSumFin θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) * D := by
    intro k i
    have h33 : ∀ p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C₁ * D - L) / 2) := by
      intro p
      refine (h29 (e k) p).trans ?_
      rw [show Real.log w + 2 * M + (C₁ * D - L) / 2 = Real.log w + M + (M + (C₁ * D - L) / 2)
        by ring, Real.exp_add, Real.exp_add, Real.exp_log (by linarith), mul_assoc]
      gcongr
      exact Real.add_one_le_exp _
    have := logMax_eqSum_le_add θ (v (e k)) i (by linarith) fun a => h33 (i, a)
    have := mul_le_mul_of_nonneg_left hθ h10
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, by simpa only [hentry] using he, fun k i => ?_⟩
  have h34 : Arithmetic2.NSFactPrimeField.logMaxOne (T k) ≤ Real.log w + x3 * D := by simpa only [logPlus_eq_log hw1] using x7 k
  have h35 : Arithmetic2.NSFactPrimeField.logMaxOne (T k * y i) ≤ Real.log w + x3 * D + Y := by
    linarith [logMax_mul_le_logMax_add_logMax (T k) (y i), hY i]
  refine ⟨by rw [hentry]; linarith [h30 k i], by linarith, ?_⟩
  have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = eqSumFin θ (v (e k)) i + -(T k * y i) := by
    rw [← hentry]; ring
  have h1 := logMax_le_logMax_mul2 hw1 (U k i + Q k * y i)
  have h2 := logMax_add_le_max_logMax_add_one (eqSumFin θ (v (e k)) i) (-(T k * y i))
  rw [logMax_sub_eq_logMax, ← hsub] at h2
  have h3 : max (Arithmetic2.NSFactPrimeField.logMaxOne (eqSumFin θ (v (e k)) i)) (Arithmetic2.NSFactPrimeField.logMaxOne (T k * y i)) ≤
      2 * Real.log w - 1 :=
    max_le (by linarith [h30 k i]) (by linarith)
  linarith

end ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize
