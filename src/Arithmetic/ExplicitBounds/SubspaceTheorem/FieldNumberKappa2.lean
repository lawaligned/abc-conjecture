import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa2
import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa5
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField NumberField.mixedEmbedding

namespace NSAlgebraMapLe

variable {K : Type} [Field K] [NumberField K]

theorem one_le_abs_discr_abs : 1 ≤ |(discr K : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

def minkowskiBoundOneToReal (K : Type) [Field K] [NumberField K] : ℝ := (minkowskiBound K 1).toReal

def minkowskiBoundAddOne (K : Type) [Field K] [NumberField K] : ℝ :=
  (minkowskiBoundOneToReal K + 1) / (convexBodyLTFactor K : ℝ)

theorem minkowskiBound_eq_inv_pow : minkowskiBoundOneToReal K =
    (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K := by
  rw [minkowskiBoundOneToReal, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, Int.norm_eq_abs]

theorem minkowskiBound_le_pow_finrank : minkowskiBoundOneToReal K ≤ 2 ^ Module.finrank ℚ K * √|(discr K : ℝ)| := by
  rw [minkowskiBound_eq_inv_pow]
  have h1 : (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K ≤ 1 := pow_le_one₀ (by norm_num) (by
      norm_num)
  calc (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K
      ≤ 1 * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K := by gcongr
    _ = 2 ^ Module.finrank ℚ K * √|(discr K : ℝ)| := by ring

theorem zero_le_minkowskiBound : 0 ≤ minkowskiBoundOneToReal K := ENNReal.toReal_nonneg

theorem zero_lt_convexBodyLTFactor : 0 < (convexBodyLTFactor K : ℝ) := by
  have := convexBodyLTFactor_ne_zero K
  positivity

theorem zero_lt_minkowskiBound : 0 < minkowskiBoundAddOne K := by
  unfold minkowskiBoundAddOne
  have := zero_lt_convexBodyLTFactor (K := K)
  have := zero_le_minkowskiBound (K := K)
  positivity

theorem minkowskiBound_le_exp_finrank : minkowskiBoundAddOne K ≤
    Real.exp (((Module.finrank ℚ K : ℝ) + 1) * (1 + Real.log |(discr K : ℝ)|)) := by
  have hD1 := one_le_abs_discr_abs (K := K)
  set D := |(discr K : ℝ)| with hD
  set e := Module.finrank ℚ K with he
  have hfac : (1 : ℝ) ≤ (convexBodyLTFactor K : ℝ) := by
    exact_mod_cast one_le_convexBodyLTFactor K
  have hm0 := zero_le_minkowskiBound (K := K)
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hsq : √D ≤ D := by
    calc √D ≤ √(D ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = D := Real.sqrt_sq (by linarith)
  have hp : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have h1 : minkowskiBoundAddOne K ≤ minkowskiBoundOneToReal K + 1 := div_le_self (by linarith) hfac
  have h2 : minkowskiBoundOneToReal K + 1 ≤ 2 ^ (e + 1) * D := by
    have := minkowskiBound_le_pow_finrank (K := K)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 ^ e)]
  have h3 : (2 : ℝ) ^ (e + 1) ≤ Real.exp ((e : ℝ) + 1) := by
    have h8 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc (2 : ℝ) ^ (e + 1) ≤ Real.exp 1 ^ (e + 1) := pow_le_pow_left₀ (by norm_num) h8 _
      _ = Real.exp ((e : ℝ) + 1) := by
          rw [← Real.exp_nat_mul]
          push_cast
          ring_nf
  have h4 : D ≤ Real.exp (((e : ℝ) + 1) * Real.log D) := by
    calc D = Real.exp (Real.log D) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (((e : ℝ) + 1) * Real.log D) := by
          apply Real.exp_le_exp.mpr
          have : (0 : ℝ) ≤ e := Nat.cast_nonneg e
          nlinarith
  calc minkowskiBoundAddOne K ≤ 2 ^ (e + 1) * D := h1.trans h2
    _ ≤ Real.exp ((e : ℝ) + 1) * Real.exp (((e : ℝ) + 1) * Real.log D) :=
        mul_le_mul h3 h4 (by linarith) (Real.exp_pos _).le
    _ = Real.exp (((e : ℝ) + 1) * (1 + Real.log D)) := by
        rw [← Real.exp_add]
        ring_nf

theorem minkowskiBound_eq_ofReal_absNorm (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    minkowskiBound K I = ENNReal.ofReal
      (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        minkowskiBound K 1 := by
  unfold minkowskiBound
  rw [volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis]
  simp [mul_assoc]

theorem zero_lt_absNorm_fractionalIdeal (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    0 < (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
  have h1 : FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
    (map_ne_zero _).mpr I.ne_zero
  have h2 := FractionalIdeal.absNorm_nonneg (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
  have : (0 : ℚ) < FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
    lt_of_le_of_ne h2 (Ne.symm h1)
  exact_mod_cast this

theorem ne_zero_and_infinitePlace (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)
    (f : InfinitePlace K → NNReal)
    (h : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        (minkowskiBoundOneToReal K + 1) ≤ (convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧
      ∀ w : InfinitePlace K, w a < f w := by
  apply exists_ne_zero_mem_ideal_lt
  rw [minkowskiBound_eq_ofReal_absNorm, convexBodyLT_volume]
  have hfin : minkowskiBound K 1 = ENNReal.ofReal (minkowskiBoundOneToReal K) :=
    (ENNReal.ofReal_toReal (minkowskiBound_lt_top K 1).ne).symm
  have hN := zero_lt_absNorm_fractionalIdeal I
  rw [hfin, ← ENNReal.ofReal_mul hN.le]
  rw [show (convexBodyLTFactor K : ENNReal) * ((∏ w, f w ^ w.mult : NNReal) : ENNReal) =
      ENNReal.ofReal ((convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult) by
    rw [show (convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult =
        ((convexBodyLTFactor K * ∏ w, f w ^ w.mult : NNReal) : ℝ) by push_cast; ring,
      ENNReal.ofReal_coe_nnreal]
    simp [ENNReal.coe_mul, convexBodyLTFactor]]
  have hlt : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      minkowskiBoundOneToReal K <
      (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        (minkowskiBoundOneToReal K + 1) := by nlinarith
  rw [ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt' h (lt_of_le_of_lt (by
    have := zero_le_minkowskiBound (K := K); positivity) hlt))]
  exact lt_of_lt_of_le hlt h

theorem ne_zero_and_infinitePlace_mul_lt_minkowskiBound (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)
    (g : InfinitePlace K → ℝ) (hg : ∀ w, 0 < g w) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧ ∀ w : InfinitePlace K,
      w a * g w < (minkowskiBoundAddOne K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
          ∏ w, g w ^ w.mult) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
  set X := minkowskiBoundAddOne K *
    (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      ∏ w, g w ^ w.mult with hX
  have hN := zero_lt_absNorm_fractionalIdeal I
  have hK := zero_lt_minkowskiBound (K := K)
  have hG : 0 < ∏ w, g w ^ w.mult := Finset.prod_pos (fun w _ => pow_pos (hg w) _)
  have h6 : 0 < X := mul_pos (mul_pos hK hN) hG
  set ρ := X ^ ((Module.finrank ℚ K : ℝ)⁻¹) with x2
  have hρ : 0 < ρ := Real.rpow_pos_of_pos h6 _
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have h8 : ρ ^ Module.finrank ℚ K = X := Real.rpow_inv_natCast_pow h6.le hd
  have x3 : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      (minkowskiBoundOneToReal K + 1) ≤
      (convexBodyLTFactor K : ℝ) * ∏ w, (((ρ / g w).toNNReal : NNReal) : ℝ) ^ w.mult := by
    have x4 : ∏ w, (((ρ / g w).toNNReal : NNReal) : ℝ) ^ w.mult =
        minkowskiBoundAddOne K *
          (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
      simp_rw [Real.coe_toNNReal _ (div_pos hρ (hg _)).le, div_pow]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, h8, hX]
      field_simp
    rw [x4]
    apply le_of_eq
    have := zero_lt_convexBodyLTFactor (K := K)
    unfold minkowskiBoundAddOne
    field_simp
  obtain ⟨a, ha, ha0, hw⟩ := ne_zero_and_infinitePlace I (fun w => (ρ / g w).toNNReal) x3
  refine ⟨a, ha, ha0, fun w => ?_⟩
  have := hw w
  rw [Real.coe_toNNReal _ (div_pos hρ (hg w)).le] at this
  rwa [lt_div_iff₀ (hg w)] at this

theorem ne_zero_and (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧
      |((Algebra.norm ℚ a : ℚ) : ℝ)| ≤ minkowskiBoundAddOne K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
  obtain ⟨a, ha, ha0, hw⟩ := ne_zero_and_infinitePlace_mul_lt_minkowskiBound I (fun _ => 1) (fun _ => one_pos)
  refine ⟨a, ha, ha0, ?_⟩
  simp only [one_pow, Finset.prod_const_one, mul_one] at hw
  have hN := zero_lt_absNorm_fractionalIdeal I
  have hK := zero_lt_minkowskiBound (K := K)
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have h1 : ∏ w : InfinitePlace K, w a ^ w.mult ≤
      ∏ w : InfinitePlace K, ((minkowskiBoundAddOne K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ)) ^
          ((Module.finrank ℚ K : ℝ)⁻¹)) ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w a) _)
      (fun w _ => pow_le_pow_left₀ (apply_nonneg w a) (hw w).le _)
  rw [InfinitePlace.prod_eq_abs_norm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
    Real.rpow_inv_natCast_pow (mul_pos hK hN).le hd] at h1
  rw [← Rat.cast_abs]
  exact h1

theorem sum_smul_eq {n : ℕ} (x : Fin n → K) (z : K) :
    z ∈ FractionalIdeal.spanFinset (𝓞 K) Finset.univ x ↔
      ∃ c : Fin n → 𝓞 K, ∑ i, c i • x i = z := by
  rw [← Submodule.mem_span_range_iff_exists_fun]
  show z ∈ Submodule.span (𝓞 K) (x '' ↑(Finset.univ : Finset (Fin n))) ↔ _
  rw [Finset.coe_univ, Set.image_univ]

theorem mem_spanFinset_univ {n : ℕ} (x : Fin n → K) (i : Fin n) :
    x i ∈ FractionalIdeal.spanFinset (𝓞 K) Finset.univ x :=
  (sum_smul_eq x _).2 ⟨Pi.single i 1, by simp [Pi.single_apply]⟩

theorem spanFinset_univ_ne_zero {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    FractionalIdeal.spanFinset (𝓞 K) Finset.univ x ≠ 0 := by
  rw [Ne, FractionalIdeal.spanFinset_eq_zero]
  intro h
  exact hx (funext fun i => h i (Finset.mem_univ i))

omit [NumberField K] in
theorem zero_lt_infiniteNorm2 {n : ℕ} (w : InfinitePlace K) (x : Fin n → K) (hx : x ≠ 0) :
    0 < infiniteNorm2 w x := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (w.pos_iff.2 hj)
    (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove j)

omit [NumberField K] in
theorem infiniteNorm2_smul_eq_mul_infiniteNorm2 {n : ℕ} (w : InfinitePlace K) (x : Fin n → K) (t : K) :
    infiniteNorm2 w (t • x) = w t * infiniteNorm2 w x := by
  unfold infiniteNorm2
  rw [Real.mul_iSup_of_nonneg (apply_nonneg _ _)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

theorem finiteNorm2_smul_eq_mul_finiteNorm2 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (t : K) :
    finiteNorm2 v (t • x) = v t * finiteNorm2 v x := by
  unfold finiteNorm2
  rw [Real.mul_iSup_of_nonneg (apply_nonneg _ _)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

theorem zero_le_finiteNorm2_2 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finiteNorm2 v x :=
  Real.iSup_nonneg (fun _ => apply_nonneg v _)

theorem le_finiteNorm2 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ finiteNorm2 v x :=
  le_ciSup (f := fun i => v (x i)) (Set.finite_range _).bddAbove i

theorem algebraMap_le_one (v : FinitePlace K) (c : 𝓞 K) : v (algebraMap (𝓞 K) K c) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K v.maximalIdeal c

theorem sum_smul_le_finiteNorm2 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (c : Fin n → 𝓞 K) :
    v (∑ i, c i • x i) ≤ finiteNorm2 v x := by
  classical
  have key : ∀ s : Finset (Fin n), v (∑ i ∈ s, c i • x i) ≤ finiteNorm2 v x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [zero_le_finiteNorm2_2]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      refine le_trans (FinitePlace.add_le v _ _) (max_le ?_ ih)
      rw [Algebra.smul_def, map_mul]
      calc v (algebraMap (𝓞 K) K (c j)) * v (x j) ≤ 1 * v (x j) :=
            mul_le_mul_of_nonneg_right (algebraMap_le_one v _) (apply_nonneg _ _)
        _ = v (x j) := one_mul _
        _ ≤ finiteNorm2 v x := le_finiteNorm2 v x j
  exact key Finset.univ

theorem finitePlace_eq_gt_finiteNorm2_2 {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K => finiteNorm2 v x) := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  have hsub : Function.mulSupport (fun v : FinitePlace K => finiteNorm2 v x) ⊆
      ⋃ i : {i : Fin n // x i ≠ 0}, Function.mulSupport (fun v : FinitePlace K => v (x i.1)) := by
    intro v fn94
    by_contra hnot
    simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hnot
    apply fn94
    have h1 : ∀ i, v (x i) ≤ 1 := by
      intro i
      by_cases hi : x i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · exact (hnot ⟨i, hi⟩).le
    apply le_antisymm (Real.iSup_le h1 zero_le_one)
    rw [← hnot ⟨j, hj⟩]
    exact le_finiteNorm2 v x j
  exact Set.Finite.subset (Set.finite_iUnion (fun i => FinitePlace.hasFiniteMulSupport i.2)) hsub

theorem one_le_abs_norm {n : ℕ} (x : Fin n → K) (c : Fin n → 𝓞 K)
    (hz : ∑ i, c i • x i ≠ 0) :
    1 ≤ |((Algebra.norm ℚ (∑ i, c i • x i) : ℚ) : ℝ)| * ∏ᶠ v : FinitePlace K, finiteNorm2 v x := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hz
  have hpf := prod_abs_eq_one hz
  rw [InfinitePlace.prod_eq_abs_norm] at hpf
  rw [← hpf, Rat.cast_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hz) (fun v => apply_nonneg v _)
    (finitePlace_eq_gt_finiteNorm2_2 x hx) (fun v => sum_smul_le_finiteNorm2 v x c)

theorem ne_zero_and_isIntegral_mul_and_infinitePlace {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    ∃ μ : K, μ ≠ 0 ∧ (∀ i, IsIntegral ℤ (μ * x i)) ∧ (∀ w : InfinitePlace K,
      w μ * infiniteNorm2 w x ≤ (minkowskiBoundAddOne K ^ 2 * relativeLogHeight2 x) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) ∧
      0 < relativeLogHeight2 x := by
  set a := FractionalIdeal.spanFinset (𝓞 K) Finset.univ x with ha
  have ha0 : a ≠ 0 := spanFinset_univ_ne_zero x hx
  set x2 : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ := Units.mk0 a ha0 with hau
  set x3 : ℝ := (FractionalIdeal.absNorm a : ℝ) with x4
  have h8 : 0 < x3 := zero_lt_absNorm_fractionalIdeal x2
  set P : ℝ := ∏ᶠ v : FinitePlace K, finiteNorm2 v x with x5
  have hP : 0 ≤ P := finprod_nonneg (fun v => zero_le_finiteNorm2_2 v x)
  set m : InfinitePlace K → ℝ := fun w => infiniteNorm2 w x with h9
  have hm : ∀ w, 0 < m w := fun w => zero_lt_infiniteNorm2 w x hx
  have hG : 0 < ∏ w, m w ^ w.mult := Finset.prod_pos (fun w _ => pow_pos (hm w) _)
  have hK := zero_lt_minkowskiBound (K := K)
  have h1 : 1 ≤ minkowskiBoundAddOne K * x3 * P := by
    obtain ⟨z, hz, h10, x6⟩ := ne_zero_and x2
    obtain ⟨c, rfl⟩ := (sum_smul_eq x z).1 hz
    exact (one_le_abs_norm x c h10).trans (mul_le_mul_of_nonneg_right x6 hP)
  have h11 : 0 < P := pos_of_mul_pos_right (lt_of_lt_of_le one_pos h1) (mul_pos hK h8).le
  have h14 : relativeLogHeight2 x = (∏ w, m w ^ w.mult) * P := rfl
  obtain ⟨t, ht, x7, h15⟩ := ne_zero_and_infinitePlace_mul_lt_minkowskiBound x2⁻¹ m hm
  have h16 : (FractionalIdeal.absNorm
      ((x2⁻¹ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) = x3⁻¹ := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, Rat.cast_inv]
    rfl
  rw [h16] at h15
  set X := minkowskiBoundAddOne K * x3⁻¹ * ∏ w, m w ^ w.mult with hX
  have h6 : 0 < X := mul_pos (mul_pos hK (inv_pos.2 h8)) hG
  have h17 : X ≤ minkowskiBoundAddOne K ^ 2 * relativeLogHeight2 x := by
    rw [h14]
    have hinv : x3⁻¹ ≤ minkowskiBoundAddOne K * P := by
      rw [inv_eq_one_div, div_le_iff₀ h8]
      calc 1 ≤ minkowskiBoundAddOne K * x3 * P := h1
        _ = minkowskiBoundAddOne K * P * x3 := by ring
    calc X = minkowskiBoundAddOne K * (∏ w, m w ^ w.mult) * x3⁻¹ := by rw [hX]; ring
      _ ≤ minkowskiBoundAddOne K * (∏ w, m w ^ w.mult) * (minkowskiBoundAddOne            K * P) :=
          mul_le_mul_of_nonneg_left hinv (mul_pos hK hG).le
      _ = minkowskiBoundAddOne K ^ 2 * ((∏ w, m w ^ w.mult) * P) := by ring
  have hint : ∀ i, IsIntegral ℤ (t * x i) := by
    intro i
    have hmem : t * x i ∈ ((x2⁻¹ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
          (x2 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
      FractionalIdeal.mul_mem_mul ht (mem_spanFinset_univ x i)
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one] at hmem
    obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 hmem
    rw [← hc]
    exact RingOfIntegers.isIntegral_coe c
  refine ⟨t, x7, hint, fun w => ?_, by rw [h14]; exact mul_pos hG h11⟩
  exact (h15 w).le.trans (Real.rpow_le_rpow h6.le h17 (by positivity))

end NSAlgebraMapLe

theorem fieldNumber_kappa36 : FieldNumberFieldFinrank11 kappa36 := by
  intro n d K _ _ hd x hx
  subst hd
  obtain ⟨μ, hμ0, hint, hw, hR⟩ := NSAlgebraMapLe.ne_zero_and_isIntegral_mul_and_infinitePlace x hx
  set s : ℝ := 1 + Real.log |(discr K : ℝ)| with hs
  set κ := NSAlgebraMapLe.minkowskiBoundAddOne K with x2
  have h8 : 0 < κ := NSAlgebraMapLe.zero_lt_minkowskiBound
  have hD1 := NSAlgebraMapLe.one_le_abs_discr_abs (K := K)
  have hs0 : 0 ≤ s := by
    have := Real.log_nonneg hD1
    rw [hs]
    linarith
  have h9 : κ ≤ Real.exp (((Module.finrank ℚ K : ℝ) + 1) * s) :=
    NSAlgebraMapLe.minkowskiBound_le_exp_finrank
  have hC : ((kappa36 (Module.finrank ℚ K) : ℕ) : ℝ) * s =
      ((Module.finrank ℚ K : ℝ) + 1) * s + ((Module.finrank ℚ K : ℝ) + 1) * s := by
    simp only [kappa36]
    push_cast
    ring
  have h10 : κ ^ 2 ≤ Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) := by
    rw [hC, Real.exp_add, sq]
    exact mul_le_mul h9 h9 h8.le (Real.exp_pos _).le
  have h11 : 1 ≤ Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) :=
    Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hs0)
  have h14 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  refine ⟨μ, hμ0, hint, fun w => ?_, ?_⟩
  · rw [NSAlgebraMapLe.infiniteNorm2_smul_eq_mul_infiniteNorm2, Real.exp_add]
    have h15 : relativeLogHeight2 x ^ ((Module.finrank ℚ K : ℝ)⁻¹) = Real.exp (affineHeight2 x) := by
      rw [Real.rpow_def_of_pos hR]
      unfold affineHeight2
      rw [div_eq_mul_inv]
    have h16 : (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹) ≤
        Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) := by
      calc (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹)
          ≤ (Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s)) ^
              ((Module.finrank ℚ K : ℝ)⁻¹) :=
            Real.rpow_le_rpow (by positivity) h10 (by positivity)
        _ ≤ (Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h11 (inv_le_one_of_one_le₀ h14)
        _ = Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) := Real.rpow_one _
    calc w μ * infiniteNorm2 w x ≤ (κ ^ 2 * relativeLogHeight2 x) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := hw w
      _ = relativeLogHeight2 x ^ ((Module.finrank ℚ K : ℝ)⁻¹) * (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
          rw [Real.mul_rpow (by positivity) hR.le, mul_comm]
      _ ≤ Real.exp (affineHeight2 x) * Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) :=
          mul_le_mul (le_of_eq h15) h16 (by positivity) (Real.exp_pos _).le
  · have hfin : ∏ᶠ v : FinitePlace K, finiteNorm2 v (μ • x) =
        (∏ᶠ v : FinitePlace K, v μ) * ∏ᶠ v : FinitePlace K, finiteNorm2 v x := by
      simp_rw [NSAlgebraMapLe.finiteNorm2_smul_eq_mul_finiteNorm2]
      exact finprod_mul_distrib (f := fun v : FinitePlace K => v μ)
        (g := fun v : FinitePlace K => finiteNorm2 v x) (FinitePlace.hasFiniteMulSupport hμ0)
        (NSAlgebraMapLe.finitePlace_eq_gt_finiteNorm2_2 x hx)
    have hpf := prod_abs_eq_one hμ0
    have h17 : 0 < ∏ w : InfinitePlace K, infiniteNorm2 w x ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (NSAlgebraMapLe.zero_lt_infiniteNorm2 w x hx) _
    have hP0 : 0 ≤ ∏ᶠ v : FinitePlace K, finiteNorm2 v x :=
      finprod_nonneg fun v => NSAlgebraMapLe.zero_le_finiteNorm2_2 v x
    have h18 : 0 ≤ ∏ᶠ v : FinitePlace K, v μ := finprod_nonneg fun v => apply_nonneg v μ
    have h19 : relativeLogHeight2 x = (∏ w : InfinitePlace K, infiniteNorm2 w x ^ w.mult) *
        ∏ᶠ v : FinitePlace K, finiteNorm2 v x := rfl
    have x3 : (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, infiniteNorm2 w x ^ w.mult ≤
        κ ^ 2 * relativeLogHeight2 x := by
      calc (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, infiniteNorm2 w x ^ w.mult
          = ∏ w : InfinitePlace K, (w μ * infiniteNorm2 w x) ^ w.mult := by
            rw [← Finset.prod_mul_distrib]
            simp_rw [mul_pow]
        _ ≤ ∏ w : InfinitePlace K, ((κ ^ 2 * relativeLogHeight2 x) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) ^ w.mult :=
            Finset.prod_le_prod₀
              (fun w _ => pow_nonneg (mul_nonneg (apply_nonneg _ _)
                (NSAlgebraMapLe.zero_lt_infiniteNorm2 w x hx).le) _)
              (fun w _ => pow_le_pow_left₀ (mul_nonneg (apply_nonneg _ _)
                (NSAlgebraMapLe.zero_lt_infiniteNorm2 w x hx).le) (hw w) _)
        _ = κ ^ 2 * relativeLogHeight2 x := by
            rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
              Real.rpow_inv_natCast_pow (mul_pos (pow_pos h8 2) hR).le Module.finrank_pos.ne']
    have x4 : ∏ w : InfinitePlace K, w μ ^ w.mult ≤ κ ^ 2 * ∏ᶠ v : FinitePlace K, finiteNorm2 v x := by
      refine le_of_mul_le_mul_right ?_ h17
      calc (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, infiniteNorm2 w x ^ w.mult
          ≤ κ ^ 2 * relativeLogHeight2 x := x3
        _ = κ ^ 2 * (∏ᶠ v : FinitePlace K, finiteNorm2 v x) *
            ∏ w : InfinitePlace K, infiniteNorm2 w x ^ w.mult := by rw [h19]; ring
    have hE : Real.exp (-((kappa36 (Module.finrank ℚ K) : ℝ) * s)) * κ ^ 2 ≤ 1 := by
      rw [Real.exp_neg]
      calc (Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s))⁻¹ * κ ^ 2
          ≤ (Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s))⁻¹ *
              Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) :=
            mul_le_mul_of_nonneg_left h10 (inv_nonneg.2 (Real.exp_pos _).le)
        _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
    rw [hfin]
    calc Real.exp (-((kappa36 (Module.finrank ℚ K) : ℝ) * s))
        = Real.exp (-((kappa36 (Module.finrank ℚ K) : ℝ) * s)) *
            ((∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ᶠ v : FinitePlace K, v μ) := by
          rw [hpf, mul_one]
      _ ≤ Real.exp (-((kappa36 (Module.finrank ℚ K) : ℝ) * s)) *
            (κ ^ 2 * (∏ᶠ v : FinitePlace K, finiteNorm2 v x) * ∏ᶠ v : FinitePlace K, v μ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right x4 h18) (Real.exp_pos _).le
      _ = (Real.exp (-((kappa36 (Module.finrank ℚ K) : ℝ) * s)) * κ ^ 2) *
            ((∏ᶠ v : FinitePlace K, finiteNorm2 v x) * ∏ᶠ v : FinitePlace K, v μ) := by ring
      _ ≤ 1 * ((∏ᶠ v : FinitePlace K, finiteNorm2 v x) * ∏ᶠ v : FinitePlace K, v μ) :=
          mul_le_mul_of_nonneg_right hE (mul_nonneg hP0 h18)
      _ = (∏ᶠ v : FinitePlace K, v μ) * ∏ᶠ v : FinitePlace K, finiteNorm2 v x := by ring

end ExplicitBounds2.SubspaceTheorem2
