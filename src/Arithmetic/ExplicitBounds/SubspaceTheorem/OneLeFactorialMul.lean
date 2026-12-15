import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber23
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Matrix Finset

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem det_le_factorial_mul_prod_mul_prod {A : Type*} [CommRing A] [Nontrivial A] (abv : AbsoluteValue A ℝ)
    (Y : Matrix (Fin n) (Fin n) A) (c l : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (hl : ∀ j, 0 ≤ l j)
    (hY : ∀ i j, abv (Y i j) ≤ c i * l j) :
    abv Y.det ≤ n.factorial * ((∏ i, c i) * ∏ j, l j) := by
  calc abv Y.det = abv (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, Y (σ i) i) :=
        congr_arg abv (det_apply _)
    _ ≤ ∑ σ : Equiv.Perm (Fin n), abv (Equiv.Perm.sign σ • ∏ i, Y (σ i) i) := abv.sum_le _ _
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ i, abv (Y (σ i) i) :=
        sum_congr rfl fun σ _ => by rw [abv.map_units_int_smul, abv.map_prod]
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ∏ i, (c (σ i) * l i) :=
        sum_le_sum fun σ _ => prod_le_prod₀ (fun i _ => abv.nonneg _) fun i _ => hY _ _
    _ = ∑ _σ : Equiv.Perm (Fin n), (∏ i, c i) * ∏ j, l j := by
        refine sum_congr rfl fun σ _ => ?_
        rw [prod_mul_distrib, Equiv.prod_comp σ c]
    _ = n.factorial * ((∏ i, c i) * ∏ j, l j) := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private theorem sum_mem_le4 (v : FinitePlace K) {ι : Type*} (s : Finset ι) (f : ι → K) (M :
    ℝ)
    (hM : 0 ≤ M) (hf : ∀ i ∈ s, v (f i) ≤ M) : v (∑ i ∈ s, f i) ≤ M :=
  Finset.sum_induction f (fun y => v y ≤ M)
    (fun p q hp hq => (FinitePlace.add_le v p q).trans (max_le hp hq)) (by simpa using hM) hf

private theorem det_le_prod (v : FinitePlace K) (Y : Matrix (Fin n) (Fin n) K) (c : Fin n →
    ℝ)
    (hc : ∀ i, 0 ≤ c i) (hY : ∀ i j, v (Y i j) ≤ c i) : v Y.det ≤ ∏ i, c i := by
  rw [det_apply]
  refine sum_mem_le4 v _ _ _ (prod_nonneg fun i _ => hc i) fun σ _ => ?_
  rw [FinitePlace.coe_apply, AbsoluteValue.map_units_int_smul, AbsoluteValue.map_prod]
  calc ∏ i, v.val (Y (σ i) i) ≤ ∏ i, c (σ i) :=
        prod_le_prod₀ (fun i _ => v.val.nonneg _) fun i _ => hY _ _
    _ = ∏ i, c i := Equiv.prod_comp σ c

theorem prod_le_prod_mem {ι : Type*} (f : ι → ℝ) (hf : Function.HasFiniteMulSupport f)
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (T : Finset ι) : ∏ᶠ i, f i ≤ ∏ i ∈ T, f i := by
  classical
  have hsub : Function.mulSupport f ⊆ ↑(T ∪ Set.Finite.toFinset hf) := fun i hi =>
    Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hf).2 hi))
  rw [finprod_eq_prod_of_mulSupport_subset f hsub,
    ← prod_sdiff (subset_union_left : T ⊆ T ∪ Set.Finite.toFinset hf)]
  exact mul_le_of_le_one_left (prod_nonneg fun i _ => h0 i)
    (prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i)

private theorem le_one12 (v : FinitePlace K) {α : K} (hα : IsIntegral ℤ α) : v α ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (⟨α, hα⟩ : 𝓞 K)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

theorem one_lt_absNorm2 (v : FinitePlace K) : 1 < absNormAsIdealDef v := by
  unfold absNormAsIdealDef
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

omit [NumberField K] in
theorem isIntegral_det2 (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, IsIntegral ℤ (M i j)) :
    IsIntegral ℤ M.det := by
  let M' : Matrix (Fin n) (Fin n) (𝓞 K) := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h6 : M = (algebraMap (𝓞 K) K).mapMatrix M' := by ext i j; rfl
  rw [h6, ← RingHom.map_det]
  exact RingOfIntegers.isIntegral_coe _

private theorem one_le_prod_infinitePlace {α : K} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) :
    1 ≤ ∏ w : InfinitePlace K, w α ^ w.mult := by
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hα)
  have h6 : Algebra.norm ℚ α ≠ 0 := Algebra.norm_ne_zero_iff.mpr h0
  rw [InfinitePlace.prod_eq_abs_norm, ← hz]
  rw [← hz] at h6
  have h8 : z ≠ 0 := by
    rintro rfl
    exact h6 (map_zero _)
  have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs h8
  simp only [eq_intCast]
  exact_mod_cast h1

private theorem one_le_pow_finrank {α : K} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) {H : ℝ} (hH : 1 ≤ H)
    (hw : ∀ w : InfinitePlace K, w α ≤ H) (w₀ : InfinitePlace K) :
    1 ≤ H ^ Module.finrank ℚ K * w₀ α ^ w₀.mult := by
  classical
  have h1 := one_le_prod_infinitePlace hα h0
  rw [← Finset.mul_prod_erase univ (fun w : InfinitePlace K => w α ^ w.mult) (mem_univ w₀)] at h1
  have h2 : ∏ w ∈ univ.erase w₀, w α ^ w.mult ≤ H ^ Module.finrank ℚ K := by
    calc ∏ w ∈ univ.erase w₀, w α ^ w.mult ≤ ∏ w ∈ univ.erase w₀, H ^ w.mult :=
          prod_le_prod₀ (fun w _ => pow_nonneg (w.1.nonneg _) _)
            fun w _ => pow_le_pow_left₀ (w.1.nonneg _) (hw w) _
      _ = H ^ ∑ w ∈ univ.erase w₀, w.mult := prod_pow_eq_pow_sum _ _ _
      _ ≤ H ^ ∑ w : InfinitePlace K, w.mult :=
          pow_le_pow_right₀ hH (sum_le_sum_of_subset (erase_subset _ _))
      _ = H ^ Module.finrank ℚ K := by rw [InfinitePlace.sum_mult_eq]
  calc (1 : ℝ) ≤ w₀ α ^ w₀.mult * ∏ w ∈ univ.erase w₀, w α ^ w.mult := h1
    _ ≤ w₀ α ^ w₀.mult * H ^ Module.finrank ℚ K :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (w₀.1.nonneg _) _)
    _ = H ^ Module.finrank ℚ K * w₀ α ^ w₀.mult := mul_comm _ _

private theorem prod_finitePlace_eq_prod {α : K} (h0 : α ≠ 0) :
    ∏ᶠ v : FinitePlace K, v α = (∏ w : InfinitePlace K, w α ^ w.mult)⁻¹ := by
  rw [FinitePlace.prod_eq_inv_abs_norm h0, InfinitePlace.prod_eq_abs_norm]
  push_cast
  rfl

private theorem one_le_pow_finrank_mul_prod_mem {α : K} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) {H : ℝ} (hH : 1 ≤ H)
    (hw : ∀ w : InfinitePlace K, w α ≤ H) (S : Finset (FinitePlace K)) :
    1 ≤ H ^ Module.finrank ℚ K * ∏ v ∈ S, v α := by
  have hF := prod_le_prod_mem (fun v : FinitePlace K => v α)
    (FinitePlace.hasFiniteMulSupport h0) (fun v => v.val.nonneg _)
    (fun v => le_one12 v hα) S
  rw [prod_finitePlace_eq_prod h0] at hF
  have hP : ∏ w : InfinitePlace K, w α ^ w.mult ≤ H ^ Module.finrank ℚ K := by
    calc ∏ w : InfinitePlace K, w α ^ w.mult ≤ ∏ w : InfinitePlace K, H ^ w.mult :=
          prod_le_prod₀ (fun w _ => pow_nonneg (w.1.nonneg _) _)
            fun w _ => pow_le_pow_left₀ (w.1.nonneg _) (hw w) _
      _ = H ^ Module.finrank ℚ K := by rw [prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hpos : 0 < ∏ w : InfinitePlace K, w α ^ w.mult :=
    lt_of_lt_of_le one_pos (one_le_prod_infinitePlace hα h0)
  calc (1 : ℝ) = (∏ w : InfinitePlace K, w α ^ w.mult) * (∏ w : InfinitePlace K, w α ^ w.mult)⁻¹ :=
        (mul_inv_cancel₀ hpos.ne').symm
    _ ≤ H ^ Module.finrank ℚ K * ∏ v ∈ S, v α :=
        mul_le_mul hP hF (inv_nonneg.2 hpos.le) (pow_nonneg (by linarith) _)

theorem zero_le_iSup2 (A : ImpImp4 K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) :
    0 ≤ iSupInfinitePlaceISup A b z :=
  Real.iSup_nonneg fun w => Real.iSup_nonneg fun i =>
    mul_nonneg (Real.exp_pos _).le (w.1.nonneg _)

private theorem inf_mul_le_exp (A : ImpImp4 K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n
    → K)
    (w : InfinitePlace K) (i : Fin n) :
    w ((A.inf w *ᵥ z) i) ≤ Real.exp (b w i) * iSupInfinitePlaceISup A b z := by
  have h := mul_le_mul_of_nonneg_left (exp_sub_mul_inf_mul_le_iSup2 A b z w i) (Real.exp_pos (b w i)).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h

theorem prod_infinitePlace_inf_det (A : ImpImp4 K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hS : LinearIndependentAndMem A a b x lam) :
    (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * (∏ v ∈ A.T, v (A.fin v).det) *
        ∏ v ∈ A.T, ∏ i, absNormAsIdealDef v ^ a v i ≤
      (n.factorial : ℝ) ^ Module.finrank ℚ K *
        Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) *
        (∏ j, lam j) ^ Module.finrank ℚ K := by
  classical
  obtain ⟨hli, hk⟩ := hS
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with hX
  have h6 : IsUnit X := (linearIndependent_cols_iff_isUnit (A := X)).mp hli
  have hδ : X.det ≠ 0 := ((isUnit_iff_isUnit_det X).mp h6).ne_zero
  have h8 : IsIntegral ℤ X.det := isIntegral_det2 X fun i j => (hk j).1.1 i
  have h9 : ∀ j, 0 ≤ lam j := fun j => by rw [(hk j).2.1]; exact zero_le_iSup2 _ _ _
  have hmul : ∀ (M : Matrix (Fin n) (Fin n) K) i j, (M * X) i j = (M *ᵥ x j) i := by
    intro M i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hX]
  have hinf : ∀ w : InfinitePlace K, w (A.inf w).det * w X.det ≤
      n.factorial * (Real.exp (∑ i, b w i) * ∏ j, lam j) := by
    intro w
    rw [← map_mul, ← det_mul]
    have h := det_le_factorial_mul_prod_mul_prod w.1 (A.inf w * X) (fun i => Real.exp (b w i)) lam
      (fun i => (Real.exp_pos _).le) h9 fun i j => by
        rw [hmul, (hk j).2.1]
        exact inf_mul_le_exp A b (x j) w i
    rwa [← Real.exp_sum] at h
  have hfin : ∀ v ∈ A.T, v (A.fin v).det * v X.det ≤ ∏ i, (absNormAsIdealDef v ^ a v i)⁻¹ := by
    intro v fn94
    rw [← map_mul, ← det_mul]
    refine det_le_prod v _ _ (fun i => inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg _) _))
      fun i j => ?_
    rw [hmul]
    have h := (hk j).1.2 v fn94 i
    rwa [_root_.zpow_neg, zpow_natCast] at h
  set x2 := ∏ w : InfinitePlace K, w X.det ^ w.mult with h10
  set x3 := ∏ v ∈ A.T, v X.det with h11
  set PT := ∏ v ∈ A.T, v (A.fin v).det with h14
  set NT := ∏ v ∈ A.T, ∏ i, absNormAsIdealDef v ^ a v i with x4
  have h15 : 0 < x2 := lt_of_lt_of_le one_pos (one_le_prod_infinitePlace h8 hδ)
  have hF : x2⁻¹ ≤ x3 := by
    have h := prod_le_prod_mem (fun v : FinitePlace K => v X.det)
      (FinitePlace.hasFiniteMulSupport hδ) (fun v => v.val.nonneg _)
      (fun v => le_one12 v h8) A.T
    rwa [prod_finitePlace_eq_prod hδ] at h
  have h16 : 0 < NT := prod_pos fun v _ => prod_pos fun i _ =>
    pow_pos (lt_trans one_pos (one_lt_absNorm2 v)) _
  have h17 : 0 ≤ PT := prod_nonneg fun v _ => v.val.nonneg _
  have h18 : PT * x3 ≤ NT⁻¹ := by
    rw [h14, h11, ← prod_mul_distrib, x4, ← prod_inv_distrib]
    refine prod_le_prod₀ (fun v _ => mul_nonneg (v.val.nonneg _) (v.val.nonneg _)) fun v fn94 => ?_
    rw [← prod_inv_distrib]
    exact hfin v fn94
  have h19 : PT * NT ≤ x2 := by
    have h1 : PT * NT * x2⁻¹ ≤ 1 := by
      calc PT * NT * x2⁻¹ ≤ PT * NT * x3 :=
            mul_le_mul_of_nonneg_left hF (mul_nonneg h17 h16.le)
        _ = (PT * x3) * NT := by ring
        _ ≤ NT⁻¹ * NT := mul_le_mul_of_nonneg_right h18 h16.le
        _ = 1 := inv_mul_cancel₀ h16.ne'
    have h2 := mul_le_mul_of_nonneg_right h1 h15.le
    rwa [mul_assoc, inv_mul_cancel₀ h15.ne', mul_one, one_mul] at h2
  have frobLimit : (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * x2 ≤
      ∏ w : InfinitePlace K,
        ((n.factorial : ℝ) * (Real.exp (∑ i, b w i) * ∏ j, lam j)) ^ w.mult := by
    rw [h10, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun w _ => mul_nonneg (pow_nonneg (w.1.nonneg _) _)
      (pow_nonneg (w.1.nonneg _) _)) fun w _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (w.1.nonneg _) (w.1.nonneg _)) (hinf w) _
  have x5 : ∏ w : InfinitePlace K,
        ((n.factorial : ℝ) * (Real.exp (∑ i, b w i) * ∏ j, lam j)) ^ w.mult =
      (n.factorial : ℝ) ^ Module.finrank ℚ K *
        Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) *
        (∏ j, lam j) ^ Module.finrank ℚ K := by
    simp_rw [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      ← Real.exp_nat_mul, ← Real.exp_sum]
    ring
  calc (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * PT * NT
      = (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * (PT * NT) := by ring
    _ ≤ (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * x2 :=
        mul_le_mul_of_nonneg_left h19 (prod_nonneg fun w _ => pow_nonneg (w.1.nonneg _) _)
    _ ≤ _ := frobLimit
    _ = _ := x5

private theorem eq_gt_det_le {R : ℕ} {L : Fin R → Fin n → K} {h₁ : ℝ} (hL : IsIntegralAndLe L h₁)
    (J : Fin n → Fin R) (w : InfinitePlace K) :
    w (Matrix.of fun i j => L (J i) j).det ≤ n.factorial * Real.exp (n * h₁) := by
  have h := det_le (A := Matrix.of fun i j => L (J i) j) (abv := w.1) (x := Real.exp h₁)
    fun i j => by
      calc w.1 (L (J i) j) = ‖w.embedding (L (J i) j)‖ :=
            (InfinitePlace.norm_embedding_eq w _).symm
        _ ≤ house (L (J i) j) := norm_embedding_le_house _ _
        _ ≤ Real.exp h₁ := (hL (J i) j).2
  rw [Fintype.card_fin, nsmul_eq_mul, ← Real.exp_nat_mul] at h
  exact h

theorem one_le_factorial_mul {R : ℕ} (L : Fin R → Fin n → K) (h₁ : ℝ) (hL : IsIntegralAndLe L h₁)
    (hh : 0 ≤ h₁) (T : Finset (FinitePlace K)) (f3 : InfinitePlace K → Fin n → Fin R)
    (f4 : FinitePlace K → Fin n → Fin R) (hF : Frames2 L T f3 f4) :
    1 ≤ ((n.factorial : ℝ) * Real.exp (n * h₁)) ^
        (Module.finrank ℚ K * Module.finrank ℚ K + Module.finrank ℚ K * R ^ n) *
      ((∏ w : InfinitePlace K, w ((ImpImp4.eqInfEq L T f3 f4).inf w).det ^ w.mult) *
        ∏ v ∈ T, v ((ImpImp4.eqInfEq L T f3 f4).fin v).det) := by
  classical
  set d := Module.finrank ℚ K with hd
  set H : ℝ := n.factorial * Real.exp (n * h₁) with hH
  have h6 : 1 ≤ H := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n))
    (Real.one_le_exp (by positivity))
  have h8 : ∀ J : Fin n → Fin R, ((∃ w : InfinitePlace K, f3 w = J) ∨ ∃ v ∈ T, f4 v = J) →
      (Matrix.of fun i j => L (J i) j).det ≠ 0 := by
    rintro J (⟨w, rfl⟩ | ⟨v, fn94, rfl⟩)
    · exact ((isUnit_iff_isUnit_det _).mp ((linearIndependent_rows_iff_isUnit
        (A := Matrix.of fun i j => L (f3 w i) j)).mp (hF.1 w))).ne_zero
    · exact ((isUnit_iff_isUnit_det _).mp ((linearIndependent_rows_iff_isUnit
        (A := Matrix.of fun i j => L (f4 v i) j)).mp (hF.2 v fn94))).ne_zero
  have hint : ∀ J : Fin n → Fin R, IsIntegral ℤ (Matrix.of fun i j => L (J i) j).det :=
    fun J => isIntegral_det2 _ fun i j => (hL (J i) j).1
  have hcard : Fintype.card (InfinitePlace K) ≤ d := by
    rw [hd, ← InfinitePlace.sum_mult_eq, Fintype.card_eq_sum_ones]
    exact sum_le_sum fun w _ => Nat.succ_le_of_lt InfinitePlace.mult_pos
  have hI : 1 ≤ H ^ (d * d) *
      ∏ w : InfinitePlace K, w ((ImpImp4.eqInfEq L T f3 f4).inf w).det ^ w.mult := by
    have h1 : ∀ w : InfinitePlace K,
        1 ≤ H ^ d * w ((ImpImp4.eqInfEq L T f3 f4).inf w).det ^ w.mult :=
      fun w => one_le_pow_finrank (hint (f3 w)) (h8 _ (Or.inl ⟨w, rfl⟩)) h6
        (fun w' => eq_gt_det_le hL (f3 w) w') w
    have h2 : (1 : ℝ) ≤ ∏ w : InfinitePlace K,
        H ^ d * w ((ImpImp4.eqInfEq L T f3 f4).inf w).det ^ w.mult := by
      exact one_le_prod₀ fun w _ => h1 w
    calc (1 : ℝ) ≤ ∏ w : InfinitePlace K,
          H ^ d * w ((ImpImp4.eqInfEq L T f3 f4).inf w).det ^ w.mult := h2
      _ = (H ^ d) ^ Fintype.card (InfinitePlace K) *
          ∏ w : InfinitePlace K, w ((ImpImp4.eqInfEq L T f3 f4).inf w).det ^ w.mult := by
          rw [prod_mul_distrib, prod_const, card_univ]
      _ ≤ H ^ (d * d) *
          ∏ w : InfinitePlace K, w ((ImpImp4.eqInfEq L T f3 f4).inf w).det ^ w.mult := by
          refine mul_le_mul_of_nonneg_right ?_
            (prod_nonneg fun w _ => pow_nonneg (w.1.nonneg _) _)
          rw [← pow_mul]
          exact pow_le_pow_right₀ h6 (Nat.mul_le_mul_left _ hcard)
  have hT : 1 ≤ H ^ (d * R ^ n) * ∏ v ∈ T, v ((ImpImp4.eqInfEq L T f3 f4).fin v).det := by
    set α : (Fin n → Fin R) → K := fun J => (Matrix.of fun i j => L (J i) j).det with hα
    have h9 : ∏ v ∈ T, v ((ImpImp4.eqInfEq L T f3 f4).fin v).det =
        ∏ J ∈ T.image f4, ∏ v ∈ T with f4 v = J, v (α J) := by
      rw [← prod_fiberwise_of_maps_to (g := f4) (t := T.image f4)
        (fun v fn94 => mem_image_of_mem f4 fn94)]
      refine prod_congr rfl fun J _ => prod_congr rfl fun v fn94 => ?_
      show v (Matrix.of fun i j => L (f4 v i) j).det = v (α J)
      rw [(mem_filter.1 fn94).2]
    have tendstoAtTop : ∀ J ∈ T.image f4, 1 ≤ H ^ d * ∏ v ∈ T with f4 v = J, v (α J) := by
      intro J tendstoAtTop
      obtain ⟨v, fn94, rfl⟩ := mem_image.1 tendstoAtTop
      exact one_le_pow_finrank_mul_prod_mem (hint (f4 v)) (h8 _ (Or.inr ⟨v, fn94, rfl⟩)) h6
        (fun w => eq_gt_det_le hL (f4 v) w) _
    have h2 : (1 : ℝ) ≤ ∏ J ∈ T.image f4, H ^ d * ∏ v ∈ T with f4 v = J, v (α J) := by
      exact one_le_prod₀ tendstoAtTop
    have h10 : (T.image f4).card ≤ R ^ n := by
      calc (T.image f4).card ≤ Fintype.card (Fin n → Fin R) := card_le_univ _
        _ = R ^ n := by simp [Fintype.card_fun, Fintype.card_fin]
    rw [h9]
    calc (1 : ℝ) ≤ ∏ J ∈ T.image f4, H ^ d * ∏ v ∈ T with f4 v = J, v (α J) := h2
      _ = (H ^ d) ^ (T.image f4).card *
          ∏ J ∈ T.image f4, ∏ v ∈ T with f4 v = J, v (α J) := by
          rw [prod_mul_distrib, prod_const]
      _ ≤ H ^ (d * R ^ n) * ∏ J ∈ T.image f4, ∏ v ∈ T with f4 v = J, v (α J) := by
          refine mul_le_mul_of_nonneg_right ?_
            (prod_nonneg fun J _ => prod_nonneg fun v _ => v.val.nonneg _)
          rw [← pow_mul]
          exact pow_le_pow_right₀ h6 (Nat.mul_le_mul_left _ h10)
  calc (1 : ℝ) ≤ (H ^ (d * d) *
        ∏ w : InfinitePlace K, w ((ImpImp4.eqInfEq L T f3 f4).inf w).det ^ w.mult) *
        (H ^ (d * R ^ n) * ∏ v ∈ T, v ((ImpImp4.eqInfEq L T f3 f4).fin v).det) :=
        one_le_mul_of_one_le_of_one_le hI hT
    _ = _ := by rw [pow_add]; ring

end ExplicitBounds2.SubspaceTheorem2
