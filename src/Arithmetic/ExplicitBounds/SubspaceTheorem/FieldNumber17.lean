import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumberFieldFinImpNe
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
private theorem zero_le_infiniteNorm2 (w : InfinitePlace K) (x : Fin n → K) : 0 ≤ infiniteNorm2 w x :=
  Real.iSup_nonneg fun i => apply_nonneg w (x i)

private theorem zero_le_finiteNorm2 (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finiteNorm2 v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

omit [NumberField K] in
private theorem le_infiniteNorm2_2 (w : InfinitePlace K) (x : Fin n → K) (i : Fin n) :
    w (x i) ≤ infiniteNorm2 w x :=
  le_ciSup (Finite.bddAbove_range fun i => w (x i)) i

private theorem le_finiteNorm2_3 (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ finiteNorm2 v x :=
  le_ciSup (Finite.bddAbove_range fun i => v (x i)) i

omit [NumberField K] in
private theorem infiniteNorm2_smul_eq_mul (w : InfinitePlace K) (x : Fin n → K) (μ : K) :
    infiniteNorm2 w (μ • x) = w μ * infiniteNorm2 w x := by
  unfold infiniteNorm2
  rw [Real.mul_iSup_of_nonneg (apply_nonneg w μ)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

private theorem finiteNorm2_smul_eq_mul (v : FinitePlace K) (x : Fin n → K) (μ : K) :
    finiteNorm2 v (μ • x) = v μ * finiteNorm2 v x := by
  unfold finiteNorm2
  rw [Real.mul_iSup_of_nonneg (apply_nonneg v μ)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

omit [NumberField K] in
private theorem zero_lt_infiniteNorm2_4 (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < infiniteNorm2 w x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hi) (le_infiniteNorm2_2 w x i)

private theorem zero_lt_finiteNorm2_3 (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) : 0 < finiteNorm2 v x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hi) (le_finiteNorm2_3 v x i)

private theorem finitePlace_eq_gt_finiteNorm2_2 {x : Fin n → K} (hx : x ≠ 0) :
    (fun v : FinitePlace K => finiteNorm2 v x).HasFiniteMulSupport := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hS : (⋃ i ∈ {i : Fin n | x i ≠ 0},
      Function.mulSupport fun v : FinitePlace K => v (x i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine hS.subset ?_
  intro v fn94
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Function.mem_mulSupport, not_exists,
    not_not] at h
  apply fn94
  refine le_antisymm (Real.iSup_le (fun i => ?_) zero_le_one) ((h i₀ hi₀).symm.le.trans
    (le_finiteNorm2_3 v x i₀))
  by_cases hi : x i = 0
  · simp [hi]
  · exact (h i hi).le

private theorem zero_lt_relativeLogHeight2 {x : Fin n → K} (hx : x ≠ 0) : 0 < relativeLogHeight2 x := by
  unfold relativeLogHeight2
  refine mul_pos (Finset.prod_pos fun w _ => pow_pos (zero_lt_infiniteNorm2_4 w hx) _) ?_
  exact finprod_induction (fun t : ℝ => 0 < t) zero_lt_one (fun _ _ => mul_pos)
    fun v => zero_lt_finiteNorm2_3 v hx

private theorem relativeLogHeight2_smul_eq_relativeLogHeight2 {x : Fin n → K} {μ : K} (hμ : μ ≠ 0) (hx : x ≠ 0) :
    relativeLogHeight2 (μ • x) = relativeLogHeight2 x := by
  have hI : ∀ w : InfinitePlace K, infiniteNorm2 w (μ • x) = w μ * infiniteNorm2 w x :=
    fun w => infiniteNorm2_smul_eq_mul w x μ
  have hF : ∀ v : FinitePlace K, finiteNorm2 v (μ • x) = v μ * finiteNorm2 v x := fun v => finiteNorm2_smul_eq_mul v x μ
  unfold relativeLogHeight2
  simp_rw [hI, hF, mul_pow, Finset.prod_mul_distrib]
  rw [finprod_mul_distrib (FinitePlace.hasFiniteMulSupport hμ) (finitePlace_eq_gt_finiteNorm2_2 hx)]
  have hP := prod_abs_eq_one hμ
  calc _ = ((∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ᶠ v : FinitePlace K, v μ) *
        ((∏ w : InfinitePlace K, infiniteNorm2 w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm2 v x) := by
          ring
    _ = _ := by rw [hP, one_mul]

private theorem affineHeight2_smul_eq_affineHeight2_2 (x : Fin n → K) {μ : K} (hμ : μ ≠ 0) : affineHeight2 (μ • x) = affineHeight2 x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  · unfold affineHeight2
    rw [relativeLogHeight2_smul_eq_relativeLogHeight2 hμ hx]

private theorem one_le_relativeLogHeight2 (x : Fin n → K) (i₀ : Fin n) (h1 : x i₀ = 1) : 1 ≤ relativeLogHeight2 x := by
  unfold relativeLogHeight2
  have hI : ∀ w : InfinitePlace K, 1 ≤ infiniteNorm2 w x := fun w => by
    simpa [h1] using le_infiniteNorm2_2 w x i₀
  have hF : ∀ v : FinitePlace K, 1 ≤ finiteNorm2 v x := fun v => by
    simpa [h1] using le_finiteNorm2_3 v x i₀
  exact one_le_mul_of_one_le_of_one_le
    (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (hI w)) (one_le_finprod hF)

private theorem zero_le_affineHeight2 {x : Fin n → K} (hx : x ≠ 0) : 0 ≤ affineHeight2 x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  rw [← affineHeight2_smul_eq_affineHeight2_2 x (inv_ne_zero hi₀)]
  unfold affineHeight2
  refine div_nonneg (Real.log_nonneg (one_le_relativeLogHeight2 _ i₀ ?_)) (Nat.cast_nonneg _)
  exact inv_mul_cancel₀ hi₀

private theorem affineHeight2_eq_gt_le {m : ℕ} (x : Fin n → K) (e : Fin m ↪ Fin n)
    (hy : (fun i => x (e i)) ≠ 0) : affineHeight2 (fun i => x (e i)) ≤ affineHeight2 x := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hy rfl
  have hI : ∀ w : InfinitePlace K, infiniteNorm2 w (fun i => x (e i)) ≤ infiniteNorm2 w x := fun w =>
    Real.iSup_le (fun i => le_infiniteNorm2_2 w x (e i)) (zero_le_infiniteNorm2 w x)
  have hF : ∀ v : FinitePlace K, finiteNorm2 v (fun i => x (e i)) ≤ finiteNorm2 v x := fun v =>
    Real.iSup_le (fun i => le_finiteNorm2_3 v x (e i)) (zero_le_finiteNorm2 v x)
  have hR : relativeLogHeight2 (fun i => x (e i)) ≤ relativeLogHeight2 x := by
    unfold relativeLogHeight2
    refine mul_le_mul (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (zero_le_infiniteNorm2 w _) _)
      fun w _ => pow_le_pow_left₀ (zero_le_infiniteNorm2 w _) (hI w) _) ?_
      (finprod_nonneg fun v => zero_le_finiteNorm2 v _)
      (Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_infiniteNorm2 w x) _)
    exact finprod_le_finprod₀ (finitePlace_eq_gt_finiteNorm2_2 hy) (fun v => zero_le_finiteNorm2 v _)
      (finitePlace_eq_gt_finiteNorm2_2 hx) hF
  unfold affineHeight2
  exact div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_relativeLogHeight2 hy) hR) (Nat.cast_nonneg _)

private theorem affineHeight2_le {x : Fin n → K} {h : ℝ} (hx : x ≠ 0)
    (hint : ∀ j, IsIntegral ℤ (x j)) (hh : ∀ j, house (x j) ≤ Real.exp h) :
    affineHeight2 x ≤ h := by
  have hI : ∀ w : InfinitePlace K, infiniteNorm2 w x ≤ Real.exp h := fun w =>
    Real.iSup_le (fun i => ((InfinitePlace.norm_embedding_eq w (x i)).symm.le.trans
      (norm_embedding_le_house (x i) w.embedding)).trans (hh i)) (Real.exp_pos h).le
  have hF : ∀ v : FinitePlace K, finiteNorm2 v x ≤ 1 := fun v => by
    refine Real.iSup_le (fun i => ?_) zero_le_one
    let a : 𝓞 K := ⟨x i, hint i⟩
    have ha : v (a : K) ≤ 1 := by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one K v.maximalIdeal a
    exact ha
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hR : relativeLogHeight2 x ≤ Real.exp ((Module.finrank ℚ K : ℝ) * h) := by
    unfold relativeLogHeight2
    have h1 : ∏ᶠ v : FinitePlace K, finiteNorm2 v x ≤ 1 :=
      (finprod_induction (fun t : ℝ => 0 ≤ t ∧ t ≤ 1) ⟨zero_le_one, le_rfl⟩
        (fun _ _ ha hb => ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩)
        fun v => ⟨zero_le_finiteNorm2 v x, hF v⟩).2
    have h2 : ∏ w : InfinitePlace K, infiniteNorm2 w x ^ w.mult ≤
        ∏ w : InfinitePlace K, Real.exp h ^ w.mult :=
      Finset.prod_le_prod₀ (fun w _ => pow_nonneg (zero_le_infiniteNorm2 w x) _)
        fun w _ => pow_le_pow_left₀ (zero_le_infiniteNorm2 w x) (hI w) _
    have h3 : ∏ w : InfinitePlace K, Real.exp h ^ w.mult =
        Real.exp ((Module.finrank ℚ K : ℝ) * h) := by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, Real.exp_nat_mul]
    calc _ ≤ (∏ w : InfinitePlace K, Real.exp h ^ w.mult) * 1 :=
          mul_le_mul h2 h1 (finprod_nonneg fun v => zero_le_finiteNorm2 v x)
            (Finset.prod_nonneg fun w _ => pow_nonneg (Real.exp_pos h).le _)
      _ = _ := by rw [mul_one, h3]
  unfold affineHeight2
  rw [div_le_iff₀ hd]
  have := (Real.log_le_iff_le_exp (zero_lt_relativeLogHeight2 hx)).mpr hR
  linarith

private theorem zero_le_log_abs : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero (K := K))
  rw [← Int.cast_abs]
  exact_mod_cast h

private theorem one_le_prodMem (T : Finset (FinitePlace K)) : 1 ≤ prodMemAbsNorm T := by
  unfold prodMemAbsNorm
  refine Finset.prod_induction _ (fun t : ℝ => 1 ≤ t)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl ?_
  intro v _
  have h : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

private theorem zero_le_formHeight2 (l : Fin n → K) : 0 ≤ formHeight2 l := by
  unfold formHeight2
  refine zero_le_affineHeight2 fun h => ?_
  have h0 := congr_fun h 0
  simp at h0

private theorem zero_lt_iSup_eqInf {R : ℕ} {L : Fin R → Fin n → K} {T : Finset (FinitePlace K)}
    {f3 : InfinitePlace K → Fin n → Fin R} {f4 : FinitePlace K → Fin n → Fin R}
    (hF : Frames2 L T f3 f4) (b : InfinitePlace K → Fin n → ℝ) {z : Fin n → K} (hz : z ≠ 0) :
    0 < iSupInfinitePlaceISup (ImpImp4.eqInfEq L T f3 f4) b z := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hu : IsUnit (Matrix.of fun i j => L (f3 w i) j) :=
    Matrix.linearIndependent_rows_iff_isUnit.mp (hF.1 w)
  have hM : (Matrix.of fun i j => L (f3 w i) j) *ᵥ z ≠ 0 := fun h =>
    hz (Matrix.mulVec_injective_iff_isUnit.mpr hu (h.trans (Matrix.mulVec_zero _).symm))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hM
  have hpos : 0 < Real.exp (-b w i) * w (((Matrix.of fun i j => L (f3 w i) j) *ᵥ z) i) :=
    mul_pos (Real.exp_pos _) (InfinitePlace.pos_iff.mpr hi)
  unfold iSupInfinitePlaceISup
  refine lt_of_lt_of_le hpos ?_
  refine le_ciSup_of_le (Finite.bddAbove_range _) w ?_
  exact le_ciSup (Finite.bddAbove_range fun i =>
    Real.exp (-b w i) * w (((ImpImp4.eqInfEq L T f3 f4).inf w *ᵥ z) i)) i

theorem fieldNumber30 : FieldNumberFieldFinImpNe := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ n x μ hμ
    exact affineHeight2_smul_eq_affineHeight2_2 x hμ
  · intro K _ _ n R L T f3 f4 x μ hμ
    have hI : ∀ (w : InfinitePlace K) (i : Fin n),
        w (L (f3 w i) ⬝ᵥ (μ • x)) / infiniteNorm2 w (μ • x) = w (L (f3 w i) ⬝ᵥ x) / infiniteNorm2 w x := by
      intro w i
      rw [infiniteNorm2_smul_eq_mul, dotProduct_smul, smul_eq_mul, map_mul]
      exact mul_div_mul_left _ _ (InfinitePlace.pos_iff.mpr hμ).ne'
    have hF : ∀ (v : FinitePlace K) (i : Fin n),
        v (L (f4 v i) ⬝ᵥ (μ • x)) / finiteNorm2 v (μ • x) = v (L (f4 v i) ⬝ᵥ x) / finiteNorm2 v x := by
      intro v i
      rw [finiteNorm2_smul_eq_mul, dotProduct_smul, smul_eq_mul, map_mul]
      exact mul_div_mul_left _ _ (FinitePlace.pos_iff.mpr hμ).ne'
    unfold lhs
    simp_rw [hI, hF]
  · intro K _ _ n x hx
    exact ⟨zero_lt_relativeLogHeight2 hx, zero_le_affineHeight2 hx⟩
  · intro K _ _ m n x e hy
    exact affineHeight2_eq_gt_le x e hy
  · intro K _ _ n x h hx hint hh
    exact affineHeight2_le hx hint hh
  · intro K _ _ n R L r hr
    refine ⟨?_, le_ciSup (Finite.bddAbove_range fun r => formHeight2 (L r)) r⟩
    have hc : (fun i => (Fin.cons 1 (L r) : Fin (n + 1) → K) (Fin.succEmb n i)) = L r := by
      funext i
      simp
    have := affineHeight2_eq_gt_le (Fin.cons 1 (L r) : Fin (n + 1) → K) (Fin.succEmb n)
      (by rw [hc]; exact hr)
    rw [hc] at this
    exact this
  · intro K _ _ n R L T
    have h1 : 0 ≤ Real.log |(discr K : ℝ)| := zero_le_log_abs
    have h2 : 0 ≤ Real.log (prodMemAbsNorm T) := Real.log_nonneg (one_le_prodMem T)
    have h3 : 0 ≤ listHeight2 L := Real.iSup_nonneg fun r => zero_le_formHeight2 (L r)
    refine ⟨h1, h2, h3, ?_⟩
    unfold oneAddListHeight2AddLog
    linarith
  · intro K _ _ n R L T f3 f4 hF a b x lam hS
    obtain ⟨hli, h6⟩ := hS
    refine ⟨fun k => ?_, fun k k' hk => ?_⟩
    · rw [(h6 k).2.1]
      exact zero_lt_iSup_eqInf hF b (hli.ne_zero k)
    · rw [(h6 k').2.1]
      refine (h6 k).2.2 (x k') (h6 k').1 ?_
      exact hli.notMem_span_image (s := {j : Fin n | j.val < k.val}) (Nat.not_lt.mpr hk)

end ExplicitBounds2.SubspaceTheorem2
