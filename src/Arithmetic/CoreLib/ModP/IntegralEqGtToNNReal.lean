module

public import Arithmetic.CoreLib.ModP.NrmBasisVecPowEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSFintypeDecidableEq
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ} {η l : ℝ}

theorem ltSmul_eq_lt_mul {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ window η l, γ μ = 0) (ϱ : ℝ≥0) (i : ℕ) (μ : ℝ) :
    ltSmulWindowInd η l j ϱ γ i μ = if i < j then ϱ * windowInd η l μ else if i = j then γ μ else 0 := by
  have off : γ * (1 - windowInd η l) = 0 := funext fun μ => by
    by_cases h : μ ∈ window η l <;> simp [windowInd, h, hγ]
  have on : γ * windowInd η l = γ := funext fun μ => by
    by_cases h : μ ∈ window η l <;> simp [windowInd, h, hγ]
  rw [ltSmulWindowInd, off, on, ite_self, add_zero]
  rcases lt_trichotomy i j with h | h | h <;> simp [h, ne_of_lt, ne_of_gt, not_lt_of_gt]
theorem eq_gt_ltSmul_eq {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ window η l, γ μ = 0) {c ϱ : ℝ≥0} (le : c ≤ ϱ) :
    (fun _ _ => c) ⊓ ltSmulWindowInd η l j ϱ γ = ltSmulWindowInd η l j c ((fun _ => c) ⊓ γ) := by
  funext i μ
  rw [Pi.inf_apply, Pi.inf_apply, ltSmul_eq_lt_mul hγ, ltSmul_eq_lt_mul fun μ hμ => by simp [hγ μ hμ]]
  by_cases h : μ ∈ window η l <;> split_ifs <;> simp [windowInd, h, le]
omit [Fact p.Prime] in
theorem integrable_eq_gt {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ : ℝ → ℝ≥0}
    (hγ : AdmissibleWt p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) from hm] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
theorem integral_eq_gt_toNNReal (h : Struct39 p η l) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    ∫ μ, ((((fun _ => l.toNNReal) ⊓ ρ • fn235 η l) μ : ℝ) - (l.toNNReal • windowInd η l) μ) ^ 2 ∂restrictIcoOne p ≤ l ^ 2 / ρ := by
  refine le_trans (le_of_eq ?_) (h.integral_window_max_sub (ρ := ρ) hρ)
  rw [← integral_indicator (s := window η l) measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  have hl : (l.toNNReal : ℝ) = l := Real.coe_toNNReal l (by linarith [h.field51])
  by_cases hμ : μ ∈ window η l
  · simp only [windowInd, Set.indicator_of_mem hμ, Pi.inf_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_min,
      NNReal.coe_mul, hl, Pi.one_apply, mul_one]
    rcases le_total l (ρ * fn235 η l μ) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), sub_self]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.2 h)]
      ring
  · have : fn235 η l μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.le201 μ).2.1 e))
    simp [windowInd, hμ, this]

variable [W.IsDense] {D : ImpGeZeroImpOmega W} {G : OmegaImpZMod W j} {O : FinSystemVecNe D η l G} (h : Struct39 p η l)
  (hG : And3 D η l j G) {c ϱ : ℝ≥0} {β β' : ℝ → ℝ≥0} {x x' : OmegaImpZMod W (j + 1)} (hx : O.Lift ϱ β x)
include h hG hx
theorem dist_pow_eq_integral (hx' : O.Lift ϱ β' x') {L} (hL : IsUniform L) :
    dist (x L) (x' L) ^ 2 = ∫ μ, ((β μ : ℝ) - β' μ) ^ 2 ∂restrictIcoOne p := by
  have int : ∀ {γ γ' : ℝ → ℝ≥0}, AdmissibleWt p γ → AdmissibleWt p γ' → Integrable (fun μ => (γ μ * γ' μ : ℝ)) (restrictIcoOne p) :=
    fun hγ hγ' => O.lawOn h hG ▸ integrable_eq_gt O.Z.ico_one_eq_zero2 (hγ.mul hγ')
  have sq : ∀ μ, ((β μ : ℝ) - β' μ) ^ 2 = (β μ * β μ + β' μ * β' μ) - 2 * (β μ * β' μ) := fun μ => by ring
  simp only [sq]
  rw [dist_pow_eq_pow_add, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, hx.inner__eq h hG hx hL, hx'.inner__eq h hG hx' hL, hx.inner__eq h hG hx' hL,
    integral_sub ((int hx.field44 hx.field44).fun_add (int hx'.field44 hx'.field44)) ((int hx.field44 hx'.field44).const_mul 2),
    integral_add (int hx.field44 hx.field44) (int hx'.field44 hx'.field44), integral_const_mul]
  ring

theorem lift_eq_gt_aux (hc : c ≠ 0) (le : c ≤ ϱ) (hβ : ∀ μ, β μ ≤ ϱ) (supp : ∀ μ ∉ window η l, β μ = 0) :
    O.Lift c ((fun _ => c) ⊓ β) (aux28 W c x) := by
  have hp : 3 ≤ p := le_trans (by norm_num) h.le20
  have hδ : AdmissibleWt p ((fun _ => c) ⊓ β) := (AdmissibleWt.const c).min hx.field44.1
  have hL : IsUniform (linFormEvensAbbrev (basisVec 0 : VecPow p j)) := isUniform_linForm2 (mapRange_basisVec_vecPow_ne_zero 0)
  have eqv := eqv_aux3 hx.eqvIsEqvIsEqvIs.eqv c
  set Q := aux28 W c x (linFormEvensAbbrev (basisVec 0)) with hQ
  set field47 := c • O.G' (basisVec 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1) with x2
  have neImpImp : inner_ (O.G' (basisVec 0)) (O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) = 0 :=
    ((O.isFin3 h hG (mapRange_basisVec_vecPow_ne_zero 0)).field44 hδ).1 _ (by simp)
  have h6 : nrm field47 ^ 2 =
      c * c * (j * logRatio η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m := by
    rw [nrm_pow_eq_nrm_pow_add_nrm, inner__smul_eq_mul_inner_, neImpImp, nrm_smul_eq_mul_nrm, mul_pow, nrm_basisVec_pow_eq h hG, ← inner__eq_nrm_pow2, O.Z.inner__eq3 hδ hδ (by simp)]
    ring
  have up := aux33 D c (admissibleWt_ltSmul hx.field44) hp (ϱ := ϱ) (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
    (fun i μ => by
      rw [ltSmul_eq_lt_mul supp]
      by_cases hμ : μ ∈ window η l <;> split_ifs <;> simp [windowInd, hμ, hβ]) hx.eqvIsEqvIsEqvIs.eqv hx.imp2 fintypeDecidable_eq_gt_linForm
  rw [eq_gt_ltSmul_eq supp le, ← hQ, ← fn179, ← inner__eq_nrm_pow2 (fn179 ..), inner__eq_mul_logRatio h hδ hδ hL, ← O.lawOn h hG, ← h6] at up
  have lim := (fintypeDecidable_eq_gt_linForm (p := p) (j := j)).tendsto_inclOf_eq_gt_smulOf_zero_add hx.eqvIsEqvIsEqvIs.eqv c
  have mem : ∀ i, smulOfRVEq c x (linFormEvensAbbrev (basisVec 0)) (linFormEvensAbbrev (basisVec (i + 1))) ∈ closureAbsExistsTheoremModPSystem G 1 := fun i =>
    subset_closure ⟨_, atTop_one_single_add h hG hx i.succ_ne_zero hc le⟩
  have cone := zeroZero_closureAbs_and_isClosed h hG (1 : fn85 p j)
  have x3 := fun N => (inclOf_mem _ N).2.2.2 _ (cone.1.isClosedConvex cone.2) fun i _ => mem i
  have h8 : Q ∈ closureAbsExistsTheoremModPSystem G 1 := cone.2.mem_of_tendsto lim (.of_forall x3)
  have low : nrm field47 ^ 2 ≤ inner_ (O.eq53 Q) field47 := by
    have lim' : Tendsto (fun N => O.eq53 (inclOf (fun i => smulOfRVEq c x (linFormEvensAbbrev (basisVec 0)) (linFormEvensAbbrev (basisVec (i + 1)))) N)) atTop
        (𝓝 (O.eq53 Q)) := tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 lim).congr fun N =>
          (dist_unit_eq_dist3 h hG O.T (x3 N) h8).1.symm)
    refine ge_of_tendsto' ((continuous_eq_gt_inner__one.tendsto (O.eq53 Q, field47)).comp (lim'.prodMk_nhds tendsto_const_nhds))
      fun N => ?_
    rw [Function.comp_apply, FinSystemVecNe.eq53, unit_inclOf_eq_inclOf h hG O.T mem]
    refine le_trans ?_ ((inclOf_mem _ N).1 field47)
    rw [le_div_iff₀' (by positivity)]
    simpa using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ =>
      h6.trans_le (one19 h hG hx i.succ_ne_zero le)
  have h9 : nrm (O.eq53 Q) = nrm Q := (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ Q 0).2
  have eq53 : O.eq53 Q = field47 := eq201
    ((sq_le_sq₀ (zero_le_nrm _) (zero_le_nrm _)).1 (by rw [h9]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans up))
    low
  have dist_le_mul5 : Eq7 (bigSumRangeEq2 W (j + 1) (linFormEvensAbbrev (basisVec 0))) Q (fn179 D η l j c ((fun _ => c) ⊓ β) (linFormEvensAbbrev (basisVec 0))) := by
    rw [← h9, eq53, add_le_iff_nonpos_right] at up
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm up (sq_nonneg _))
  have imp2 : ∀ L, IsUniform L → Eq7 (bigSumRangeEq2 W (j + 1) L) (aux28 W c x L) (fn179 D η l j c ((fun _ => c) ⊓ β) L) := by
    intro L hL'
    obtain ⟨g, rfl⟩ := permute_eq5 hL hL'
    rw [← eqv_bigSum _ g _ hL, ← eqv g _ hL, fn179, ← (eqvIs4 (admissibleWt_ltSmul hδ)).eqv g _ hL, Eq7, iInf_smul_eq_iInf]
    exact dist_le_mul5
  have h10 := O.lift_one_zero_add h hG
  refine ⟨hδ, ⟨eqv, fun L hL' => ?_⟩, aux298 hx.eqvIsEqvIsEqvIs.eqv c, fun L hL' => ?_, eq53, imp2⟩
  · simpa using ((imp2 L hL').pDigit hL' hp (admissibleWt_ltSmul hδ)).1 0
  · obtain ⟨g, rfl⟩ := permute_eq5 hL hL'
    rw [← eqv g _ hL, ← h10.eqvIsEqvIsEqvIs.eqv g _ hL, inner_SmulEqInner_]
    refine (dist_unit_eq_dist3 h hG O.T h8 (subset_closure ⟨_, h10.atTop2 h hG 1 0⟩)).2.2.symm.trans ?_
    rw [← FinSystemVecNe.eq53, eq53, inner__eq_inner_]
    exact (inner__smul_eq_mul_nrm_pow_add (O.G' (basisVec 0)) _ c).trans (by rw [neImpImp, nrm_basisVec_pow_eq h hG, add_zero])

end CoreLib.ModP.NSFintypeDecidableEq
