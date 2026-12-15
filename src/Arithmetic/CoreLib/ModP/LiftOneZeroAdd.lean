module

public import Arithmetic.CoreLib.ModP.Basic
public import Arithmetic.CoreLib.ModP.AndInner

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ} {D : ImpGeZeroImpOmega W} {η l : ℝ} {G : OmegaImpZMod W j}

namespace NSAbsEqZero
variable [W.IsDense] {ϱ arg38 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} (hγ : AdmissibleWt p γ) (hγ' : AdmissibleWt p γ')
  {L : Omega → ZMod (p ^ (j + 1))} (hL : IsUniform L)
include hγ hL
theorem smul_eq_smul26 (c : ℝ≥0) : fn179 D η l j (c * ϱ) (c • γ) L = c • fn179 D η l j ϱ γ L := by
  have field44 := admissibleWt_ltSmul (η := η) (l := l) (j := j) (ϱ := ϱ) hγ
  rw [fn179, fn179, ← (add_eq_and_smul field44 field44 c hL).2.1]
  congr 1
  funext i μ
  simp only [ltSmulWindowInd, Pi.smul_apply, Pi.add_apply]
  split_ifs <;> simp [mul_add, mul_assoc]
include hγ'
theorem add_eq21 : fn179 D η l j (ϱ + arg38) (γ + γ') L = fn179 D η l j ϱ γ L ⊞₂ fn179 D η l j arg38 γ' L := by
  rw [fn179, fn179, fn179, ← (add_eq_and_smul (admissibleWt_ltSmul hγ) (admissibleWt_ltSmul hγ') 0 hL).1]
  congr 1
  funext i μ
  simp only [ltSmulWindowInd, Pi.add_apply]
  split_ifs <;> simp <;> ring
theorem dist_pow_eq_integral_sub_pow_restrictIco (h : Struct39 p η l) :
    dist (fn179 D η l j ϱ γ L) (fn179 D η l j ϱ γ' L) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂restrictIcoOne p := by
  have m := D.isFiniteMeasure_and_ico_one
  rw [D.eq_restrictIco (by have := h.le20; omega)] at m
  have := m.1
  rw [hγ.integral_sub_pow m.2.1 hγ', dist_pow_eq_pow_add, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, inner__eq_mul_logRatio h hγ hγ hL, inner__eq_mul_logRatio h hγ' hγ' hL,
    inner__eq_mul_logRatio h hγ hγ' hL]
  ring
end NSAbsEqZero

private theorem integral_sub_pow_eq {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} (e : γ =ᵐ[m] γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m = 0 :=
  integral_eq_zero_of_ae (e.mono fun μ hμ => by simp [hμ])

section Limits
variable {X : Type} [MetricSpace X] {x y : ℕ → X} {a b : X}
private theorem tendsto_atTop5 {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hx : ∀ n, dist (x n) a ^ 2 = r n) :
    Tendsto x atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [← hx] using hr.sqrt
variable [MetricCone X]
private theorem tendsto_eq_gt_inner__inner_ (hx : Tendsto x atTop (𝓝 a)) (b : X) :
    Tendsto (fun n => inner_ (x n) b) atTop (𝓝 (inner_ a b)) := by
  simpa only [Function.comp_def] using (continuous_eq_gt_inner__one.tendsto (a, b)).comp (hx.prodMk_nhds tendsto_const_nhds)
private theorem tendsto_eq_gt_atTop6 [Convexity X] (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (a ⊞₂ b)) := by
  simpa only [Function.comp_def] using (continuous_eq_gt_one.tendsto (a, b)).comp (hx.prodMk_nhds hy)
private theorem aux159 {K : Type} [Field K] {M : FinSystem.{0} K} {Ξ a b : M.F} {x y : ℕ → M.F}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) (h : ∀ n, Eq7 Ξ (x n) (y n)) : Eq7 Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun n => dist (x n) a + dist (y n) b) ?_ fun n => ?_)
    (zero_le_iInf _ _ _)
  · simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy)
  · have h₁ := iInf_le_iInf_add_iInf Ξ a (x n) b
    have h₂ := iInf_le_iInf_add_iInf Ξ (x n) (y n) b
    rw [h n] at h₂
    linarith [iInf_le_dist3 Ξ a (x n), iInf_le_dist3 Ξ (y n) b, dist_comm a (x n)]
end Limits

namespace FinSystemVecNe
open NSAbsEqEq hiding smul_eq_smul26
open NSAbsEqZero
variable [W.IsDense] (O : FinSystemVecNe D η l G) (h : Struct39 p η l) (hG : And3 D η l j G)
include h hG
theorem lift_one_zero_add : O.Lift 1 0 (G.up (j + 1)) where
  field44 := AdmissibleWt.const 0
  eqvIsEqvIsEqvIs := (hG.bigSum_eq_gt_lt h j.le_succ).1
  le := by simpa using (hG.bigSum_eq_gt_lt h j.le_succ).2.2.1
  isUniformImpInner_ L hL := by simpa using inner__add_one_add h hG hL
  eq53 := by rw [O.Z.zero_eq_zero (by simp), one_smul, zero_eq]
  imp2 L hL := (hG.bigSum_add_one_ofRVP h hL).2
theorem lift_one_ofRVP : O.Lift 1 1 (ofRVPDigitZero G) where
  field44 := AdmissibleWt.const 1
  eqvIsEqvIsEqvIs := hG.eqvIs h
  le := by simpa using hG.ofRV2 h
  isUniformImpInner_ L hL := by simpa using (hG.inner__ofRVP_add_one h hL).1
  eq53 := by rw [O.ofRVP_linForm_eq_one h hG (mapRange_basisVec_vecPow_ne_zero 0), mapRange_basisVec_vecPow_eq_single_one, one_smul]
  imp2 L hL := (hG.bigSum_add_one_ofRVP h hL).1
variable {O} {ϱ arg38 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : OmegaImpZMod W (j + 1)}
theorem Lift.linForm_eq_smul_mapRange (hq : O.Lift ϱ γ q) {a : VecPow p j} (ha : mapRangePDigitZero a ≠ 0) :
    O.eq53 (q (linFormEvensAbbrev a)) = ϱ • O.G' a ⊞₂ O.Z.F γ (mapRangePDigitZero a) := by
  obtain ⟨g, rfl⟩ := absEq_zero_eq ha
  have move : ∀ {x : OmegaImpZMod W (j + 1)}, Eqv x → O.T.b.unit2 g (O.eq53 (x (linFormEvensAbbrev (basisVec 0)))) = O.eq53 (x (linFormEvensAbbrev (absEqGt g 0))) :=
    fun hx => by rw [O.T.unit_eq_unit3, theoremUnit_unit_eq_evens, hx.evens_smul_linForm_eq g (mapRange_basisVec_vecPow_ne_zero 0)]
  rw [← move hq.eqvIsEqvIsEqvIs.eqv, hq.eq53, ← O.aux68 h hG hq.field44 g (mapRange_basisVec_vecPow_ne_zero 0), mapRange_basisVec_vecPow_eq_single_one, G',  G',
    ← move (O.lift_one_zero_add h hG).eqvIsEqvIsEqvIs.eqv, SysAction.unit2, eq551, smul_eq_smul42]
  rfl
theorem Lift.atTop2 (hq : O.Lift ϱ γ q) (g : fn85 p j) (i : ℕ) : AtTopAndInner_ G g (Finsupp.single i ϱ) (q (linFormEvensAbbrev (absEqGt g i))) :=
  atTop_single_linForm_absEq h hG g i hq.eqvIsEqvIsEqvIs.eqv hq.le hq.isUniformImpInner_
theorem Lift.inner__eq (hq : O.Lift ϱ γ q) (hq' : O.Lift arg38 γ' q') {L} (hL : IsUniform L) :
    inner_ (q L) (q' L) = ϱ * arg38 * (j * logRatio η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂restrictIcoOne p := by
  have d := mapRange_absEq_ne_zero (1 : fn85 p j) 0
  rw [hq.eqvIsEqvIsEqvIs.eqv.inner__eq hq'.eqvIsEqvIsEqvIs.eqv (isUniform_linForm2 d) hL, ← O.inner__eq_inner_12 h hG (hq.atTop2 h hG 1 0).mem61 (hq'.atTop2 h hG 1 0).mem61,
    hq.linForm_eq_smul_mapRange h hG d, hq'.linForm_eq_smul_mapRange h hG d,
    (O.inner__smul_absEq_zero h hG (O.andInner h hG 1 hq.field44 d) (O.andInner h hG 1 hq'.field44 d) _ _).1,
    O.Z.inner__eq3 hq.field44 hq'.field44 d, O.lawOn h hG]
theorem Lift.dist_eq_dist10 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') {L} (hL : IsUniform L) :
    dist (q L) (q' L) = dist (fn179 D η l j ϱ γ L) (fn179 D η l j ϱ γ' L) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_pow_eq_pow_add, dist_pow_eq_pow_add, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2,
    hq.inner__eq h hG hq hL, hq'.inner__eq h hG hq' hL, hq.inner__eq h hG hq' hL, inner__eq_mul_logRatio h hq.field44 hq.field44 hL,
    inner__eq_mul_logRatio h hq'.field44 hq'.field44 hL, inner__eq_mul_logRatio h hq.field44 hq'.field44 hL]
theorem Lift.eq301 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (e : γ =ᵐ[restrictIcoOne p] γ') {L} (hL : IsUniform L) :
    q L = q' L := by
  rw [← dist_eq_zero, hq.dist_eq_dist10 h hG hq' hL, ← sq_eq_zero_iff, dist_pow_eq_integral_sub_pow_restrictIco hq.field44 hq'.field44 hL h,
    integral_sub_pow_eq e]
theorem Lift.twistBy (hq : O.Lift ϱ γ q) (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : IsUniform L) :
    q (fun ω => β * L ω) = q L := by
  have eqv : Eqv fun E : Omega → ZMod (p ^ (j + 1)) => q (β.mulLeft ∘ E) := hq.eqvIsEqvIsEqvIs.eqv.comp (cardDiv _)
  have d := mapRange_absEq_ne_zero (1 : fn85 p j) 0
  obtain ⟨σ, rfl⟩ := (isUniform_linForm2 d).conj hL
  refine (eqv σ _ (isUniform_linForm2 d)).symm.trans (.trans (congrArg (σ • ·) ?_) (hq.eqvIsEqvIsEqvIs.eqv σ _ (isUniform_linForm2 d)))
  have hβ : pDigit p 0 (β : ZMod (p ^ (j + 1))) ≠ 0 := (isUnit_iff_pDigit_zero _).1 β.isUnit
  have d' : mapRangePDigitZero ((β : ZMod (p ^ (j + 1))) • absEqGt (1 : fn85 p j) 0) ≠ 0 := by
    rw [mapRange_smul_eq_pDigit_zero_smul_mapRange]
    exact smul_ne_zero hβ d
  obtain ⟨g, hg⟩ := absEq_zero_eq d'
  have form : linFormEvensAbbrev (absEqGt g 0) = β.mulLeft ∘ linFormEvensAbbrev (absEqGt 1 0) := by rw [hg]; exact linForm_smul_eq_gt _ _ _
  have theta : fn151 W evens g (Finsupp.single 0 (ϱ : ℝ)) = fn151 W evens (1 : fn85 p j) (Finsupp.single 0 (ϱ : ℝ)) := by
    rw [evens_single_zero_eq, evens_single_zero_eq, form]
    exact congrArg _ (ofRV_eq_ofRV3 (fun _ _ e => congrArg β.mulLeft e) fun _ _ e => β.mulLeft.injective e)
  have unit : O.G' (absEqGt g 0) = O.G' (absEqGt 1 0) := by
    rw [G', form]
    exact congrArg O.eq53 ((hG.bigSum_eq_gt_lt h j.le_succ).2.2.2.1 β _ (isUniform_linForm2 d))
  beta_reduce
  rw [← form]
  refine O.eq314 h hG ((hq.atTop2 h hG g 0).congr h hG theta).mem61 (hq.atTop2 h hG 1 0).mem61 ?_
  rw [hq.linForm_eq_smul_mapRange h hG (mapRange_absEq_ne_zero g 0), hq.linForm_eq_smul_mapRange h hG d, unit, hg, mapRange_smul_eq_pDigit_zero_smul_mapRange, O.Z.smul_eq5 hq.field44 hβ]
set_option linter.unusedSectionVars false in
theorem Lift.smul (hq : O.Lift ϱ γ q) (c : ℝ≥0) : O.Lift (c * ϱ) (c • γ) fun E => c • q E where
  field44 := hq.field44.smul c
  eqvIsEqvIsEqvIs := ⟨hq.eqvIsEqvIsEqvIs.eqv.smul c, fun E hE => (hq.eqvIsEqvIsEqvIs.inPolar E hE).smul c⟩
  le := by simpa only [mul_smul] using hq.le.smul c
  isUniformImpInner_ L hL := by rw [inner__smul_eq_mul_inner_, hq.isUniformImpInner_ L hL, NNReal.coe_mul, mul_assoc]
  eq53 := by rw [O.smul_eq_smul30, hq.eq53, smul_eq_smul, mul_smul, O.Z.zModNeZeroImpSmul hq.field44 c (by simp)]
  imp2 L hL := by rw [smul_eq_smul26 hq.field44 hL, Eq7, iInf_smul_eq_mul, hq.imp2 L hL, mul_zero]
private theorem Lift.aux493 (hq : O.Lift ϱ γ q) (hq' : O.Lift arg38 γ' q') {L} (hL : IsUniform L) :
    Eq7 (bigSumRangeEq2 W (j + 1) L) (q L ⊞₂ q' L) (fn179 D η l j (ϱ + arg38) (γ + γ') L) := by
  obtain ⟨B, hB⟩ := hL.aux324
  obtain ⟨opposite2, -, -, aux25, -⟩ := pred_bigSum_of_opposite_bigSum (D := D) hL hB
  rw [add_eq21 hq.field44 hq'.field44 hL]
  exact (inner__le_inner__and_inner__le_inner_ opposite2 (aux25 _ (admissibleWt_ltSmul hq.field44)) (aux25 _ (admissibleWt_ltSmul hq'.field44)) (hq.imp2 L hL)
    (hq'.imp2 L hL)).2 (by rw [hq.inner__eq h hG hq' hL, ← fn179, ← fn179, inner__eq_mul_logRatio h hq.field44 hq'.field44 hL])
theorem Lift.box (hq : O.Lift ϱ γ q) (hq' : O.Lift arg38 γ' q') : O.Lift (ϱ + arg38) (γ + γ') fun E => q E ⊞₂ q' E := by
  have field44 := hq.field44.add hq'.field44
  have eqv := hq.eqvIsEqvIsEqvIs.eqv.box hq'.eqvIsEqvIsEqvIs.eqv
  have inPolar : ∀ L, IsUniform L → InPolar (q L ⊞₂ q' L) := fun L hL => by
    simpa using (Eq7.pDigit hL (by have := h.le20; omega) (admissibleWt_ltSmul field44) (hq.aux493 h hG hq' hL)).1 0
  have d := mapRange_absEq_ne_zero (1 : fn85 p j) 0
  have eq53 : O.eq53 (q (linFormEvensAbbrev (absEqGt 1 0)) ⊞₂ q' (linFormEvensAbbrev (absEqGt 1 0))) =
      (ϱ + arg38) • O.G' (absEqGt 1 0) ⊞₂ O.Z.F (γ + γ') (mapRangePDigitZero (absEqGt (1 : fn85 p j) 0)) := by
    rw [O.eq527 h hG (hq.atTop2 h hG 1 0).mem61 (hq'.atTop2 h hG 1 0).mem61, hq.linForm_eq_smul_mapRange h hG d, hq'.linForm_eq_smul_mapRange h hG d,
      (O.inner__smul_absEq_zero h hG (O.andInner h hG 1 hq.field44 d) (O.andInner h hG 1 hq'.field44 d) _ _).2,
      O.Z.add_eq15 hq.field44 hq'.field44 d]
  refine ⟨field44, ⟨eqv, inPolar⟩, fun E E' hE => ?_, fun L hL => ?_, mapRange_basisVec_vecPow_eq_single_one (p := p) (j := j) 0 ▸ eq53,
    fun L hL => hq.aux493 h hG hq' hL⟩
  ·
    have split : ∀ L, IsUniform (paired L E') → (q L ⊞₂ q' L) ⊞₂ (ϱ + arg38) • ofRV W E' =
        (q L ⊞₂ ϱ • ofRV W E') ⊞₂ (q' L ⊞₂ arg38 • ofRV W E') := fun L hL => by
      have fix : ∀ c : ℝ≥0, DependsOnRV E' (c • ofRV W E') := fun c => (zeroZero_abs_dependsOnRV_and E').1.smul c _ (dependsOnRV_ofRV hL.snd.1)
      rw [(dist_pow_eq_dist4 hL.aux451 (hq.eqvIsEqvIsEqvIs.inPolar L hL.aux165) (hq'.eqvIsEqvIsEqvIs.inPolar L hL.aux165) (inPolar L hL.aux165) (hq.eqvIsEqvIsEqvIs.eqv.dependsOnRV hL.aux165)
        (hq'.eqvIsEqvIsEqvIs.eqv.dependsOnRV hL.aux165) (fix ϱ) (fix arg38)).2.2, smul_eq_add_smul5]
    exact (split _ (hE.isUniform_paired_eq_gt2 id)).trans
      ((congrArg₂ (· ⊞₂ ·) (hq.le E E' hE) (hq'.le E E' hE)).trans (split E hE).symm)
  · have mem := ((hq.atTop2 h hG 1 0).box h hG (hq'.atTop2 h hG 1 0)).mem61
    have prod := (O.inner__smul_absEq_zero h hG (O.andInner h hG 1 field44 d) (O.zeroZero_abs_andInner h hG 1).zero (ϱ + arg38) 1).1
    rw [eqv.inner__eq (O.lift_one_zero_add h hG).eqvIsEqvIsEqvIs.eqv (isUniform_linForm2 d) hL, ← O.inner__eq_inner_12 h hG mem (atTop_single_one_ge h hG 1 0).mem61, eq53]
    simpa using prod
theorem lift2 {h6 : ℕ → ℝ → ℝ≥0} {qs : ℕ → OmegaImpZMod W (j + 1)} (hq : ∀ n, O.Lift ϱ (h6 n) (qs n))
    (hγ : AdmissibleWt p γ) (e : Tendsto (fun n => ∫ μ, ((h6 n μ : ℝ) - γ μ) ^ 2 ∂restrictIcoOne p) atTop (𝓝 0)) :
    ∃ q, O.Lift ϱ γ q := by
  have h8 : ∀ L, IsUniform L → Tendsto (fun n => fn179 D η l j ϱ (h6 n) L) atTop (𝓝 (fn179 D η l j ϱ γ L)) :=
    fun L hL => tendsto_atTop5 e fun n => dist_pow_eq_integral_sub_pow_restrictIco (hq n).field44 hγ hL h
  obtain ⟨q, lim⟩ : ∃ q : OmegaImpZMod W (j + 1), ∀ L, IsUniform L → Tendsto (fun n => qs n L) atTop (𝓝 (q L)) := by
    refine ⟨fun L => limUnder atTop fun n => qs n L, fun L hL => CauchySeq.tendsto_limUnder ?_⟩
    have := (h8 L hL).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [fun m n => (hq m).dist_eq_dist10 h hG (hq n) hL] using this
  refine ⟨q, hγ, ⟨fun g E hE => ?_, fun E hE => ?_⟩, fun E E' hE => ?_, fun L hL => ?_, ?_, fun L hL => ?_⟩
  · refine tendsto_nhds_unique ((lim E hE).const_smul g) ?_
    simpa only [fun n => (hq n).eqvIsEqvIsEqvIs.eqv g E hE] using lim _ (hE.permute g)
  · exact isClosed_abs_inPolar.mem_of_tendsto (lim E hE) (.of_forall fun n => (hq n).eqvIsEqvIsEqvIs.inPolar E hE)
  · refine tendsto_nhds_unique (tendsto_eq_gt_atTop6 (lim _ (hE.isUniform_paired_eq_gt2 id).aux165) tendsto_const_nhds) ?_
    exact (tendsto_eq_gt_atTop6 (lim E hE.aux165) tendsto_const_nhds).congr fun n => ((hq n).le E E' hE).symm
  · refine tendsto_nhds_unique (tendsto_eq_gt_inner__inner_ (lim L hL) _) ?_
    exact tendsto_const_nhds.congr fun n => ((hq n).isUniformImpInner_ L hL).symm
  · refine tendsto_nhds_unique (((lipschitzWith_one_unit2 O.T.eq53).continuous.tendsto _).comp (lim _ (isUniform_linForm_basisVec_vecPow 0))) ?_
    refine (tendsto_eq_gt_atTop6 tendsto_const_nhds (tendsto_atTop5 e fun n => ?_)).congr fun n => (hq n).eq53.symm
    rw [O.Z.dist_pow_eq_integral_sub_pow (hq n).field44 hγ (by simp), O.lawOn h hG]
  · exact aux159 (lim L hL) (h8 L hL) fun n => (hq n).imp2 L hL
theorem Lift.totalOf (hq : O.Lift ϱ γ q) {L} (hL : IsUniform L) :
    inner_ (ofRV W L) (q L) = ϱ * (j * logRatio η) + ∫ μ, (γ μ : ℝ) ∂restrictIcoOne p := by
  have d := mapRange_absEq_ne_zero (1 : fn85 p j) 0
  have up := hG.bigSum_eq_gt_lt h j.le_succ
  have is := coordIdx_evens_linForm_absEq (1 : fn85 p j) 0
  have low : ∀ u ∈ closureAbsExistsTheoremModPSystem G 1, ϱ * inner_ u (G.up (j + 1) (linFormEvensAbbrev (absEqGt 1 0))) +
      inner_ (O.eq53 u) (O.Z.F γ (mapRangePDigitZero (absEqGt (1 : fn85 p j) 0))) ≤ inner_ u (q (linFormEvensAbbrev (absEqGt 1 0))) := fun u hu => by
    rw [← O.inner__eq_inner_12 h hG hu (hq.atTop2 h hG 1 0).mem61, ← O.inner__eq_inner_12 h hG hu (atTop_single_one_ge h hG 1 0).mem61, hq.linForm_eq_smul_mapRange h hG d,
      ← inner__smul_eq_mul_inner_2]
    exact inner__add_inner__inner_ _ _ _
  have top := low _ (atTop_single_ofRV_linForm h hG 1 0).mem61
  have neg := low _ (evens_single_sub_eq_coordIdx_evens (W := W) (1 : fn85 p j) 0 ▸ (atTop_evens h hG 1 _).mem61)
  have opposite2 := (coordIdxPowAdd evens (1 : fn85 p j) 0).opposite2 (W := W)
  have aux25 := (opposite2.eq_pred_iff _).1 (Struct4.pred_top_sub2 ((up.1.eqv.dependsOnRV (isUniform_linForm2 d)).on is.ge))
  have le := opposite2.inner__inner__le (q (linFormEvensAbbrev (absEqGt 1 0)))
  obtain ⟨m₁, m₂⟩ := O.totalOf h hG hq.field44 1 0 0
  have mG := up.2.2.2.2.1 _ (isUniform_linForm2 d)
  rw [ite_eq_left rfl, O.lawOn h hG] at m₁ m₂
  rw [is.top] at m₁ aux25 le
  rw [inner__eq_inner_ (G.up _ _), inner__eq_inner_ (G.up _ _), mG] at aux25
  rw [inner__eq_inner_ (q _), inner__eq_inner_ (q _)] at le
  rw [m₁, mG] at top
  rw [m₂, eq_neg_of_add_eq_zero_right aux25] at neg
  rw [eqv_ofRV_omega_imp.inner__eq hq.eqvIsEqvIsEqvIs.eqv (isUniform_linForm2 d) hL]
  linarith
end FinSystemVecNe

end CoreLib.ModP
