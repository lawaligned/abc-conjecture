module

public import Arithmetic.CoreLib.ModP.IsUniformPairedZeroOne

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSFn2
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ} {η l : ℝ} {D : ImpGeZeroImpOmega W} {G : OmegaImpZMod W j}

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Convexity X] {u : ℕ → X} {x z : X} {c : ℝ}
theorem le_inner__inclOf (h : ∀ i, c ≤ inner_ (u i) z) (N : ℕ) : c ≤ inner_ (inclOf u N) z := by
  refine le_trans ?_ ((inclOf_mem u N).1 z)
  rw [le_div_iff₀ (by positivity)]
  simpa [mul_comm] using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ => h i
omit [Convexity X] in
theorem le_inner_2 (lim : Tendsto u atTop (𝓝 x)) (h : ∀ i, c ≤ inner_ (u i) z) : c ≤ inner_ x z :=
  ge_of_tendsto' ((continuous_eq_gt_inner__one.tendsto (x, z)).comp (lim.prodMk_nhds tendsto_const_nhds)) h
end Cone

def upperEndSmulMapRangeDefImpGe (O : FinSystemVecNe D η l G) (a b : VecPow p j) : O.T.N.F :=
  upperEndToNNRealDef η l • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (fn235 η l) (mapRangePDigitZero a)
def upperEndZeroUpperEndZeroOne (D : ImpGeZeroImpOmega W) (η l : ℝ) (j : ℕ) : W.M.F :=
  fn179 D η l j (upperEndToNNRealDef η l) (fn235 η l) (basisVecVecPowDef p j 0) ⊞₂ fn179 D η l j (upperEndToNNRealDef η l) 0 (basisVecVecPowDef p j 1)

theorem inner__le_inner_5 (O : FinSystemVecNe D η l G) (u u' : W.M.F) : inner_ u u' ≤ inner_ (O.eq53 u) (O.eq53 u') :=
  (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ u u').1
theorem nrm_eq_nrm4 (O : FinSystemVecNe D η l G) (u : W.M.F) : nrm (O.eq53 u) = nrm u := (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ u u).2

variable [W.IsDense] (O : FinSystemVecNe D η l G) (h : Struct39 p η l) (hG : And3 D η l j G)
include h hG
theorem eqvIs_add_one2 : EqvIsUniformImp (G.up (j + 1)) := (hG.bigSum_eq_gt_lt h j.le_succ).1
theorem basisVec_eq_add_one {a b : ℕ} (hab : a ≠ b) :
    O.G' (basisVec a) ⊞₂ O.G' (basisVec b) = O.eq53 (G.up (j + 1) (basisVecVecPowDef p j a) ⊞₂ G.up (j + 1) (basisVecVecPowDef p j b)) :=
  (absEq_eq_bigSum O h hG 1 hab).trans (by rw [bigSumEqGt, bigSum_eq2 hab]; rfl)
theorem isFin5 {a b : VecPow p j} (ha : mapRangePDigitZero a ≠ 0) (hb : mapRangePDigitZero b ≠ 0) : O.Z.IsFinCovecImpNe (O.G' a ⊞₂ O.G' b) :=
  O.Z.coneClosed_abs_isFin.cone.box _ (O.isFin3 h hG ha) _ (O.isFin3 h hG hb)
theorem nrm_add_one_pow_eq_mul {L : Omega → ZMod (p ^ (j + 1))} (hL : IsUniform L) : nrm (G.up (j + 1) L) ^ 2 = j * logRatio η :=
  hG.nrm_pow_eq h (hL.comp (cardDiv_truncMod_zMod_pow j.le_succ))
theorem inner__add_one_add_one_eq_zero {L L' : Omega → ZMod (p ^ (j + 1))} (hL : IsUniform (paired L L')) :
    inner_ (G.up (j + 1) L) (G.up (j + 1) L') = 0 :=
  let ⟨u, u', i⟩ := isUniform_paired_iff_isUniform.1 hL
  inner__eq_zero8 i ((eqvIs_add_one2 h hG).inPolar L u) ((eqvIs_add_one2 h hG).eqv.dependsOnRV u) ((eqvIs_add_one2 h hG).eqv.dependsOnRV u')
theorem nrm_basisVec_zero_basisVec : nrm (O.G' (basisVec 0) ⊞₂ O.G' (basisVec 1)) ^ 2 = 2 * (j * logRatio η) := by
  rw [basisVec_eq_add_one O h hG zero_ne_one, nrm_eq_nrm4, nrm_pow_eq_nrm_pow_add_nrm, nrm_add_one_pow_eq_mul h hG (generalPosition_coordIdx_basisVec 0).isUniform, nrm_add_one_pow_eq_mul h hG (generalPosition_coordIdx_basisVec 1).isUniform,
    inner__add_one_add_one_eq_zero h hG (generalPosition_unionOmit_paired_basisVec zero_ne_one).isUniform]
  ring
theorem nrm_upperEnd_basisVec_zero_basisVec_one_pow : nrm (upperEndSmulMapRangeDefImpGe O (basisVec 0) (basisVec 1)) ^ 2 =
    upperEndToNNRealDef η l ^ 2 * (2 * (j * logRatio η)) + ∫ μ, (fn235 η l μ * fn235 η l μ : ℝ) ∂restrictIcoOne p := by
  rw [upperEndSmulMapRangeDefImpGe, nrm_pow_eq_nrm_pow_add_nrm, nrm_smul_eq_mul_nrm, mul_pow, nrm_basisVec_zero_basisVec O h hG, ← inner__eq_nrm_pow2 (O.Z.F _ _),
    O.Z.inner__eq3 (admissibleWt3 η l) (admissibleWt3 η l) (mapRange_basisVec_vecPow_ne_zero 0), O.lawOn h hG, inner__smul_eq_mul_inner_,
    ((isFin5 O h hG (mapRange_basisVec_vecPow_ne_zero 0) (mapRange_basisVec_vecPow_ne_zero 1)).field44 (admissibleWt3 η l)).1 _ (mapRange_basisVec_vecPow_ne_zero 0)]
  ring
omit hG in
theorem nrm_upperEnd_pow_eq_upperEnd_pow_mul : nrm (upperEndZeroUpperEndZeroOne D η l j) ^ 2 =
    upperEndToNNRealDef η l ^ 2 * (2 * (j * logRatio η)) + ∫ μ, (fn235 η l μ * fn235 η l μ : ℝ) ∂restrictIcoOne p := by
  have zero : AdmissibleWt p 0 := AdmissibleWt.const 0
  rw [← inner__eq_nrm_pow2, upperEndZeroUpperEndZeroOne, fn179, fn179, (add_eq_and_inner__eq_inner__add D (admissibleWt_ltSmul (admissibleWt3 η l)) (admissibleWt_ltSmul zero)
    (admissibleWt_ltSmul (admissibleWt3 η l)) (admissibleWt_ltSmul zero) (generalPosition_unionOmit_paired_basisVec zero_ne_one).isUniform).2, ← fn179, ← fn179,
    inner__eq_mul_logRatio h (admissibleWt3 η l) (admissibleWt3 η l) (generalPosition_coordIdx_basisVec 0).isUniform, inner__eq_mul_logRatio h zero zero (generalPosition_coordIdx_basisVec 1).isUniform]
  simp
  ring

theorem atTop_single_sub_one (g : fn85 p j) (a : ℕ) : AtTopAndInner_ G g (Finsupp.single a (-1)) ((coordIdxPowAdd evens g a).sub6 W) := by
  have := atTop_evens h hG g (Finsupp.single a (-((1 : ℝ≥0) : ℝ)))
  rwa [evens_single_sub_eq_coordIdx_evens, one_smul] at this
omit [Fact p.Prime] [W.IsDense] h hG in
theorem struct_eqMul_zero_one (i : ℕ) : Struct14 (eqMulAdd p j i) {0, 1} = Struct14 1 {0, 1} :=
  struct_eq_struct2 ((absEq_eqMul_eq_basisVec i).2.2 0 (by omega) (by omega)) ((absEq_eqMul_eq_basisVec i).2.2 1 (by omega) (by omega))
theorem atTop_eqMul_single_zero (i : ℕ) : AtTopAndInner_ G (eqMulAdd p j i) (Finsupp.single 0 (-1) + Finsupp.single 1 (-1))
    (ofRVUnionOmitZero W j (2 * i + 2) (2 * i + 3)) := by
  rw [← evensUnion_eqMul_zero_one_sub_eq_ofRV, evensUnion_sub_eq_coordIdx _ zero_ne_one]
  exact (atTop_single_sub_one h hG _ 0).box h hG (atTop_single_sub_one h hG _ 1)

variable {O} {h6 h8 : ℝ → ℝ≥0} {S : Set ℝ} {u : W.M.F}
theorem atTop_one_sumMem_zero_one_upperEnd_smulMul (hu : AtTopAndInner_ G 1 (sumMemSingle {0, 1} (aux17 p l)) u) (i : ℕ) :
    AtTopAndInner_ G 1 (sumMemSingle {0, 1} (upperEndToNNRealDef η l)) (smulMulAdd j (fn109 η l) u i) := by
  refine atTop_sumMem h hG (struct_eqMul_zero_one i) ?_
  have e : sumMemSingle {0, 1} (upperEndToNNRealDef η l) = sumMemSingle {0, 1} (aux17 p l) +
      (fn109 η l : ℝ) • (Finsupp.single 0 (-1) + Finsupp.single 1 (-1)) := by
    rw [sumMem_eq_single_add zero_ne_one, sumMem_eq_single_add zero_ne_one, aux_eq_upperEnd_add h, smul_add, add_add_add_comm]
    simp
  rw [e]
  exact (atTop_sumMem h hG (struct_eqMul_zero_one i).symm hu).box h hG ((atTop_eqMul_single_zero h hG i).smul h hG (fn109 η l))

theorem one19 (hb : AdmissibleWtMemIco p η l h6 h8) (hS : MeasurableSet S) (hA : window η l ⊆ S)
    (hu : Struct21 O (aux17 p l) (S.indicator h6) (S.indicator h8) u) (i : ℕ) :
    nrm (upperEndSmulMapRangeDefImpGe O (basisVec 0) (basisVec 1)) ^ 2 ≤ inner_ (O.eq53 (smulMulAdd j (fn109 η l) u i)) (upperEndSmulMapRangeDefImpGe O (basisVec 0) (basisVec 1)) := by
  have hψ := admissibleWt3 (p := p) η l
  have g₀ := generalPosition_unionOmit_paired_basisVec (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := isUniform_paired_iff_isUniform.1 g₀.isUniform
  have aux25 := isFin5 O h hG (mapRange_basisVec_vecPow_ne_zero 0) (mapRange_basisVec_vecPow_ne_zero 1)
  set V := O.G' (basisVec 0) ⊞₂ O.G' (basisVec 1) with hV
  set ψ := O.Z.F (fn235 η l) (mapRangePDigitZero (basisVec 0 : VecPow p j)) with h9
  set n := ofRVUnionOmitZero W j (2 * i + 2) (2 * i + 3) with hn
  have n₁ : -(2 * (j * logRatio η)) ≤ inner_ (O.eq53 n) V := by
    rw [hV, basisVec_eq_add_one O h hG zero_ne_one]
    refine le_trans (le_of_eq ?_) (inner__le_inner_5 O _ _)
    have f₀ := (eqvIs_add_one2 h hG).eqv.dependsOnRV u₀
    have f₁ := (eqvIs_add_one2 h hG).eqv.dependsOnRV u₁
    have par : _ + _ = _ := struct_top_sub2 (W := W) (supported5 (evensUnion_eqMul_zero_one i) (dependsOnRV_paired (eqvIs_add_one2 h hG).eqv (eqvIs_add_one2 h hG).eqv g₀.isUniform))
    rw [evensUnion_eqMul_zero_one_sub_eq_ofRV, (evensUnion_eqMul_zero_one i).top, inner__eq_inner_, inner__eq_inner__add_inner_3 g₀.isUniform (f₀.mono (factorsThru_paired3 _ _)) (f₁.mono (factorsThru_paired _ _)),
      (ofRV_paired_eq_ofRV ind).1, inner__eq_inner_4 ind (inPolar_ofRV3 u₀.1) (dependsOnRV_ofRV u₀.1) (dependsOnRV_ofRV u₁.1) f₁, eq70,
      inner__eq_inner_4 ind.symm (inPolar_ofRV3 u₁.1) (dependsOnRV_ofRV u₁.1) (dependsOnRV_ofRV u₀.1) f₀, (hG.bigSum_eq_gt_lt h j.le_succ).2.2.2.2.1 _ u₀,
      (hG.bigSum_eq_gt_lt h j.le_succ).2.2.2.2.1 _ u₁] at par
    rw [inner__eq_inner_]
    linarith
  have n₂ : -∫ μ, (fn235 η l μ : ℝ) ∂restrictIcoOne p ≤ inner_ (O.eq53 n) ψ := by
    have m₀ := (O.totalOf h hG hψ (eqMulAdd p j i) 0 0).2
    have m₁ := (O.totalOf h hG hψ (eqMulAdd p j i) 1 0).2
    rw [(absEq_eqMul_eq_basisVec i).2.2 0 (by omega) (by omega), O.lawOn h hG] at m₀ m₁
    rw [hn, ← evensUnion_eqMul_zero_one_sub_eq_ofRV, evensUnion_sub_eq_coordIdx _ zero_ne_one, FinSystemVecNe.eq53,
      (dist_unit_eq_dist3 h hG O.T (mem_closureAbs (atTop_single_sub_one h hG _ 0)) (mem_closureAbs (atTop_single_sub_one h hG _ 1))).2.1, inner__eq_inner_]
    refine le_trans (le_of_eq ?_) (inner__add_inner__inner_ _ _ _)
    rw [inner__eq_inner_, inner__eq_inner_ ψ, m₀, m₁]
    simp
  have c₁ : aux17 p l * (2 * (j * logRatio η)) ≤ inner_ V (O.eq53 u) := by
    rw [hu.eq53]
    refine le_trans ?_ ((add_le_add le_rfl (inner__add_inner__inner_ _ _ _)).trans (inner__add_inner__inner_ _ _ _))
    rw [inner__smul_eq_mul_inner_2, inner__eq_nrm_pow2, nrm_basisVec_zero_basisVec O h hG, (aux25.field44 (hb.hp.indicator2 hS)).1 _ (by simp),
      (aux25.field44 (hb.hm.indicator2 hS)).1 _ (by simp)]
    simp
  have c₂ : ∫ μ, (fn235 η l μ * fn235 η l μ : ℝ) ∂restrictIcoOne p + fn109 η l * ∫ μ, (fn235 η l μ : ℝ) ∂restrictIcoOne p ≤ inner_ ψ (O.eq53 u) := by
    rw [hu.eq53]
    refine le_trans ?_ ((add_le_add le_rfl (inner__add_inner__inner_ _ _ _)).trans (inner__add_inner__inner_ _ _ _))
    have hd : (Finsupp.single 0 1 : Vec p) ≠ 0 := by simp
    have hθ : AdmissibleWt p fun _ => fn109 η l := AdmissibleWt.const _
    have add := inner__add_inner__inner_ (O.Z.F (fn235 η l) (Finsupp.single 0 1)) (O.Z.F (fn235 η l) (Finsupp.single 0 1))
      (O.Z.F (fun _ => fn109 η l) (Finsupp.single 0 1))
    rw [← O.Z.add_eq15 hψ hθ hd, O.Z.inner__eq3 hψ hψ hd, O.Z.inner__eq3 hψ hθ hd, O.Z.inner__eq3 hψ (hψ.add hθ) hd,
      integral_mul_const, mul_comm] at add
    rw [inner__smul_eq_mul_inner_2, inner__eq_inner_, h9, (aux25.field44 hψ).1 _ (mapRange_basisVec_vecPow_ne_zero 0), mapRange_basisVec_vecPow_eq_single_one,
      O.Z.inner__eq3 hψ (hb.hp.indicator2 hS) hd, O.Z.inner__eq_zero13 hψ (hb.hm.indicator2 hS) (linearIndependent_zMod_single_one_vec_single zero_ne_one),
      mul_zero, zero_add, add_zero, ← O.lawOn h hG]
    refine add.trans_eq (integral_congr_ae ?_)
    filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae O.Z.m from O.Z.ico_one_eq_zero2] with μ hμ
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [hb.indicator_mul_eq_mul_add_mul h hA hμ]
  rw [smulMulAdd, FinSystemVecNe.eq53, (dist_unit_eq_dist3 h hG O.T (mem_closureAbs (atTop_sumMem h hG (struct_eqMul_zero_one i).symm hu.atTop2))
    (mem_closureAbs ((atTop_eqMul_single_zero h hG i).smul h hG (fn109 η l)))).2.1, O.T.smul_eq_smul30, nrm_upperEnd_basisVec_zero_basisVec_one_pow O h hG, inner__eq_inner_]
  refine le_trans ?_ (inner__add_inner__inner_ _ _ _)
  have b₁ := inner__add_inner__inner_ (O.eq53 u) (upperEndToNNRealDef η l • V) ψ
  have b₂ := inner__add_inner__inner_ (O.eq53 n) (upperEndToNNRealDef η l • V) ψ
  rw [inner__smul_eq_mul_inner_2] at b₁ b₂
  rw [inner__smul_eq_mul_inner_2, upperEndSmulMapRangeDefImpGe, ← hV, ← h9, inner__eq_inner_ _ (O.eq53 u), inner__eq_inner_ _ (O.eq53 n)]
  rw [inner__eq_inner_] at c₁ c₂
  rw [aux_eq_upperEnd_add h, NNReal.coe_add] at c₁
  have r := (upperEndToNNRealDef η l).coe_nonneg
  have t := (fn109 η l).coe_nonneg
  linarith [mul_le_mul_of_nonneg_left c₁ r, mul_le_mul_of_nonneg_left b₂ t, mul_le_mul_of_nonneg_left n₂ t,
    mul_le_mul_of_nonneg_left n₁ (mul_nonneg t r)]

structure ZeroEq (O : FinSystemVecNe D η l G) (u Φ : W.M.F) : Prop where
  memOneZeroOneUpperEnd : Φ ∈ fn228 G 1 {0, 1} (upperEndToNNRealDef η l)
  eq53 : O.eq53 Φ = upperEndSmulMapRangeDefImpGe O (basisVec 0) (basisVec 1)
  on : SupportedIn (unionOmitFact p j 0 1) Φ
  imp2 : Eq7 (bigSumAddOne W j) Φ (upperEndZeroUpperEndZeroOne D η l j)
  cut : DependsOnRV (fn280 p j 0 1) Φ → zero3 W (fn109 η l) u = Φ

theorem aux363 (hb : AdmissibleWtMemIco p η l h6 h8) (hS : MeasurableSet S) (hA : window η l ⊆ S)
    (hu : Struct21 O (aux17 p l) (S.indicator h6) (S.indicator h8) u) : ∃ Φ, ZeroEq O u Φ := by
  have hp : 3 ≤ p := by linarith [h.le20]
  have field44 := fun {a} (ha : AdmissibleWt p a) => admissibleWt_ltSmul (η := η) (l := l) (j := j) (ϱ := aux17 p l) ha
  obtain ⟨C, up⟩ := aux33 D hp (field44 (hb.hp.indicator2 hS)) (field44 (hb.hm.indicator2 hS)) (fn109 η l) hu.fix hu.imp2
    (ξ := upperEndZeroUpperEndZeroOne D η l j) (by
      rw [upperEndZeroUpperEndZeroOne, fn179, fn179]
      congr 1
      · exact eq261 D (admissibleWt_ltSmul (admissibleWt3 η l))
          (fun i => (field44 (hb.hp.indicator2 hS) i).aux36 measurable_const)
          (fun i hi μ hμ => (hb.aux9 h hA hi hμ).1.symm) (generalPosition_coordIdx_basisVec 0).isUniform
      · exact eq261 D (admissibleWt_ltSmul (AdmissibleWt.const 0))
          (fun i => (field44 (hb.hm.indicator2 hS) i).aux36 measurable_const)
          (fun i hi μ hμ => (hb.aux9 h hA hi hμ).2.symm) (generalPosition_coordIdx_basisVec 1).isUniform)
  set field47 := upperEndSmulMapRangeDefImpGe O (basisVec 0) (basisVec 1)
  set β : ℕ → ℕ → W.M.F := fun m N => inclOf (fun i => smulMulAdd j (fn109 η l) u (m + i)) N with hβ
  choose r r₀ r₁ r₂ using up
  have atTop2 : ∀ m N, AtTopAndInner_ G 1 (sumMemSingle {0, 1} (upperEndToNNRealDef η l)) (β m N) := fun m N =>
    AtTopAndInner_.inclOf_mem_unit h hG (fun i => atTop_one_sumMem_zero_one_upperEnd_smulMul h hG hu.atTop2 (m + i)) N
  have low : ∀ m N, nrm field47 ^ 2 ≤ inner_ (O.eq53 (β m N)) field47 := fun m N => by
    rw [hβ, FinSystemVecNe.eq53, unit_inclOf_eq_inclOf h hG O.T fun i => mem_closureAbs (atTop_one_sumMem_zero_one_upperEnd_smulMul h hG hu.atTop2 (m + i))]
    exact le_inner__inclOf (fun i => one19 h hG hb hS hA hu (m + i)) N
  have h9 : ∀ m N, dist (O.eq53 (β m N)) field47 ^ 2 + r m N ^ 2 ≤ C / (N + 1) := fun m N => by
    have := r₁ m N
    rw [nrm_upperEnd_pow_eq_upperEnd_pow_mul h, ← nrm_upperEnd_basisVec_zero_basisVec_one_pow O h hG] at this
    rw [dist_pow_eq_pow_add, nrm_eq_nrm4]
    linarith [low m N]
  have ε : Tendsto (fun N : ℕ => √(C / (N + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C |>.comp (tendsto_add_atTop_nat 1)).sqrt
  have h10 : ∀ m, Tendsto (fun N => O.eq53 (β m N)) atTop (𝓝 field47) := fun m => tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [h9 m N])) ε)
  have iso : ∀ {x y}, x ∈ closureAbsExistsTheoremModPSystem G 1 → y ∈ closureAbsExistsTheoremModPSystem G 1 → dist (O.eq53 x) (O.eq53 y) = dist x y := fun hx hy =>
    (dist_unit_eq_dist3 h hG O.T hx hy).1
  obtain ⟨Φ, lim⟩ : ∃ Φ, Tendsto (β 0) atTop (𝓝 Φ) := by
    refine cauchySeq_tendsto_of_complete ?_
    have := (h10 0).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [iso (mem_closureAbs (atTop2 0 _)) (mem_closureAbs (atTop2 0 _))] using this
  have memOneZeroOneUpperEnd : Φ ∈ fn228 G 1 {0, 1} (upperEndToNNRealDef η l) := mem_closure_of_tendsto lim (Eventually.of_forall (atTop2 0))
  have eq53 : O.eq53 Φ = field47 := by
    refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) (h10 0)
    simpa only [iso (mem_closureAbs (atTop2 0 _)) (fn228.mem_closureAbs2 memOneZeroOneUpperEnd)] using tendsto_iff_dist_tendsto_zero.1 lim
  have lim' : ∀ m, Tendsto (β m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 (by
    simpa only [← eq53, iso (mem_closureAbs (atTop2 m _)) (fn228.mem_closureAbs2 memOneZeroOneUpperEnd)] using tendsto_iff_dist_tendsto_zero.1 (h10 m))
  have on : SupportedIn (unionOmitFact p j 0 1) Φ := fun γ I hγ hd => by
    obtain ⟨m, hm⟩ := zero_eq7 (p := p) (j := j) I
    refine (zeroZero_abs_mem_smul {γ}).2.mem_of_tendsto (lim' m) (Eventually.of_forall fun N => ?_) γ rfl
    refine (inclOf_mem _ N).2.2.2 _ ((zeroZero_abs_mem_smul {γ}).1.isClosedConvex (zeroZero_abs_mem_smul {γ}).2) fun i _ _ e => ?_
    exact e ▸ supportedIn_unionOmit_zero_one hu.fix _ (m + i) γ I hγ (Finset.disjoint_union_left.2 ⟨hd, hm _ (by omega)⟩)
  refine ⟨Φ, memOneZeroOneUpperEnd, eq53, on, le_antisymm ?_ (zero_le_iInf _ _ _), fun fix => ?_⟩
  · have t₁ := tendsto_iff_dist_tendsto_zero.1 lim
    have t₂ : Tendsto (r 0) atTop (𝓝 0) :=
      squeeze_zero (r₀ 0) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [h9 0 N])) ε
    refine ge_of_tendsto' (by simpa using (t₁.add t₂).add ε) fun N => ?_
    rw [dist_comm]
    exact r₂ 0 N Φ on
  · have pr : ∀ i, zero3 W (fn109 η l) u = condProj (fn280 p j 0 1) (smulMulAdd j (fn109 η l) u i) := fun i => by
      rw [zero_eq_zero11 (evensUnion_eqMul_zero_one i) hu.fix, evensUnion_eqMul_zero_one_sub_eq_ofRV, smulMulAdd]
    have cone := zeroZero_abs_dependsOnRV_and (X := W.M.F) (fn280 p j 0 1)
    have h₁ : nrm (zero3 W (fn109 η l) u) ^ 2 ≤ inner_ Φ (zero3 W (fn109 η l) u) :=
      le_inner_2 lim fun N => le_inner__inclOf (fun i => by rw [pr (0 + i)]; exact (proj_mem_and_inner_ cone.1 cone.2 _).2.1.ge) N
    have h₂ := (proj_mem_and_inner_ cone.1 cone.2 (smulMulAdd j (fn109 η l) u 0)).2.2.2.2 Φ fix
    have h₃ := one19 h hG hb hS hA hu 0
    rw [← condProj, ← pr 0] at h₂
    rw [show upperEndSmulMapRangeDefImpGe O (basisVec 0) (basisVec 1) = O.eq53 Φ from eq53.symm, nrm_eq_nrm4,
      (dist_unit_eq_dist3 h hG O.T (mem_closureAbs (atTop_one_sumMem_zero_one_upperEnd_smulMul h hG hu.atTop2 0)) (fn228.mem_closureAbs2 memOneZeroOneUpperEnd)).2.2] at h₃
    have h₄ := dist_pow_eq_pow_add Φ (zero3 W (fn109 η l) u)
    exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

end CoreLib.ModP.NSFn2
