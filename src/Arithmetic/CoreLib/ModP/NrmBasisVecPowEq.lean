module

public import Arithmetic.CoreLib.ModP.SmulOfRVEq
public import Arithmetic.CoreLib.ModP.BigSumAddOneEqGt

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSFintypeDecidableEq
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime]

section FinSystemZeroFbarMassTotalOf
theorem linearIndependent_zMod2 {d d' : Vec p} {φ : Covec p} (hd : d ≠ 0) (h : φ d = 0) (h' : φ d' ≠ 0) :
    LinearIndependent (ZMod p) ![d, d'] := LinearIndependent.pair_iff.2 fun s t e => by
  have ht : t = 0 := by simpa [h, h'] using congrArg φ e
  exact ⟨by simpa [ht, hd] using e, ht⟩
theorem isFinCovec_lapply (a : ℕ) : IsFinCovec p (Finsupp.lapply a) :=
  ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single a 1),
    (eventually_ne_atTop a).mono fun n hn => by simp [e, hn.symm]⟩

variable {M : FinSystem.{0} (Fbar p)} (B : FinSystemZeroFbarMassTotalOf p M) {γ γ' δ : ℝ → ℝ≥0} (hγ : AdmissibleWt p γ) (hγ' : AdmissibleWt p γ')
  {d d' : Vec p} {φ φ' : Covec p} (hφ : IsFinCovec p φ) (hφ' : IsFinCovec p φ')
include hγ hγ' hφ hφ'
theorem elimEqGtInlElim (h₁ : φ d ≠ 0) (h₂ : φ' d' ≠ 0) (h₃ : φ' d = 0) {k k' : M.F} (hk : B.IsFinCovecImpNe k)
    (hk' : B.IsFinCovecImpNe k') :
    (k ⊞₂ B.F γ d) ⊞₂ (k' ⊞₂ B.F γ' d') = (k ⊞₂ k') ⊞₂ (B.F γ d ⊞₂ B.F γ' d') := by
  have hd : d ≠ 0 := fun e => h₁ (by simp [e])
  have o₁ := B.opposite2 hγ hφ h₁
  have o₂ := B.opposite2 hγ' hφ' h₂
  have p₁ : ∀ k, B.IsFinCovecImpNe k → MetricCone.Struct39 (B.F γ d) (B.H γ φ) k := fun k hk =>
    (o₁.eq_pred_iff k).1 ((hk.field44 hγ).2.2 d φ hφ h₁)
  have p₂ : ∀ k, B.IsFinCovecImpNe k → MetricCone.Struct39 (B.F γ' d') (B.H γ' φ') k := fun k hk =>
    (o₂.eq_pred_iff k).1 ((hk.field44 hγ').2.2 d' φ' hφ' h₂)
  have p₃ : MetricCone.Struct39 (B.F γ' d') (B.H γ' φ') (B.F γ d) := by
    rw [MetricCone.Struct39, B.inner__eq_zero13 hγ hγ' (linearIndependent_zMod2 hd h₃ h₂), B.inner__eq_zero17 hγ hγ' hφ' hd h₃, add_zero]
  rw [← MetricCone.Struct39.eq520 o₂ (MetricCone.Struct39.box o₂ (p₂ k hk) p₃) (p₂ k' hk'), eq70 _ k',
    ← MetricCone.Struct39.eq520 o₁ (p₁ k' hk') (p₁ k hk), eq70 k' k,
    MetricCone.Struct39.eq520 o₂ (p₂ _ (B.coneClosed_abs_isFin.cone.box _ hk _ hk')) p₃]
theorem integral_mul_le_inner_ (hδ : AdmissibleWt p δ) (le : δ ≤ γ) (le' : δ ≤ γ') (h₁ : φ d = 1) (h₂ : φ d' = 0) (h₃ : φ' d = 0)
    (h₄ : φ' d' = 1) : ∫ μ, (δ μ * δ μ : ℝ) ∂B.m ≤ inner_ (B.F δ d) (B.F γ d' ⊞₂ B.F γ' (d + d')) := by
  have hd : d ≠ 0 := fun e => by simp [e] at h₁
  have hd' : d' ≠ 0 := fun e => by simp [e] at h₄
  have hs : d + d' ≠ 0 := fun e => by simpa [h₁, h₂] using congrArg φ e
  have li := linearIndependent_zMod2 hd h₃ (h₄.trans_ne one_ne_zero)
  have x2 := linearIndependent_zMod2 (d' := d + d') hd h₃ (by simp [h₃, h₄])
  have hψ : IsFinCovec p (φ' - φ) := ⟨fun e => by simpa [h₂, h₄] using LinearMap.congr_fun e d',
    (hφ.2.and hφ'.2).mono fun n hn => by simp [hn.1, hn.2]⟩
  obtain ⟨𝒦, flat, mem, -⟩ := B.aux379 ![d', d + d'] ![φ' - φ, φ] (Fin.forall_fin_two.2 ⟨hψ, hφ⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄])
  have h6 := hγ.aux36 hδ.1
  have x3 := hγ'.aux36 hδ.1
  have split : B.F γ d' ⊞₂ B.F γ' (d + d') =
      (B.F δ d ⊞₂ B.F δ d') ⊞₂ (B.F (γ - δ) d' ⊞₂ B.F (γ' - δ) (d + d')) := by
    rw [← B.zeroAddOneEqZero hδ li, eq70 _ (B.F δ d')]
    conv_lhs => rw [← add_tsub_cancel_of_le le, ← add_tsub_cancel_of_le le', B.add_eq15 hδ h6 hd', B.add_eq15 hδ x3 hs]
    exact eq368 flat (mem _ 0 hδ).1 (mem _ 0 h6).1 (mem _ 1 hδ).1 (mem _ 1 x3).1
  have i₁ := inner__add_inner__inner_ (B.F δ d) (B.F δ d ⊞₂ B.F δ d') (B.F (γ - δ) d' ⊞₂ B.F (γ' - δ) (d + d'))
  have i₂ := inner__add_inner__inner_ (B.F δ d) (B.F δ d) (B.F δ d')
  have i₃ := inner__add_inner__inner_ (B.F δ d) (B.F (γ - δ) d') (B.F (γ' - δ) (d + d'))
  rw [B.inner__eq3 hδ hδ hd, B.inner__eq_zero13 hδ hδ li] at i₂
  rw [B.inner__eq_zero13 hδ h6 li, B.inner__eq_zero13 hδ x3 x2] at i₃
  rw [split]
  linarith
end FinSystemZeroFbarMassTotalOf

variable {W : ModPSystem p} {j : ℕ}
theorem mapRange_basisVec_vecPow_eq_single_one (m : ℕ) : mapRangePDigitZero (basisVec m : VecPow p j) = Finsupp.single m 1 := by
  rw [mapRangePDigitZero, Finsupp.mapRange_single, pDigit_zero_one_zMod]
theorem mapRange_add_eq_mapRange_add_mapRange (a b : VecPow p j) : mapRangePDigitZero (a + b) = mapRangePDigitZero a + mapRangePDigitZero b := Finsupp.mapRange_add pDigit_zero_add_eq a b
theorem mapRange_basisVec_vecPow_ne_zero (m : ℕ) : mapRangePDigitZero (basisVec m : VecPow p j) ≠ 0 := by simp [mapRange_basisVec_vecPow_eq_single_one]
theorem fintypeDecidable_eq_gt_linForm : FintypeDecidableEqIsUniform fun m => linFormEvensAbbrev (basisVec m : VecPow p j) := fun _ _ _ i => isUniform_eq_gt_linForm_absEq 1 i
theorem absEq_zero_eq_basisVec_zero_add_basisVec {m : ℕ} (hm : m ≠ 0) : ∃ g : fn85 p j, absEqGt g 0 = basisVec 0 + basisVec m ∧ absEqGt g m = basisVec m := by
  obtain ⟨g, hg⟩ := eq339 (p := p) (n := j) ![basisVec m, basisVec 0 + basisVec m] (by
    convert linearIndependent_zMod2 (p := p) (d := Finsupp.single m (1 : ZMod p))
      (d' := Finsupp.single 0 (1 : ZMod p) + Finsupp.single m (1 : ZMod p)) (φ := Finsupp.lapply 0)
      (by simp) (by simp [hm.symm]) (by simp [hm.symm]) using 1
    funext i
    fin_cases i <;> simp [mapRange_add_eq_mapRange_add_mapRange, mapRange_basisVec_vecPow_eq_single_one]) ⟨![m, 0], by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [hm, hm.symm]⟩
  exact ⟨g, hg 1, hg 0⟩
theorem evens_single_add_single_eq (g : fn85 p j) {a b : ℕ} (hab : a ≠ b) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    fn151 W evens g (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)) =
      s • ofRV W (linFormEvensAbbrev (absEqGt g a)) ⊞₂ t • ofRV W (linFormEvensAbbrev (absEqGt g b)) := by
  have level : ∀ (n n' : W.M.F) (c : ℝ≥0), fn162 n n' c = c • n := fun n n' c => by
    simp [fn162, Real.toNNReal_of_nonpos (neg_nonpos.2 c.coe_nonneg)]
  have supp : (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)).support = {a, b} := by
    ext i
    by_cases h : i = a <;> by_cases h' : i = b <;> simp_all [Finsupp.single_apply, eq_comm]
  rw [fn151, supp, bigSum_eq2 hab, (coordIdx_evens_linForm_absEq g a).top, (coordIdx_evens_linForm_absEq g b).top]
  simp [hab, hab.symm, level]

variable [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} {G : OmegaImpZMod W j} {O : FinSystemVecNe D η l G} (h : Struct39 p η l)
  (hG : And3 D η l j G) {c ϱ : ℝ≥0} {β : ℝ → ℝ≥0} {x : OmegaImpZMod W (j + 1)} (hx : O.Lift ϱ β x) {m : ℕ} (hm : m ≠ 0)
omit [W.IsDense] in
theorem zMod_pow_add_one_of_eqv_omega (c : ℝ≥0) : Eqv fun E : Omega → ZMod (p ^ (j + 1)) => c • ofRV W E := fun g E hE => by
  rw [smul_comm, smul_ofRV_eq_ofRV g hE.1]
include h hG
theorem atTop_single_ofRV_linForm (g : fn85 p j) (i : ℕ) (c : ℝ≥0) : AtTopAndInner_ G g (Finsupp.single i c) (c • ofRV W (linFormEvensAbbrev (absEqGt g i))) :=
  atTop_single_linForm_absEq h hG g i (zMod_pow_add_one_of_eqv_omega c) (ofRV_omega_imp_ofRV.smul c) fun L hL => by
    rw [inner__smul_eq_mul_inner_, (hG.bigSum_eq_gt_lt h j.le_succ).2.2.2.2.1 L hL]
include hx hm
theorem atTop_one_single_add (hc : c ≠ 0) (le : c ≤ ϱ) :
    AtTopAndInner_ G 1 (Finsupp.single m (ϱ : ℝ) + Finsupp.single 0 (c : ℝ)) (smulOfRVEq c x (linFormEvensAbbrev (basisVec 0)) (linFormEvensAbbrev (basisVec m))) := by
  obtain ⟨g, g₀, g₁⟩ := absEq_zero_eq_basisVec_zero_add_basisVec (p := p) (j := j) hm
  have h6 : ϱ ≠ 0 := (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
  have := AtTopAndInner_.box h hG (hx.atTop2 h hG g m) (atTop_single_ofRV_linForm h hG g 0 c)
  rw [g₀, g₁, linFormEvensAbbrev, linFormEvensAbbrev, linForm_add_eq_linForm_add_linForm] at this
  refine AtTopAndInner_.congr h hG this ?_
  rw [evens_single_add_single_eq g hm h6 hc, evens_single_add_single_eq 1 hm h6 hc, g₀, g₁, linFormEvensAbbrev, linFormEvensAbbrev, linForm_add_eq_linForm_add_linForm, eq70, eq70 (ϱ • _)]
  exact Le.eq_gt_smul_ofRV (zMod_pow_add_one_of_eqv_omega c) (ofRV_omega_imp_ofRV.smul c) le _ _ (fintypeDecidable_eq_gt_linForm.paired hm.symm)

theorem smulOf_linForm_basisVec_zero (le : c ≤ ϱ) : O.eq53 (smulOfRVEq c x (linFormEvensAbbrev (basisVec 0)) (linFormEvensAbbrev (basisVec m))) =
    ((ϱ • O.G' (basisVec m) ⊞₂ c • O.G' (basisVec 0)) ⊞₂ (O.Z.F β (Finsupp.single m 1) ⊞₂
      O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))) ⊞₂
        O.eq53 (c • divZCompDef D η l j (linFormEvensAbbrev (basisVec 0 + basisVec m))) := by
  obtain ⟨g, g₀, g₁⟩ := absEq_zero_eq_basisVec_zero_add_basisVec (p := p) (j := j) hm
  have pair := fintypeDecidable_eq_gt_linForm (p := p) (j := j).paired hm.symm
  have i1 : IsUniform (ModP.paired (linFormEvensAbbrev (basisVec m : VecPow p j)) (linFormEvensAbbrev (basisVec 0 + basisVec m : VecPow p j))) := by
    rw [linFormEvensAbbrev, linFormEvensAbbrev, linForm_add_eq_linForm_add_linForm]
    exact isUniform_paired_eq_gt_add pair
  have hS := isUniform18 i1
  have inclOf : mapRangePDigitZero (basisVec 0 + basisVec m : VecPow p j) = Finsupp.single 0 1 + Finsupp.single m 1 := by
    rw [mapRange_add_eq_mapRange_add_mapRange, mapRange_basisVec_vecPow_eq_single_one, mapRange_basisVec_vecPow_eq_single_one]
  have h6 : mapRangePDigitZero (basisVec 0 + basisVec m : VecPow p j) ≠ 0 := fun e => by simpa [inclOf, hm.symm] using DFunLike.congr_fun e 0
  have eqGtInlLemmaImp := (O.lift_one_ofRVP h hG).smul h hG c
  have h8 := fun c => (O.lift_one_zero_add h hG).smul h hG c
  simp only [mul_one] at eqGtInlLemmaImp h8
  have split : smulOfRVEq c x (linFormEvensAbbrev (basisVec 0)) (linFormEvensAbbrev (basisVec m)) = (x (linFormEvensAbbrev (basisVec m)) ⊞₂ c • ofRVPDigitZero G (linFormEvensAbbrev (basisVec 0 + basisVec m))) ⊞₂
      c • divZCompDef D η l j (linFormEvensAbbrev (basisVec 0 + basisVec m)) := by
    rw [← (dist_eq_dist_and_eq (indep12 i1) (hx.eqvIsEqvIsEqvIs.inPolar _ (isUniform19 i1)) (hx.eqvIsEqvIsEqvIs.eqv.dependsOnRV (isUniform19 i1))
      (eqGtInlLemmaImp.eqvIsEqvIsEqvIs.eqv.dependsOnRV hS) ((zeroZero_abs_dependsOnRV_and _).1.smul c _ ((hG.eqvIs_divZ2 h).eqv.dependsOnRV hS))).2, ← smul_eq_smul, hG.ofRVP_divZ_eq_ofRV h hS,
      linFormEvensAbbrev, linFormEvensAbbrev, linFormEvensAbbrev, linForm_add_eq_linForm_add_linForm]
    rfl
  have u₁ := hx.atTop2 h hG g m
  have powMulAddPowAdd := eqGtInlLemmaImp.atTop2 h hG g 0
  have u₃ := atTop_single_ofRV_linForm h hG g 0 c
  have v₁ := (h8 ϱ).atTop2 h hG g m
  have v₂ := (h8 c).atTop2 h hG g 0
  have w₁ := (h8 ϱ).atTop2 h hG 1 m
  have w₂ := (h8 c).atTop2 h hG 1 0
  have C0 := (opposite_divZ_linForm_absEq h hG g 0).2
  rw [g₀] at powMulAddPowAdd u₃ v₂ C0
  rw [g₁] at u₁ v₁
  have add : ∀ᶠ d in atTop, inner_ (one8 G d) ((x (linFormEvensAbbrev (basisVec m)) ⊞₂ c • ofRVPDigitZero G (linFormEvensAbbrev (basisVec 0 + basisVec m))) ⊞₂
      c • divZCompDef D η l j (linFormEvensAbbrev (basisVec 0 + basisVec m))) = inner_ (one8 G d) (x (linFormEvensAbbrev (basisVec m)) ⊞₂ c • ofRVPDigitZero G (linFormEvensAbbrev (basisVec 0 + basisVec m))) +
        inner_ (one8 G d) (c • divZCompDef D η l j (linFormEvensAbbrev (basisVec 0 + basisVec m))) := by
    filter_upwards [AtTopAndInner_.box h hG u₁ powMulAddPowAdd, AtTopAndInner_.box h hG u₁ u₃, C0] with d e₁ e₂ e₃
    have e₃ := (e₃ ⊥ bot_le).1
    rw [one_bot_eq_one h hG] at e₃
    rw [← split, e₁.2, inner__smul_eq_mul_inner_2, e₃, mul_zero, add_zero, ← e₂.2, linFormEvensAbbrev, linFormEvensAbbrev, linFormEvensAbbrev, linForm_add_eq_linForm_add_linForm]
    rfl
  have h9 : ϱ • O.G' (basisVec m) ⊞₂ c • O.G' (basisVec 0 + basisVec m) = ϱ • O.G' (basisVec m) ⊞₂ c • O.G' (basisVec 0) := by
    have e := (h8 c).mono h hG (h8 ϱ) le (fun _ _ => by simp) _ _ pair
    rw [← linForm_add_eq_linForm_add_linForm, eq70, eq70 (c • _)] at e
    simp only [← O.T.smul_eq_smul30]
    rw [← (dist_unit_eq_dist3 h hG O.T (subset_closure ⟨_, v₁⟩) (subset_closure ⟨_, v₂⟩)).2.1, e]
    exact (dist_unit_eq_dist3 h hG O.T (subset_closure ⟨_, w₁⟩) (subset_closure ⟨_, w₂⟩)).2.1
  have aux25 : ∀ (c : ℝ≥0) (a : VecPow p j), mapRangePDigitZero a ≠ 0 → O.Z.IsFinCovecImpNe (c • O.G' a) := fun c a ha =>
    O.Z.coneClosed_abs_isFin.cone.smul c _ (O.isFin3 h hG ha)
  have const : c • (1 : ℝ → ℝ≥0) = fun _ => c := funext fun _ => mul_one c
  rw [split, FinSystemVecNe.eq53, (O.T.dist_unit_eq_dist_and_unit_eq add).2, (dist_unit_eq_dist3 h hG O.T (subset_closure ⟨_, u₁⟩) (subset_closure ⟨_, powMulAddPowAdd⟩)).2.1,
    ← FinSystemVecNe.eq53, ← FinSystemVecNe.eq53, hx.linForm_eq_smul_mapRange h hG (mapRange_basisVec_vecPow_ne_zero m), eqGtInlLemmaImp.linForm_eq_smul_mapRange h hG h6, inclOf, mapRange_basisVec_vecPow_eq_single_one, const,
    elimEqGtInlElim O.Z hx.field44 (AdmissibleWt.const c) (isFinCovec_lapply m) (isFinCovec_lapply 0) (by simp) (by simp [hm.symm])
      (by simp [hm.symm]) (aux25 _ _ (mapRange_basisVec_vecPow_ne_zero m)) (aux25 _ _ h6), h9]

omit hx hm in
theorem nrm_basisVec_pow_eq (m : ℕ) : nrm (O.G' (basisVec m)) ^ 2 = j * logRatio η := by
  rw [FinSystemVecNe.G', FinSystemVecNe.eq53, FinSystem.FintypeSubImp.unit2, (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ _ 0).2]
  exact hG.nrm_pow_eq h ((isUniform_linForm2 (mapRange_basisVec_vecPow_ne_zero m)).comp (cardDiv_truncMod_zMod_pow j.le_succ))

theorem one19 (le : c ≤ ϱ) : c * c * (j * logRatio η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m ≤
    inner_ (O.eq53 (smulOfRVEq c x (linFormEvensAbbrev (basisVec 0)) (linFormEvensAbbrev (basisVec m))))
      (c • O.G' (basisVec 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) := by
  have hδ : AdmissibleWt p ((fun _ => c) ⊓ β) := (AdmissibleWt.const c).min hx.field44.1
  have pair := fintypeDecidable_eq_gt_linForm (p := p) (j := j).paired hm.symm
  have i1 : IsUniform (ModP.paired (linFormEvensAbbrev (basisVec 0 : VecPow p j)) (linFormEvensAbbrev (basisVec 0 + basisVec m : VecPow p j))) := by
    rw [linFormEvensAbbrev, linFormEvensAbbrev, linForm_add_eq_linForm_add_linForm]
    exact isUniform_paired_eq_gt_add2 pair
  have x2 := (O.lift_one_zero_add h hG).eqvIsEqvIsEqvIs
  have d4 : DependsOnRV (linFormEvensAbbrev (basisVec 0 + basisVec m : VecPow p j)) (c • divZCompDef D η l j (linFormEvensAbbrev (basisVec 0 + basisVec m))) :=
    (zeroZero_abs_dependsOnRV_and _).1.smul c _ ((hG.eqvIs_divZ2 h).eqv.dependsOnRV (isUniform18 i1))
  have k₀ := O.isFin3 h hG (mapRange_basisVec_vecPow_ne_zero 0)
  have k₁ := O.isFin3 h hG (mapRange_basisVec_vecPow_ne_zero m)
  have cone := O.Z.coneClosed_abs_isFin.cone
  have ne : ∀ m, (Finsupp.single m 1 : Vec p) ≠ 0 := fun m => by simp
  have ne' : (Finsupp.single 0 1 + Finsupp.single m 1 : Vec p) ≠ 0 := fun e => by
    simpa [hm.symm] using DFunLike.congr_fun e 0
  have a₁ : 0 ≤ inner_ (O.G' (basisVec 0)) (O.G' (basisVec m)) :=
    (inner__eq_zero8 (indep12 pair) (x2.inPolar _ (isUniform19 pair)) (x2.eqv.dependsOnRV (isUniform19 pair))
      (x2.eqv.dependsOnRV (isUniform18 pair))).ge.trans (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ _ _).1
  have a₂ : 0 ≤ inner_ (O.G' (basisVec 0)) (O.eq53 (c • divZCompDef D η l j (linFormEvensAbbrev (basisVec 0 + basisVec m)))) :=
    (inner__eq_zero8 (indep12 i1) (x2.inPolar _ (isUniform19 i1)) (x2.eqv.dependsOnRV (isUniform19 i1)) d4).ge.trans
      (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ _ _).1
  have a₃ := inner__add_inner__inner_ (O.G' (basisVec 0)) (ϱ • O.G' (basisVec m)) (c • O.G' (basisVec 0))
  have a₄ := inner__add_inner__inner_ (O.G' (basisVec 0)) (O.Z.F β (Finsupp.single m 1))
    (O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))
  rw [inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, inner__eq_nrm_pow2, nrm_basisVec_pow_eq h hG] at a₃
  rw [(k₀.field44 hx.field44).1 _ (ne m), (k₀.field44 (AdmissibleWt.const c)).1 _ ne'] at a₄
  have b₁ := (FinSystemZeroFbarMassTotalOf.IsFinCovecImpNe.field44 (cone.box _ (cone.smul ϱ _ k₁) _ (cone.smul c _ k₀)) hδ).1 _ (ne 0)
  have b₂ := integral_mul_le_inner_ O.Z hx.field44 (AdmissibleWt.const c) (isFinCovec_lapply 0) (isFinCovec_lapply m) hδ inf_le_right inf_le_left
    (d := Finsupp.single 0 1) (d' := Finsupp.single m 1) (by simp) (by simp [hm.symm]) (by simp [hm]) (by simp)
  have b₃ := O.aux9 h hG hδ (d4.mono (Z' := coordsOn (rangeImageEq _ evens _)) fun _ _ e =>
    dependsOn_linForm_rangeImage_set evens (Finset.subset_range_sup_succ _) fun n hn => congrFun e ⟨n, hn⟩) (ne 0)
  have three : ∀ z k b w : O.T.N.F, inner_ z k + inner_ z b + inner_ z w ≤ inner_ z ((k ⊞₂ b) ⊞₂ w) := fun z k b w =>
    (add_le_add (inner__add_inner__inner_ z k b) le_rfl).trans (inner__add_inner__inner_ z _ w)
  rw [smulOf_linForm_basisVec_zero h hG hx hm le]
  refine le_trans ?_ (inner__add_inner__inner_ _ _ _)
  rw [inner__smul_eq_mul_inner_2, inner__eq_inner_ _ (O.G' _), inner__eq_inner_ _ (O.Z.F _ _)]
  refine add_le_add ?_ (le_trans ?_ (three _ _ _ _))
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (three _ _ _ _)) c.2
    linarith [mul_nonneg ϱ.coe_nonneg a₁]
  · rw [inner__eq_inner_] at b₁
    linarith

end CoreLib.ModP.NSFintypeDecidableEq
