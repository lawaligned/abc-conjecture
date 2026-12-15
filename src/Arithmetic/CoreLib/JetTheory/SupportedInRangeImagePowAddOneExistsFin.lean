module
public import Arithmetic.CoreLib.JetTheory.InnerExistsFinEqIntegralMulMulLogbRelBot
public import Arithmetic.CoreLib.ModP.PredOneFirstBigSumAdd
public import Arithmetic.CoreLib.ModP.FactorsThruCoordsOn
import Arithmetic.CoreLib.ModP.LinFormAbsEqTheorem

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace CoreLib.JetTheory.NSAux29
open MetricCone ModP NSExistsSetZero
variable {p m : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W} {γ : ℝ → ℝ≥0} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {d : ℕ}
  {N C C' : Struct50 p m}

theorem low_eq_one_fin_eq_gt_add (d : ℕ) : low p m d = fn264 (1 : fn85 p m) fun _ : Fin d => m + 1 := by
  ext a
  rw [one_symm_eq_zero fun _ => le_rfl, low, Finsupp.mem_supported']
  simp only [Nat.sub_self, pow_zero, one_dvd, implies_true, true_and, Set.mem_Iio, not_lt]
  rfl

theorem low_le_low {d d' : ℕ} (h : d ≤ d') : low p m d ≤ low p m d' :=
  Finsupp.supported_mono (Set.Iio_subset_Iio h)

theorem disjoint_low_span_basisVec (d : ℕ) : Disjoint (low p m d) (.span _ {basisVec d}) :=
  (isCompl_low_field_one2 d).disjoint.mono_right (Submodule.span_mono (by rintro _ rfl; exact ⟨d, Set.self_mem_Ici, rfl⟩))

theorem low_add_one_eq (h : basisVec d ∈ C) : C ⊓ low p m (d + 1) = .span _ {basisVec d} ⊔ C ⊓ low p m d := by
  have e : low p m (d + 1) = .span _ {basisVec d} ⊔ low p m d := by
    rw [low, low, show Set.Iio (d + 1) = {d} ∪ Set.Iio d by ext; simp, Finsupp.supported_union,
      Finsupp.supported_eq_span_single _ {d}, Set.image_singleton]
  rw [e, inf_comm, sup_inf_assoc_of_le _ ((Submodule.span_singleton_le_iff_mem _ _).2 h), inf_comm]

theorem low_eq_low (h : ∀ l, d ≤ l → basisVec l ∈ C) (h' : ∀ l, d ≤ l → basisVec l ∈ C') :
    (C ⊔ C') ⊓ low p m d = C ⊓ low p m d ⊔ C' ⊓ low p m d := by
  have e : C ⊔ C' = (C ⊓ low p m d ⊔ C' ⊓ low p m d) ⊔ field35 1 d := by
    rw [sup_sup_distrib_right, ← eq_low_field_one h, ← eq_low_field_one h']
  rw [e, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right), (isCompl_low_field_one2 d).symm.inf_eq_bot, sup_bot_eq]

theorem logbRel_eq_logbRel_bot_sub_logbRel_bot (h : N.FG) (C : Struct50 p m) : logbRelIndexToAddSubgroup N C = logbRelIndexToAddSubgroup N ⊥ - logbRelIndexToAddSubgroup (N ⊓ C) ⊥ := by
  rw [logbRel_eq_logbRel_add bot_le (inf_le_left : N ⊓ C ≤ N) (.inl h), logbRel_eq_logbRel2, add_sub_cancel_right]

theorem logbRel_top_eq_logbRel (h : ∀ l, d ≤ l → basisVec l ∈ C) : logbRelIndexToAddSubgroup ⊤ C = logbRelIndexToAddSubgroup (low p m d) ⊥ - logbRelIndexToAddSubgroup (C ⊓ low p m d) ⊥ := by
  have top : low p m d ⊔ C = ⊤ :=
    top_le_iff.1 ((isCompl_low_field_one2 d).sup_eq_top.ge.trans (sup_le_sup_left (le_sup_right.trans (eq_low_field_one h).ge) _))
  rw [← top, logbRel_eq_logbRel, logbRel_eq_logbRel_bot_sub_logbRel_bot (low2 d), inf_comm]

theorem integralMul_add_integralMul_lam (hγ : AdmissibleWtAndNot_mem p γ) (le : ∀ μ, γ μ ≤ lam) :
    integralMulRestrictIco p γ γ + integralMulRestrictIco p γ (lam • iooDivIndicatorOne p - γ) = lam * integralRestrictIcoDef p γ := by
  rw [← integralMul_add_eq_integralMul hγ.1 ((admissibleWt_iooDiv.smul lam).aux36 hγ.1.1).1 hγ.1, integralMulRestrictIco, integralRestrictIcoDef, ← MeasureTheory.integral_const_mul]
  refine congrArg _ (funext fun μ => ?_)
  by_cases hμ : μ ∈ iooDivDef p
  · simp [iooDivIndicatorOne, hμ, add_tsub_cancel_of_le (le μ), mul_comm]
  · simp [hγ.2 μ hμ]

theorem isUniform_linForm_basisVec_vecPow (l : ℕ) : IsUniform (linFormDefOneDef ι (basisVec l : VecPow p m)) := isUniform_linForm_absEq ι 1 l

theorem locAnd_eq_gt_linForm (s : Finset ℕ) : LocAndPrOf fun l : s => linFormDefOneDef ι (basisVec l : VecPow p m) :=
  (isUniform_eq_gt_iff.1 (NSEqvIsFlat.isUniform_eq_gt_linForm4 ι (1 : fn85 p m) s)).2

theorem dependsOnRV_coordsOn_rangeImage_pow {l : ℕ} (h : l < d) {y : W.M.F} (hy : DependsOnRV (linFormDefOneDef ι (basisVec l : VecPow p m)) y) :
    DependsOnRV (coordsOn (rangeImageEq (p ^ (m + 1)) ι d)) y :=
  hy.mono (factorsThru_coordsOn (dependsOn_linForm_rangeImage_set ι (Finsupp.support_single_subset.trans (by simpa using h))))

theorem rangeImage_add_one_eq (q d : ℕ) : rangeImageEq q ι (d + 1) = rangeImageEq q ι d ∪ imageEqGtCoordIdxTheorem q ι {d} := by
  rw [rangeImageEq, rangeImageEq, ← Finset.image_union, Finset.range_add_one, Finset.insert_eq, Finset.union_comm]

theorem disjoint_rangeImage_imageEq (q d : ℕ) : Disjoint (rangeImageEq q ι d) (imageEqGtCoordIdxTheorem q ι {d}) := disjoint_imageEq (by simp)

theorem indep_linForm_basisVec_vecPow (d : ℕ) : Indep (linFormDefOneDef ι (basisVec d : VecPow p m)) (coordsOn (rangeImageEq (p ^ (m + 1)) ι d)) :=
  indep11 (dependsOn_linForm_imageEq_set ι (s := {d}) Finsupp.support_single_subset) (dependsOn_coordsOn_set_coordIdx _)
    (disjoint_rangeImage_imageEq _ d).symm

theorem ofRV_linForm_basisVec_vecPow (d : ℕ) : ofRV W (linFormDefOneDef ι (basisVec d : VecPow p m)) = ofRV W (coordsOn (imageEqGtCoordIdxTheorem (p ^ (m + 1)) ι {d})) := by
  rw [ofRV_coordsOn_imageEq_eq, NSExistsSetZero.bigSum_eq4, linFormDefOneDef, linForm_single_one_eq, ← (oneEq_coordIdx_coordOf (le202 p m) _).top, oneEq_top_eq_ofRV]

variable [W.IsDense]

theorem smul_leSub_eq_smul {I : Finset CoordIdx} {x y : W.M.F} (hx : SupportedIn I x) (hy : SupportedIn I y) (c : ℝ≥0) :
    x ⊞₂ (y ⊞₂ c • leSubTopDef W I) = x ⊞₂ y ⊞₂ c • leSubTopDef W I :=
  (MetricCone.Struct39.eq520 (smul_zero2 (eq_zero108 I) c) ((struct_leSub_ofRV_coordsOn hx).smul8 c) ((struct_leSub_ofRV_coordsOn hy).smul8 c)).symm

theorem inPolar_bigSum_range_and {x : ℕ → W.M.F} (hx : ∀ l, InPolar (x l) ∧ DependsOnRV (linFormDefOneDef ι (basisVec l : VecPow p m)) (x l)) (d : ℕ) :
    InPolar (bigSum (Finset.range d) x) ∧ DependsOnRV (coordsOn (rangeImageEq (p ^ (m + 1)) ι d)) (bigSum (Finset.range d) x) :=
  ⟨(inPolar_bigSum_and_inner_ (Z := fun l => linFormDefOneDef ι (basisVec l : VecPow p m)) (locAnd_eq_gt_linForm _) fun l _ => inPolar_zero2 (hx l).1 (hx l).2).1,
    (zeroZero_abs_dependsOnRV_and _).1.bigSum fun l hl => dependsOnRV_coordsOn_rangeImage_pow (Finset.mem_range.1 hl) (hx l).2⟩

variable (S : ImpImp4 D) (hγ : AdmissibleWtAndNot_mem p γ)
include hγ

theorem dependsOnRV_coordsOn_rangeImage_pow_add_one (h : N ≤ low p m d) : DependsOnRV (coordsOn (rangeImageEq (p ^ (m + 1)) ι d)) (S.existsFinImpLeAdd γ ι N) :=
  (S.inPolar_existsFin_and_dependsOnRV hγ (aux372 (low2 d) h)).2.1.mono (factorsThru_coordsOn (dependsOn_oneDef_rangeImage_pow h))

theorem supportedIn_rangeImage_pow_add_one_existsFin (h : N ≤ low p m d) : SupportedIn (rangeImageEq (p ^ (m + 1)) ι d) (S.existsFinImpLeAdd γ ι N) :=
  (dependsOnRV_coordsOn_rangeImage_pow_add_one S hγ h).supportedIn5 (dependsOn_coordsOn_set_coordIdx _)

theorem cone_existsLe {n : ℕ} {E : Omega → ZMod (p ^ n)} (hE : IsUniform E) : InPolar (S.G γ n n E) ∧ DependsOnRV E (S.G γ n n E) :=
  ⟨(S.eqvIs3 hγ le_rfl).inPolar E hE, (S.eqvIs3 hγ le_rfl).eqv.dependsOnRV hE⟩

theorem aux261 {n : ℕ} {E : Omega → ZMod (p ^ n)} (hE : IsUniform E) (lam : ℝ≥0) :
    InPolar (S.co γ lam n E) ∧ DependsOnRV E (S.co γ lam n E) :=
  ⟨(S.eqvIs7 hγ lam n).inPolar E hE, (S.eqvIs7 hγ lam n).eqv.dependsOnRV hE⟩

theorem inPolar_lam (le : ∀ μ, γ μ ≤ lam) {n : ℕ} {E : Omega → ZMod (p ^ n)} (hE : IsUniform E) :
    InPolarBoxInPolar E (S.G γ n n E) (S.co γ lam n E) :=
  ⟨(cone_existsLe S hγ hE).1, (aux261 S hγ hE lam).1, S.lam_eq_lam_smul hγ le hE ▸ (inPolar_ofRV3 hE.1).smul lam, (cone_existsLe S hγ hE).2,
    (aux261 S hγ hE lam).2⟩

theorem existsFin_low_eq_bigSum (d : ℕ) : S.existsFinImpLeAdd γ ι (low p m d) =
    bigSum (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (linFormDefOneDef ι (basisVec l : VecPow p m)) := by
  have flat : ExistsSetZeroMem (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (linFormDefOneDef ι (basisVec l : VecPow p m)) :=
    existsSet (Z := fun l => linFormDefOneDef ι (basisVec l : VecPow p m)) (locAnd_eq_gt_linForm _) fun l _ => cone_existsLe S hγ (isUniform_linForm_basisVec_vecPow l)
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ] at flat ⊢
  rw [flat.map, low_eq_one_fin_eq_gt_add, S.existsFin_eq_bigSum hγ fun _ => le_rfl]
  rfl

theorem existsFin_span_basisVec_eq (h : N ≤ low p m d) :
    S.existsFinImpLeAdd γ ι (.span _ {basisVec d} ⊔ N) = S.G γ (m + 1) (m + 1) (linFormDefOneDef ι (basisVec d : VecPow p m)) ⊞₂ S.existsFinImpLeAdd γ ι N := by
  rw [← S.existsFin_addMul_eq_add hγ (show ExistsAbsEqZero (basisVec d : VecPow p m) from existsAbs_absEq 1 d) le_rfl, addMul_add_one_eq,
    S.existsFin_eq_existsFin hγ (Submodule.fg_span_singleton _) (aux372 (low2 d) h),
    ((disjoint_low_span_basisVec d).symm.mono_right h).eq_bot, S.existsFin_bot_struct_eq hγ, zero_eq]

theorem existsFin_low_bigSum_range (le : ∀ μ, γ μ ≤ lam) (d : ℕ) :
    S.existsFinImpLeAdd γ ι (low p m d) ⊞₂ bigSum (Finset.range d) (fun l => S.co γ lam (m + 1) (linFormDefOneDef ι (basisVec l : VecPow p m))) =
      lam • ofRV W (coordsOn (rangeImageEq (p ^ (m + 1)) ι d)) := by
  rw [existsFin_low_eq_bigSum S hγ, ofRV_coordsOn_rangeImage_pow ι (aux437 d : carrierEqAbsAtTopSingle.Within (1 : fn85 p m) d), smul_bigSum_eq_bigSum_eq_gt_smul,
    (inPolar_bigSum_and_inner_ (Z := fun l => linFormDefOneDef ι (basisVec l : VecPow p m)) (locAnd_eq_gt_linForm _) fun l _ => inPolar_lam S hγ le (isUniform_linForm_basisVec_vecPow l)).2.2]
  exact NSExistsSetZero.bigSum_eq_bigSum4 fun l _ => S.lam_eq_lam_smul hγ le (isUniform_linForm_basisVec_vecPow l)

theorem integralMul_lam_smul_iooDiv (h : N ≤ low p m d) : integralMulRestrictIco p γ (lam • iooDivIndicatorOne p - γ) * logbRelIndexToAddSubgroup N ⊥ ≤
    inner_ (S.existsFinImpLeAdd γ ι N) (bigSum (Finset.range d) fun l => S.co γ lam (m + 1) (linFormDefOneDef ι (basisVec l : VecPow p m))) := by
  have hγ' : AdmissibleWtAndNot_mem p (lam • iooDivIndicatorOne p - γ) := (admissibleWt_iooDiv.smul lam).aux36 hγ.1.1
  have eval₂_coeff_add_one_mem_mul_pow : ∀ l, InPolar (lam • Pred41 D (m + 1) (linFormDefOneDef ι (basisVec l : VecPow p m))) ∧
      DependsOnRV (linFormDefOneDef ι (basisVec l : VecPow p m)) (lam • Pred41 D (m + 1) (linFormDefOneDef ι (basisVec l : VecPow p m))) := fun l =>
    ⟨((ImpImp4.eqvIs_pred (D := D) _).inPolar _ (isUniform_linForm_basisVec_vecPow l)).smul lam,
      (zeroZero_abs_dependsOnRV_and _).1.smul lam _ ((ImpImp4.eqvIs_pred (D := D) _).eqv.dependsOnRV (isUniform_linForm_basisVec_vecPow l))⟩
  have h6 : ∀ E, S.G (lam • iooDivIndicatorOne p - γ) (m + 1) (m + 1) E ⊞₂ lam • Pred41 D (m + 1) E = S.co γ lam (m + 1) E :=
    fun E => by rw [S.eq340]; rfl
  have split := (inPolar_bigSum_and_inner_ (s := Finset.range d) (Z := fun l => linFormDefOneDef ι (basisVec l : VecPow p m)) (locAnd_eq_gt_linForm _) fun l _ =>
    ⟨(cone_existsLe S hγ' (isUniform_linForm_basisVec_vecPow l)).1, (eval₂_coeff_add_one_mem_mul_pow l).1, h6 _ ▸ (aux261 S hγ (isUniform_linForm_basisVec_vecPow l) lam).1,
      (cone_existsLe S hγ' (isUniform_linForm_basisVec_vecPow l)).2, (eval₂_coeff_add_one_mem_mul_pow l).2⟩).2.2
  simp only [h6] at split
  rw [← split, ← existsFin_low_eq_bigSum S hγ', ← S.inner__existsFin_low_eq hγ hγ' h]
  exact (le_add_of_nonneg_right
    (S.zero_le_inner__existsFin hγ (aux372 (low2 d) h) ⟨_, (inPolar_bigSum_range_and eval₂_coeff_add_one_mem_mul_pow d).2⟩)).trans (inner__add_inner__inner_ _ _ _)

end CoreLib.JetTheory.NSAux29
