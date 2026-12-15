module

public import Arithmetic.CoreLib.ModP.AndOneFinOption

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j d : ℕ}

namespace NSExistsSetZero
theorem struct_leSub_ofRV_coordsOn [W.IsDense] {I : Finset CoordIdx} {y : W.M.F} (hy : SupportedIn I y) :
    MetricCone.Struct39 (leSubTopDef W I) (ofRV W (coordsOn I)) y := MetricCone.Struct39.symm (((opposite_ofRV_coordsOn_leSub I).eq_pred_iff y).1 hy.pred5)
theorem eq_zero108 (I : Finset CoordIdx) : leSubTopDef W I ⊞₂ ofRV W (coordsOn I) = 0 := (eq70 _ _).trans (opposite_ofRV_coordsOn_leSub I)
theorem leSub_eq_leSub2 [W.IsDense] {I : Finset CoordIdx} {x y : W.M.F} (hx : SupportedIn I x) (hy : SupportedIn I y) :
    x ⊞₂ (y ⊞₂ leSubTopDef W I) = x ⊞₂ y ⊞₂ leSubTopDef W I := (MetricCone.Struct39.eq520 (eq_zero108 I) (struct_leSub_ofRV_coordsOn hx) (struct_leSub_ofRV_coordsOn hy)).symm
theorem coordIdx_evens_sub_eq {g : fn85 p j} (hg : carrierEqAbsAtTopSingle.Within g d) {i : ℕ} (hi : i < d) : (coordIdxPowAdd evens g i).sub6 W =
    bigSum ((Finset.range d).erase i) (fun i' => ofRV W (linFormEvensAbbrev (absEqGt g i'))) ⊞₂ leSubTopDef W (rangeImageEq (p ^ (j + 1)) evens d) := by
  have names : imageEqGtCoordIdxTheorem (p ^ (j + 1)) evens {i} ∪ imageEqGtCoordIdxTheorem (p ^ (j + 1)) evens ((Finset.range d).erase i) =
      rangeImageEq (p ^ (j + 1)) evens d := by
    rw [← Finset.image_union, ← Finset.insert_eq, Finset.insert_erase (Finset.mem_range.2 hi), rangeImageEq]
  rw [← smul_ofRV_coordsOn_imageEq, ← (smul_ofRV_coordsOn_eq_ofRV_coordsOn_and (renaming_one_rangeImage evens (le202 p j) hg)).2, ← smulEqSmul, ← names,
    ← leSub_eq_ofRV_leSub_union (disjoint_imageEq (by simp)), imageEqGtCoordIdxTheorem, Finset.image_singleton, Struct4.sub6, coordIdxPowAdd]

variable [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} (h : Struct39 p η l) {G : OmegaImpZMod W j} (hG : And3 D η l j G) {g : fn85 p j}
include h hG
theorem inPolar_divZ_and_dependsOnRV {L : Omega → ZMod (p ^ (j + 1))} (hL : IsUniform L) : InPolar (divZCompDef D η l j L) ∧ DependsOnRV L (divZCompDef D η l j L) :=
  ⟨(hG.eqvIs_divZ2 h).inPolar L hL, (hG.eqvIs_divZ2 h).eqv.dependsOnRV hL⟩
theorem inPolar_ofRVP_divZ {L : Omega → ZMod (p ^ (j + 1))} (hL : IsUniform L) : InPolarBoxInPolar L (ofRVPDigitZero G L) (divZCompDef D η l j L) :=
  ⟨(hG.eqvIs h).inPolar L hL, (inPolar_divZ_and_dependsOnRV h hG hL).1, hG.ofRVP_divZ_eq_ofRV h hL ▸ inPolar_ofRV3 hL.1, (hG.eqvIs h).eqv.dependsOnRV hL,
    (inPolar_divZ_and_dependsOnRV h hG hL).2⟩
theorem inPolar_bigSum_eq_gt_divZ_linForm_absEq (g : fn85 p j) (s : Finset ℕ) {t : Finset ℕ} (ht : ∀ i ∈ s, (absEqGt g i).support ⊆ t) :
    InPolar (bigSum s fun i => divZCompDef D η l j (linFormEvensAbbrev (absEqGt g i))) ∧
      DependsOnRV (coordsOn (imageEqGtCoordIdxTheorem (p ^ (j + 1)) evens t)) (bigSum s fun i => divZCompDef D η l j (linFormEvensAbbrev (absEqGt g i))) :=
  ⟨(inPolar_bigSum_and_inner_ (Z := fun i => linFormEvensAbbrev (absEqGt g i)) (absEq_absEq g s) fun i _ => (inPolar_ofRVP_divZ h hG (isUniform_linForm_absEq2 g i)).symm).1,
    (zeroZero_abs_dependsOnRV_and _).1.bigSum fun i hi =>
      (inPolar_divZ_and_dependsOnRV h hG (isUniform_linForm_absEq2 g i)).2.mono (factorsThru_coordsOn (dependsOn_linForm_imageEq_set evens (ht i hi)))⟩
theorem oneFirst_eq_bigSum_range (hg : carrierEqAbsAtTopSingle.Within g d) : oneFirstCoordsDef G d = bigSum (Finset.range d) fun i => ofRVPDigitZero G (linFormEvensAbbrev (absEqGt g i)) :=
  (one_finOption_eq_bigSum h hG (pred_range_firstCoords hg)).trans (bigSum_eq_bigSum4 fun _ hi => ite_eq_left hi)
theorem oneFirst_bigSum_range_eq (hg : carrierEqAbsAtTopSingle.Within g d) : oneFirstCoordsDef G d ⊞₂ bigSum (Finset.range d) (fun i => divZCompDef D η l j (linFormEvensAbbrev (absEqGt g i))) =
    ofRV W (coordsOn (rangeImageEq (p ^ (j + 1)) evens d)) := by
  rw [oneFirst_eq_bigSum_range h hG hg, ofRV_coordsOn_rangeImage_pow evens hg, (inPolar_bigSum_and_inner_ (Z := fun i => linFormEvensAbbrev (absEqGt g i)) (absEq_absEq g _)
    fun i _ => inPolar_ofRVP_divZ h hG (isUniform_linForm_absEq2 g i)).2.2]
  exact bigSum_eq_bigSum4 fun i _ => hG.ofRVP_divZ_eq_ofRV h (isUniform_linForm_absEq2 g i)
theorem supportedIn_rangeImage_pow_add_one_evens_one {finOptionFin : Submodule (ZMod p) (Vec p)} (hB : finOptionFin ≤ firstCoords p d) :
    SupportedIn (rangeImageEq (p ^ (j + 1)) evens d) (one9 G finOptionFin d) := (zero_le_inner__one_of_inPolar_one h hG hB).2.1.supportedIn5 (dependsOn_coordsOn_set_coordIdx _)
end NSExistsSetZero
open NSExistsSetZero

variable [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} (h : Struct39 p η l) {G : OmegaImpZMod W j} (hG : And3 D η l j G)
include h hG
theorem pred_oneFirst_bigSum_add {g : fn85 p j} (hg : carrierEqAbsAtTopSingle.Within g d) : RFiltration.Opposite (oneFirstCoordsDef G d) (bigSumRangeEqGtDivZ D η l g d) ∧ InPolar (bigSumRangeEqGtDivZ D η l g d) ∧
    SupportedIn (rangeImageEq (p ^ (j + 1)) evens d) (bigSumRangeEqGtDivZ D η l g d) ∧
    (∀ finOptionFin d', finOptionFin ≤ firstCoords p d → d ≤ d' → RFiltration.Pred64 (oneFirstCoordsDef G d) (bigSumRangeEqGtDivZ D η l g d) (one9 G finOptionFin d')) ∧
    ∀ a : VecPow p j, mapRangePDigitZero a ≠ 0 → a.support ⊆ Finset.range d →
      RFiltration.Pred64 (oneFirstCoordsDef G d) (bigSumRangeEqGtDivZ D η l g d) (G.up (j + 1) (linFormEvensAbbrev a)) := by
  obtain ⟨cN, cF⟩ := inPolar_bigSum_eq_gt_divZ_linForm_absEq h hG g (Finset.range d) fun i hi => hg.2 i (Finset.mem_range.1 hi)
  have hV : InPolar (oneFirstCoordsDef G d) ∧ (Struct4.oneEq (rangeImageEq (p ^ (j + 1)) evens d)).Supported (oneFirstCoordsDef G d) :=
    ⟨(zero_le_inner__one_of_inPolar_one h hG le_rfl).1, oneEq_supported_iff_supportedIn.2 (supportedIn_rangeImage_pow_add_one_evens_one h hG le_rfl)⟩
  obtain ⟨opposite2, inPolar, on, pred5⟩ := aux6 hV ⟨cN, oneEq_supported_iff_supportedIn.2 (cF.supportedIn5 (dependsOn_coordsOn_set_coordIdx _))⟩ (oneFirst_bigSum_range_eq h hG hg)
  rw [oneEq_sub_eq_leSub2] at opposite2 inPolar on pred5
  have read := hG.bigSum_eq_gt_lt h j.le_succ
  refine ⟨opposite2, inPolar, oneEq_supported_iff_supportedIn.1 on, fun finOptionFin d' hB hd => ?_, fun a ha x2 => ?_⟩
  · induction d', hd using Nat.le_induction with
    | base =>
      refine (pred5 _ (oneEq_supported_iff_supportedIn.2 (supportedIn_rangeImage_pow_add_one_evens_one h hG hB))).2 ?_
      rw [oneEq_top_eq_ofRV, inner__one_finOption_ofRV h hG hB]
      exact le_add_of_nonneg_right ((zero_le_inner__one_of_inPolar_one h hG hB).2.2 _ ⟨_, cF⟩)
    | succ d' hd ih =>
      have field35 : SupportedIn (imageEqGtCoordIdxTheorem (p ^ (j + 1)) evens {d'}) (G.up (j + 1) (linFormEvensAbbrev (basisVec d'))) :=
        (read.1.eqv.dependsOnRV (isUniform_linForm_absEq2 1 d')).supportedIn5 (dependsOn_linForm_imageEq_set evens Finsupp.support_single_subset)
      have off : (Struct4.oneEq (rangeImageEq (p ^ (j + 1)) evens d)).Pred49 W (G.up (j + 1) (linFormEvensAbbrev (basisVec d'))) := by
        rw [Struct4.Pred49, Struct4.oneEq, inv_one, one_smul]
        exact field35.offPart (disjoint_imageEq (by simpa using hd))
      rw [one_finOption_add_one h hG (hB.trans (firstCoords_le_firstCoords hd))]
      exact (opposite2.eq_pred_iff _).2 (MetricCone.Struct39.box opposite2 ((opposite2.eq_pred_iff _).1 ih)
        ((opposite2.eq_pred_iff _).1 (pred_and_inner__eq_zero_and_inner_ opposite2 hV ⟨inPolar, on⟩ off).1))
  · refine (pred5 _ (oneEq_supported_iff_supportedIn.2 ((read.1.eqv.dependsOnRV (isUniform_linForm2 ha)).supportedIn5 (dependsOn_linForm_rangeImage_set evens x2)))).2 ?_
    rw [oneEq_top_eq_ofRV, inner__eq_inner_, inner__ofRV_coordsOn_rangeImage h hG ha x2, inner__eq_inner_, oneFirstCoordsDef, inner__one_finOption_add h hG le_rfl ha x2]
    exact le_add_of_nonneg_right (zero_le_inner_9 read.1 read.2.1 (isUniform_linForm2 ha) ⟨_, cF⟩)

theorem NSExistsSetZero.dependsOnRV_coordsOn_rangeImage_pow2 {g : fn85 p j} (hg : carrierEqAbsAtTopSingle.Within g d) {i : ℕ} (hi : i < d) : ∃ c : W.M.F,
    DependsOnRV (coordsOn (rangeImageEq (p ^ (j + 1)) evens d)) c ∧
      ofRVPDigitZero G (linFormEvensAbbrev (absEqGt g i)) ⊞₂ (coordIdxPowAdd evens g i).sub6 W = (oneFirstCoordsDef G d ⊞₂ c) ⊞₂ leSubTopDef W (rangeImageEq (p ^ (j + 1)) evens d) := by
  have u := isUniform_linForm_absEq2 g
  have mem := Finset.mem_range.2 hi
  have fixed : ∀ i' ∈ Finset.range d, ∀ y : W.M.F, DependsOnRV (linFormEvensAbbrev (absEqGt g i')) y → DependsOnRV (coordsOn (rangeImageEq (p ^ (j + 1)) evens d)) y :=
    fun i' hi' y hy => hy.mono (factorsThru_coordsOn (dependsOn_linForm_rangeImage_set evens (hg.2 i' (Finset.mem_range.1 hi'))))
  have h6 : ∀ i', InPolarBoxInPolar (linFormEvensAbbrev (absEqGt g i')) (ofRVPDigitZero G (linFormEvensAbbrev (absEqGt g i'))) (if i' = i then 0 else divZCompDef D η l j (linFormEvensAbbrev (absEqGt g i'))) := by
    intro i'
    split_ifs
    exacts [inPolar_zero2 (inPolar_ofRVP_divZ h hG (u i')).inPolar (inPolar_ofRVP_divZ h hG (u i')).fix, inPolar_ofRVP_divZ h hG (u i')]
  have prod := (inPolar_bigSum_and_inner_ (Z := fun i => linFormEvensAbbrev (absEqGt g i)) (absEq_absEq g (Finset.range d)) fun i' _ => h6 i').2.2
  have flat := existsSet (Z := fun i => linFormEvensAbbrev (absEqGt g i)) (absEq_absEq g (Finset.range d)) fun i' _ =>
    ⟨(h6 i').box, (zeroZero_abs_dependsOnRV_and _).1.box _ (h6 i').fix _ (h6 i').fix'⟩
  have Pred41 : DependsOnRV (coordsOn (rangeImageEq (p ^ (j + 1)) evens d)) (bigSum ((Finset.range d).erase i) fun i' => ofRV W (linFormEvensAbbrev (absEqGt g i'))) :=
    (zeroZero_abs_dependsOnRV_and _).1.bigSum fun i' hi' => fixed i' (Finset.mem_of_mem_erase hi') _ (dependsOnRV_ofRV (u i').1)
  refine ⟨bigSum (Finset.range d) fun i' => if i' = i then 0 else divZCompDef D η l j (linFormEvensAbbrev (absEqGt g i')),
    (zeroZero_abs_dependsOnRV_and _).1.bigSum fun i' hi' => fixed i' hi' _ (h6 i').fix', ?_⟩
  rw [coordIdx_evens_sub_eq hg hi, leSub_eq_leSub2 ((fixed i mem _ (h6 i).fix).supportedIn5 (dependsOn_coordsOn_set_coordIdx _))
    (Pred41.supportedIn5 (dependsOn_coordsOn_set_coordIdx _)), oneFirst_eq_bigSum_range h hG hg, prod, flat.erase mem, ite_eq_left rfl, zero_eq]
  refine congrArg (fun y => ofRVPDigitZero G (linFormEvensAbbrev (absEqGt g i)) ⊞₂ y ⊞₂ leSubTopDef W (rangeImageEq (p ^ (j + 1)) evens d)) (bigSum_eq_bigSum4 fun i' hi' => ?_)
  rw [ite_eq_right (Finset.ne_of_mem_erase hi'), hG.ofRVP_divZ_eq_ofRV h (u i')]

theorem opposite_divZ_linForm_absEq (g : fn85 p j) (i : ℕ) :
    RFiltration.Opposite (divZCompDef D η l j (linFormEvensAbbrev (absEqGt g i))) (ofRVPDigitZero G (linFormEvensAbbrev (absEqGt g i)) ⊞₂ (coordIdxPowAdd evens g i).sub6 W) ∧
    ∀ᶠ d in atTop, ∀ finOptionFin ≤ firstCoords p d, inner_ (one9 G finOptionFin d) (divZCompDef D η l j (linFormEvensAbbrev (absEqGt g i))) = 0 ∧
      inner_ (one9 G finOptionFin d) (ofRVPDigitZero G (linFormEvensAbbrev (absEqGt g i)) ⊞₂ (coordIdxPowAdd evens g i).sub6 W) = 0 := by
  have u := isUniform_linForm_absEq2 g i
  have h6 := inPolar_ofRVP_divZ h hG u
  have is := coordIdx_evens_linForm_absEq g i
  have opposite2 := (aux6 ⟨h6.inPolar2, h6.fix'.on is.ge⟩ ⟨h6.inPolar, h6.fix.on is.ge⟩
    (by rw [eq70, hG.ofRVP_divZ_eq_ofRV h u, is.top])).1
  refine ⟨opposite2, ?_⟩
  filter_upwards [carrierEqAbsAtTopSingle.within g, eventually_gt_atTop i] with d hg hi finOptionFin hB
  obtain ⟨c, hc, e⟩ := dependsOnRV_coordsOn_rangeImage_pow2 h hG hg hi
  have pos := (zero_le_inner__one_of_inPolar_one h hG hB).2.2
  have par := struct_leSub_ofRV_coordsOn (supportedIn_rangeImage_pow_add_one_evens_one h hG hB)
  have h₁ := pos _ (h6.fix'.existsDepends u.1)
  have h₂ := opposite2.inner__inner__le (one9 G finOptionFin d)
  have h₃ := inner__add_inner__inner_ (one9 G finOptionFin d) (oneFirstCoordsDef G d) c
  have h₄ := pos c ⟨_, hc⟩
  have h₅ := MetricCone.Struct39.inner__add_inner__inner_ (eq_zero108 _) (struct_leSub_ofRV_coordsOn ((zeroZero_abs_supportedIn_and _).1.box _ (supportedIn_rangeImage_pow_add_one_evens_one h hG le_rfl) _
    (hc.supportedIn5 (dependsOn_coordsOn_set_coordIdx _)))) par
  rw [MetricCone.Struct39, inner__one_finOption_ofRV h hG hB] at par
  rw [← oneFirstCoordsDef, ← e] at h₅
  constructor <;> linarith

end CoreLib.ModP
