module

public import Arithmetic.CoreLib.ModP.IsUniformLinFormAbsEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ}

namespace NSExistsSetZero
abbrev imageEqGtCoordIdxTheorem (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset CoordIdx := s.image fun l => coordIdx q (ι l)
theorem injective_coordIdx (q : ℕ) (ι : ℕ ↪ ℕ) : Function.Injective fun l => coordIdx q (ι l) :=
  fun _ _ e => ι.injective (congrArg Prod.snd e)
theorem disjoint_imageEq {q : ℕ} {ι : ℕ ↪ ℕ} {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (imageEqGtCoordIdxTheorem q ι s) (imageEqGtCoordIdxTheorem q ι t) :=
  (Finset.disjoint_image (injective_coordIdx q ι)).2 h
theorem dependsOn_linForm_imageEq_set {q : ℕ} (ι : ℕ ↪ ℕ) {a : ℕ →₀ ZMod q} {s : Finset ℕ} (h : a.support ⊆ s) :
    DependsOn (linForm q ι a) (imageEqGtCoordIdxTheorem q ι s : Set CoordIdx) := fun ω ω' e =>
  Finsupp.sum_congr fun l hl => by
    rw [coordOf, coordOf, e _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl)))]
theorem factorsThru_coordsOn {Γ : Type} {Z : Omega → Γ} {I : Finset CoordIdx} (h : DependsOn Z (I : Set CoordIdx)) : FactorsThru Z (coordsOn I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩
theorem dependsOn_coordsOn_set_coordIdx (I : Finset CoordIdx) : DependsOn (coordsOn I) (I : Set CoordIdx) := fun _ _ e => funext fun n => e n n.2
theorem oneEq_top_eq_ofRV (I : Finset CoordIdx) : (Struct4.oneEq I).top W = ofRV W (coordsOn I) := rfl
theorem oneEq_sub_eq_leSub2 (I : Finset CoordIdx) : (Struct4.oneEq I).sub6 W = leSubTopDef W I := one_smul _ _
theorem oneEq_supported_iff_supportedIn {I : Finset CoordIdx} {y : W.M.F} : (Struct4.oneEq I).Supported y ↔ SupportedIn I y := by
  rw [Struct4.Supported, Struct4.oneEq, inv_one, one_smul]
theorem smul_ofRV_coordsOn_eq_ofRV_coordsOn_and {γ : Ren} {I : Finset CoordIdx} (h : Renaming γ.1 I) :
    γ • ofRV W (coordsOn I) = ofRV W (coordsOn I) ∧ γ • leSubTopDef W I = leSubTopDef W I := by
  refine ⟨?_, (Struct4.sub_eq_sub9 (B := ⟨γ, I⟩) (B' := .oneEq I) h.ofCoords_move_eq_ofCoords_move.2).trans (oneEq_sub_eq_leSub2 I)⟩
  rw [← Struct4.ofRV_coordsOn_eq_ofRV_coordsOn ⟨γ, I⟩, Struct4.top, Struct4.aux45, h.ofCoords_move_eq_ofCoords_move.1]
  rfl

theorem smul_linForm_eq_linForm {x : OmegaImpZMod W (j + 1)} (hx : Eqv x) (ι : ℕ ↪ ℕ) (g : fn85 p j) {a : VecPow p j} (ha : IsUniform (linForm _ ι a)) :
    fn258 _ ι g • x (linForm _ ι a) = x (linForm _ ι (g.1 a)) := by rw [hx _ _ ha, permute_linForm_eq_linForm_one ι (le202 p j)]
theorem isUniform_linForm_absEq (ι : ℕ ↪ ℕ) (g : fn85 p j) (l : ℕ) : IsUniform (linForm _ ι (absEqGt g l)) := by
  rw [← permute_linForm_eq_linForm_one ι (le202 p j), linForm_single_one_eq]
  exact ((isUniform_eq_gt_iff.1 (isUniform_eq_gt_coordOf2 (le202 p j) ⟨fun _ : Unit => ι l, fun _ _ _ => rfl⟩)).1 ()).permute _
theorem coordIdx_top_eq_ofRV (ι : ℕ ↪ ℕ) (g : fn85 p j) (l : ℕ) : (coordIdxPowAdd ι g l).top W = ofRV W (linForm _ ι (absEqGt g l)) := by
  rw [← smul_linForm_eq_linForm eqv_ofRV_omega_imp ι g (a := basisVec l) (isUniform_linForm_absEq ι 1 l), linForm_single_one_eq, ← (oneEq_coordIdx_coordOf (le202 p j) (ι l)).top,
    ← (Struct4.move_top_eq_smul _ _).1, Struct4.move, Struct4.oneEq, mul_one, coordIdxPowAdd]
theorem ofRV_coordsOn_imageEq_eq (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    ofRV W (coordsOn (imageEqGtCoordIdxTheorem q ι s)) = bigSum s fun l => ofRV W (coordsOn {coordIdx q (ι l)}) := by
  have list : ∀ t : List ℕ, t.Nodup →
      ofRV W (coordsOn (imageEqGtCoordIdxTheorem q ι t.toFinset)) = (t.map fun l => ofRV W (coordsOn {coordIdx q (ι l)})).foldr (· ⊞₂ ·) 0 := fun t ht => by
    induction t with
    | nil => exact (ofRV_eq_ofRV3 (fun _ _ _ => funext fun n => absurd n.2 (by simp)) fun _ _ _ => rfl).trans (ofRV_eq_gt_eq ())
    | cons a t ih =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.1 ht
      rw [List.toFinset_cons, Finset.insert_eq, imageEqGtCoordIdxTheorem, Finset.image_union, ofRV_coordsOn_union_eq (disjoint_imageEq (by simpa using ha)),
        ih ht, imageEqGtCoordIdxTheorem, Finset.image_singleton]
      rfl
  have := list _ s.nodup_toList
  rwa [Finset.toList_toFinset] at this
theorem smul_ofRV_coordsOn_imageEq (ι : ℕ ↪ ℕ) (g : fn85 p j) (s : Finset ℕ) :
    fn258 _ ι g • ofRV W (coordsOn (imageEqGtCoordIdxTheorem (p ^ (j + 1)) ι s)) = bigSum s fun l => ofRV W (linForm _ ι (absEqGt g l)) := by
  rw [ofRV_coordsOn_imageEq_eq, smul_bigSum_eq_bigSum]
  exact bigSum_eq_bigSum4 fun l _ => ((coordIdxPowAdd ι g l).ofRV_coordsOn_eq_ofRV_coordsOn.symm).trans (coordIdx_top_eq_ofRV ι g l)
theorem ofRV_coordsOn_rangeImage_pow (ι : ℕ ↪ ℕ) {g : fn85 p j} {d : ℕ} (hg : carrierEqAbsAtTopSingle.Within g d) :
    ofRV W (coordsOn (rangeImageEq (p ^ (j + 1)) ι d)) = bigSum (Finset.range d) fun l => ofRV W (linForm _ ι (absEqGt g l)) := by
  rw [← smul_ofRV_coordsOn_imageEq, ← (smul_ofRV_coordsOn_eq_ofRV_coordsOn_and (renaming_one_rangeImage ι (le202 p j) hg)).1]
  rfl
theorem eq_bigSum_eq_gt (ι : ℕ ↪ ℕ) (g : fn85 p j) {s : Finset ℕ} {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    fn151 W ι g β = bigSum s fun l => ofRV W (linForm _ ι (absEqGt g l)) := by
  have supp : β.support = s := by
    ext i
    simp [hβ]
  rw [fn151, supp]
  exact bigSum_eq_bigSum4 fun l hl => by simp [fn162, hβ, hl, coordIdx_top_eq_ofRV, Real.toNNReal_of_nonpos]

variable [W.IsDense]
theorem inPolar_ofRV {Γ : Type} [Fintype Γ] {E : Omega → Γ} (hE : IsUniform E) {x : W.M.F} (hx : InPolar x ∧ DependsOnRV E x) :
    InPolarBoxInPolar E x (ofRV W E) := by
  obtain ⟨E', -, ind⟩ := isUniform_and_indep_of_exists_omega Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux426 ind.symm
  refine ⟨hx.1, inPolar_ofRV3 hE.1, ?_, hx.2, dependsOnRV_ofRV hE.1⟩
  simpa [hB.top] using (inPolar_smul_and_inPolar B.opposite2 ⟨B.inPolar.1, B.supported_top.1.existsSupported⟩ ⟨B.inPolar.2, B.supported_top.2.existsSupported⟩ hx.1
    (Struct4.pred_top_sub2 (hx.2.on hB.ge)) 1).1

variable {D : ImpGeZeroImpOmega W} {η l : ℝ} (h : Struct39 p η l) {G : OmegaImpZMod W j} (hG : And3 D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L : Omega → ZMod (p ^ (j + 1))}
include h hG
theorem inPolar_pointOf (hL : IsUniform L) : InPolarBoxInPolar L (pointOf G c L) (pointOf G c' L) := by
  have sumImpFinImpProd : InPolar (ofRVPDigitZero G L ⊞₂ G.up (j + 1) L) := by simpa using (hG.inner__ofRVP_add_one h hL).2.2 1 1
  refine ⟨(inPolar_pointOf_and_dependsOnRV h hG hL).1, (inPolar_pointOf_and_dependsOnRV h hG hL).1, ?_, (inPolar_pointOf_and_dependsOnRV h hG hL).2, (inPolar_pointOf_and_dependsOnRV h hG hL).2⟩
  by_cases e : c ↔ c'
  · rw [show pointOf G c' L = pointOf G c L from if_congr e.symm rfl rfl]
    exact (inPolar8 (inPolar_pointOf_and_dependsOnRV h hG hL).1 (inPolar_pointOf_and_dependsOnRV h hG hL).2).box
  · by_cases hc : c
    · rwa [pointOf_eq_ofRVP G hc, pointOf_eq_add_one G (by tauto)]
    · rwa [pointOf_eq_add_one G hc, pointOf_eq_ofRVP G (by tauto), eq70]
theorem inner__pointOf_eq_mul (hL : IsUniform L) : inner_ (pointOf G c L) (pointOf G c' L) = j * logRatio η + if c ∧ c' then Real.log p else 0 := by
  have sumImpFinImpProd := (hG.inner__ofRVP_add_one h hL).1
  by_cases hc : c <;> by_cases hc' : c' <;> simp only [pointOf, hc, hc', ite_true, ite_false, and_true, and_false]
  · rw [inner__eq_nrm_pow2, (hG.inner__ofRV_ofRVP_eq h hL).2, add_comm]
  · rw [sumImpFinImpProd, add_zero]
  · rw [inner__eq_inner_, sumImpFinImpProd, add_zero]
  · rw [inner__eq_nrm_pow2, hG.nrm_pow_eq h (hL.comp (cardDiv_truncMod_zMod_pow j.le_succ)), add_zero]
theorem inner__pointOf_ofRV_eq (hL : IsUniform L) : inner_ (pointOf G c L) (ofRV W L) = j * logRatio η + if c then Real.log p else 0 := by
  by_cases hc : c <;> simp only [pointOf, hc, ite_true, ite_false]
  · rw [inner__eq_inner_, (hG.inner__ofRV_ofRVP_eq h hL).1, add_comm]
  · rw [inner__eq_inner_, (hG.bigSum_eq_gt_lt h j.le_succ).2.2.2.2.1 L hL, add_zero]

omit h hG [W.IsDense] in
theorem sum_mem_range_add_mem_zero_eq {d : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range d) (a b : ℝ) :
    ∑ i ∈ Finset.range d, (a + if i ∈ s then b else 0) = d * a + s.card * b := by
  simp [Finset.sum_add_distrib, Finset.inter_eq_right.2 hs]

theorem inPolar_bigSum_eq_gt (g : fn85 p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] {t : Finset ℕ}
    (ht : ∀ i ∈ s, (absEqGt g i).support ⊆ t) : InPolar (bigSum s fun i => pointOf G (c i) (linFormEvensAbbrev (absEqGt g i))) ∧
      DependsOnRV (coordsOn (imageEqGtCoordIdxTheorem (p ^ (j + 1)) evens t)) (bigSum s fun i => pointOf G (c i) (linFormEvensAbbrev (absEqGt g i))) :=
  ⟨(inPolar_bigSum_and_inner_ (Z := fun i => linFormEvensAbbrev (absEqGt g i)) (absEq_absEq g s) fun i _ => inPolar_pointOf (c' := True) h hG (isUniform_linForm_absEq2 g i)).1,
    (zeroZero_abs_dependsOnRV_and _).1.bigSum fun i hi =>
      (inPolar_pointOf_and_dependsOnRV h hG (isUniform_linForm_absEq2 g i)).2.mono (factorsThru_coordsOn (dependsOn_linForm_imageEq_set evens (ht i hi)))⟩
end NSExistsSetZero
open NSExistsSetZero

variable [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} (h : Struct39 p η l) {G : OmegaImpZMod W j} (hG : And3 D η l j G)
  {finOptionFin arg68 : Submodule (ZMod p) (Vec p)} {d : ℕ}
include h hG
theorem NSExistsSetZero.one_eq_bigSum_empty {g : fn85 p j} (hg : carrierEqAbsAtTopSingle.Within g d) : one8 G d = bigSumRangeEqGtMem G g ∅ d :=
  bigSum_eq_bigSum2 h hG (pred_empty_bot hg) (pred_empty_bot (aux437 d))
theorem one_bot_eq_one : one9 G ⊥ d = one8 G d := (one_finOption_eq_bigSum h hG (pred_empty_bot (aux437 d))).trans rfl
theorem one_finOption_add_one (hB : finOptionFin ≤ firstCoords p d) : one9 G finOptionFin (d + 1) = one9 G finOptionFin d ⊞₂ G.up (j + 1) (linFormEvensAbbrev (basisVec d)) := by
  obtain ⟨g, s, ha⟩ := pred_finOption (j := j) hB
  rw [one_finOption_eq_bigSum h hG ha, one_finOption_eq_bigSum h hG (ha.mono d.le_succ), bigSum_eq_bigSum_range_eq_gt_pointOf, Finset.range_add_one,
    (existsSet_eq_gt_pointOf h hG g _ _).insert2 Finset.notMem_range_self, eq70,
    pointOf_eq_add_one G fun hd => Finset.notMem_range_self (ha.2.1 hd), absEqGt, ha.1.1 d le_rfl, bigSum_eq_bigSum_range_eq_gt_pointOf]
theorem zero_le_inner__one_of_inPolar_one (hB : finOptionFin ≤ firstCoords p d) :
    InPolar (one9 G finOptionFin d) ∧ DependsOnRV (coordsOn (rangeImageEq (p ^ (j + 1)) evens d)) (one9 G finOptionFin d) ∧ ∀ u, ExistsDependsOnRVCoordsOn u → 0 ≤ inner_ (one9 G finOptionFin d) u := by
  obtain ⟨g, s, ha⟩ := pred_finOption (j := j) hB
  have basic := inPolar_bigSum_eq_gt h hG g (Finset.range d) (· ∈ s) fun i hi => ha.1.2 i (Finset.mem_range.1 hi)
  rw [one_finOption_eq_bigSum h hG ha]
  refine ⟨basic.1, basic.2, fun u hu => ?_⟩
  rw [inner__eq_inner_]
  refine le_trans (Finset.sum_nonneg fun i _ => ?_) (sum_mem_inner__inner__bigSum u _ _)
  rw [inner__eq_inner_]
  exact zero_le_inner_9 (eqvIs_pointOf (c := i ∈ s) h hG) (pointOf2 h hG id) (isUniform_linForm_absEq2 g i) hu
theorem evens_smul_one_finOption (hB : finOptionFin ≤ firstCoords p d) {g : fn85 p j} (hg : carrierEqAbsAtTopSingle.Within g d) (hB' : ∀ a, mapRangePDigitZero a ∈ finOptionFin ↔ mapRangePDigitZero (g.1 a) ∈ arg68) :
    fn258 _ evens g • one9 G finOptionFin d = one9 G arg68 d := by
  obtain ⟨k, s, ha⟩ := pred_finOption (j := j) hB
  rw [one_finOption_eq_bigSum h hG ha, one_finOption_eq_bigSum h hG (ha.move hg hB'), bigSum_eq_bigSum_range_eq_gt_pointOf, smul_bigSum_eq_bigSum]
  exact bigSum_eq_bigSum4 fun i _ => smul_linForm_eq_linForm (eqvIs_pointOf h hG).eqv evens g (isUniform_linForm_absEq2 k i)
theorem inner__one_finOption_one_eq_mul_logRatio (hB : finOptionFin ≤ firstCoords p d) (hB' : arg68 ≤ firstCoords p d) : inner_ (one9 G finOptionFin d) (one9 G arg68 d) =
    d * (j * logRatio η) + Module.finrank (ZMod p) (finOptionFin ⊓ arg68 : Submodule (ZMod p) (Vec p)) * Real.log p ∧
    one9 G finOptionFin d ⊞₂ one9 G arg68 d = one9 G (finOptionFin ⊔ arg68) d ⊞₂ one9 G (finOptionFin ⊓ arg68) d := by
  obtain ⟨g, s, s', a, a', sup, inf⟩ := pred_finOption_and_pred (j := j) hB hB'
  have prod := fun t t' : Finset ℕ => inPolar_bigSum_and_inner_ (Z := fun i => linFormEvensAbbrev (absEqGt g i)) (absEq_absEq g (Finset.range d))
    fun i _ => inPolar_pointOf (c := i ∈ t) (c' := i ∈ t') h hG (isUniform_linForm_absEq2 g i)
  rw [one_finOption_eq_bigSum h hG a, one_finOption_eq_bigSum h hG a', one_finOption_eq_bigSum h hG sup, one_finOption_eq_bigSum h hG inf, bigSum_eq_bigSum_range_eq_gt_pointOf, bigSum_eq_bigSum_range_eq_gt_pointOf, bigSum_eq_bigSum_range_eq_gt_pointOf, bigSum_eq_bigSum_range_eq_gt_pointOf, (prod s s').2.1,
    (prod s s').2.2, (prod _ _).2.2, inf.finrank_zMod_finOption_eq, ← sum_mem_range_add_mem_zero_eq inf.2.1]
  refine ⟨Finset.sum_congr rfl fun i _ => ?_, bigSum_eq_bigSum4 fun i _ => ?_⟩
  · simp only [inner__pointOf_eq_mul h hG (isUniform_linForm_absEq2 g i), Finset.mem_inter]
  · by_cases hi : i ∈ s <;> by_cases hi' : i ∈ s' <;> simp [pointOf, hi, hi', eq70]
theorem NSExistsSetZero.inner__one_finOption_ofRV (hB : finOptionFin ≤ firstCoords p d) : inner_ (one9 G finOptionFin d) (ofRV W (coordsOn (rangeImageEq (p ^ (j + 1)) evens d))) =
    inner_ (one9 G finOptionFin d) (oneFirstCoordsDef G d) := by
  rw [oneFirstCoordsDef, (inner__one_finOption_one_eq_mul_logRatio h hG hB le_rfl).1, inf_eq_left.2 hB]
  obtain ⟨g, s, a⟩ := pred_finOption (j := j) hB
  rw [one_finOption_eq_bigSum h hG a, ofRV_coordsOn_rangeImage_pow evens a.1, bigSum_eq_bigSum_range_eq_gt_pointOf, a.finrank_zMod_finOption_eq, ← sum_mem_range_add_mem_zero_eq a.2.1,
    (inPolar_bigSum_and_inner_ (Z := fun i => linFormEvensAbbrev (absEqGt g i)) (absEq_absEq g (Finset.range d))
      fun i _ => inPolar_ofRV (isUniform_linForm_absEq2 g i) (inPolar_pointOf_and_dependsOnRV h hG (isUniform_linForm_absEq2 g i))).2.1]
  exact Finset.sum_congr rfl fun i _ => inner__pointOf_ofRV_eq h hG (isUniform_linForm_absEq2 g i)
theorem inner__one_finOption_add (hB : finOptionFin ≤ firstCoords p d) {a : VecPow p j} (ha : mapRangePDigitZero a ≠ 0) (h6 : a.support ⊆ Finset.range d) :
    inner_ (one9 G finOptionFin d) (G.up (j + 1) (linFormEvensAbbrev a)) = j * logRatio η := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := pred_finOption_and_lt hB ha h6
  rw [one_finOption_eq_bigSum h hG ad, bigSum_eq_bigSum_range_eq_gt_pointOf, ← pointOf_eq_add_one G not_false, (inner__bigSum_eq_inner_ (Z := fun i => linFormEvensAbbrev (absEqGt g i)) (absEq_absEq g _)
    (fun i _ => inPolar_pointOf_and_dependsOnRV h hG (isUniform_linForm_absEq2 g i)) (Finset.mem_range.2 hi) (inPolar_pointOf h hG (isUniform_linForm_absEq2 g i))).1,
    inner__pointOf_eq_mul h hG (isUniform_linForm_absEq2 g i)]
  simp
theorem NSExistsSetZero.inner__ofRV_coordsOn_rangeImage {a : VecPow p j} (ha : mapRangePDigitZero a ≠ 0) (h6 : a.support ⊆ Finset.range d) :
    inner_ (ofRV W (coordsOn (rangeImageEq (p ^ (j + 1)) evens d))) (G.up (j + 1) (linFormEvensAbbrev a)) = j * logRatio η := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := pred_finOption_and_lt (finOptionFin := ⊥) bot_le ha h6
  have u := isUniform_linForm_absEq2 g
  rw [ofRV_coordsOn_rangeImage_pow evens ad.1, ← pointOf_eq_add_one G not_false, (inner__bigSum_eq_inner_ (Z := fun i => linFormEvensAbbrev (absEqGt g i)) (absEq_absEq g _)
    (fun i _ => ⟨inPolar_ofRV3 (u i).1, dependsOnRV_ofRV (u i).1⟩) (Finset.mem_range.2 hi) (inPolar_ofRV (u i) (inPolar_pointOf_and_dependsOnRV h hG (u i))).symm).1,
    inner__eq_inner_, inner__pointOf_ofRV_eq h hG (u i)]
  simp
theorem ofRVP_linForm_one_eq {a : VecPow p j} (ha : mapRangePDigitZero a ≠ 0) (h6 : a.support ⊆ Finset.range d) :
    ofRVPDigitZero G (linFormEvensAbbrev a) ⊞₂ one8 G d = one9 G (Submodule.span (ZMod p) {mapRangePDigitZero a}) d ⊞₂ G.up (j + 1) (linFormEvensAbbrev a) := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := pred_finOption_and_lt (finOptionFin := ⊥) bot_le ha h6
  have prod := fun (t : Finset ℕ) (c : Prop) [Decidable c] => (inner__bigSum_eq_inner_ (Z := fun i => linFormEvensAbbrev (absEqGt g i)) (absEq_absEq g _)
    (fun i _ => inPolar_pointOf_and_dependsOnRV (c := i ∈ t) h hG (isUniform_linForm_absEq2 g i)) (Finset.mem_range.2 hi)
    (inPolar_pointOf (c' := c) h hG (isUniform_linForm_absEq2 g i))).2
  rw [one_finOption_eq_bigSum h hG (pred_span_zMod_mapRange ad.1 hi), one_eq_bigSum_empty h hG ad.1, eq70, ← pointOf_eq_ofRVP G trivial, ← pointOf_eq_add_one G not_false,
    bigSum_eq_bigSum_range_eq_gt_pointOf, bigSum_eq_bigSum_range_eq_gt_pointOf, prod, prod]
  refine bigSum_eq_bigSum4 fun i' _ => ?_
  by_cases e : i' = i <;> simp [pointOf, e, eq70]

end CoreLib.ModP
