module

public import Arithmetic.CoreLib.ModP.SpanZModLeFirstCoords

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ}

namespace NSAbsEqEq

theorem permute_evens_inv_linForm (g : fn85 p j) (i : ℕ) :
    permute (fn258 _ evens g)⁻¹ (linFormEvensAbbrev (absEqGt g i)) = coordOf (p ^ (j + 1)) (evens i) := by
  rw [← map_inv, permute_linForm_eq_linForm_one evens le_pow_add_one2, ← linForm_single_one_eq]
  exact congrArg _ (g.1.symm_apply_apply _)

theorem isUniform_linForm_absEq3 (g : fn85 p j) (i : ℕ) : IsUniform (linFormEvensAbbrev (absEqGt g i)) := isUniform_linForm2 (mapRange_absEq_ne_zero g i)

theorem coordIdx_evens_supported {g : fn85 p j} {i : ℕ} {y : W.M.F} (hy : DependsOnRV (linFormEvensAbbrev (absEqGt g i)) y) : (coordIdxPowAdd evens g i).Supported y :=
  hy.on (le_of_eq (coordIdx_evens_linForm_absEq g i).symm)

theorem coordIdx_evens_mem_image {q i : ℕ} {s : Finset ℕ} : coordIdx q (evens i) ∈ s.image (fun l => coordIdx q (evens l)) ↔ i ∈ s :=
  Function.Injective.mem_finset_image (f := fun l => coordIdx q (evens l)) fun _ _ e => evens.injective (congrArg Prod.snd e)

theorem mem_rangeImage_iff_lt_coordIdx {q n i : ℕ} : coordIdx q (evens i) ∈ rangeImageEq q evens n ↔ i < n := coordIdx_evens_mem_image.trans Finset.mem_range

theorem supportedIn_rangeImage_pow_add_one {g : fn85 p j} {i n : ℕ} (hg : carrierEqAbsAtTopSingle.Within g n) (hi : i < n) {y : W.M.F}
    (hy : (coordIdxPowAdd evens g i).Supported y) : SupportedIn (rangeImageEq (p ^ (j + 1)) evens n) y := by
  have := (SupportedIn.mono hy (Finset.singleton_subset_iff.2 (mem_rangeImage_iff_lt_coordIdx.2 hi))).renaming (renaming_one_rangeImage evens le_pow_add_one2 hg)
  rwa [coordIdxPowAdd, smul_inv_smul] at this

theorem dependsOn_coordsOn_set_coordIdx (I : Finset CoordIdx) : DependsOn (coordsOn I) (I : Set CoordIdx) :=
  fun _ _ h => funext fun n => h n n.2

variable [W.IsDense]

theorem coordIdx_evens_pred3 {g : fn85 p j} {i : ℕ} {σ : Type} [Fintype σ] (ι : σ → ℕ) (hι : ∀ α, ι α ≠ i) {y : W.M.F}
    (hy : DependsOnRV (fun ω α => linFormEvensAbbrev (absEqGt g (ι α)) ω) y) : (coordIdxPowAdd evens g i).Pred49 W y := by
  have dep : DependsOn (permute (fn258 _ evens g)⁻¹ fun ω α => linFormEvensAbbrev (absEqGt g (ι α)) ω)
      (((Finset.univ.image ι).image fun l => coordIdx (p ^ (j + 1)) (evens l) : Finset CoordIdx) : Set CoordIdx) := fun ω ω' e => by
    funext α
    have := fun ω => congrFun (permute_evens_inv_linForm g (ι α)) ω
    refine (this ω).trans (Eq.trans ?_ (this ω').symm)
    rw [coordOf, coordOf, e _ (Finset.mem_coe.2 (coordIdx_evens_mem_image.2 (by simp)))]
  refine ((hy.smul _).supportedIn5 dep).offPart ?_
  rw [coordIdxPowAdd, Finset.disjoint_singleton_left, coordIdx_evens_mem_image]
  simpa using hι

theorem coordIdx_evens_pred2 {g : fn85 p j} {i l : ℕ} (hl : l ≠ i) {y : W.M.F} (hy : DependsOnRV (linFormEvensAbbrev (absEqGt g l)) y) :
    (coordIdxPowAdd evens g i).Pred49 W y :=
  coordIdx_evens_pred3 (fun _ : Unit => l) (fun _ => hl) (hy.mono fun _ _ e => congrFun e ())

theorem coordIdx_evens_pred {g : fn85 p j} {i : ℕ} (hg : ∀ l < i, absEqGt g l = basisVec l) {y : W.M.F}
    (hy : DependsOnRV (coordsOn (rangeImageEq (p ^ (j + 1)) evens i)) y) : (coordIdxPowAdd evens g i).Pred49 W y := by
  refine coordIdx_evens_pred3 (fun l : Fin i => l) (fun l => l.2.ne) (hy.mono fun ω ω' e => ?_)
  have : Setoid.ker (fun ω (l : Fin i) => coordOf (p ^ (j + 1)) (evens l) ω) ω ω' := funext fun l => by
    have := congrFun e l
    rwa [hg l l.2, linFormEvensAbbrev, linForm_single_one_eq] at this
  rw [oneEq_rangeImage_fin_eq evens le_pow_add_one2 i] at this
  exact this

theorem coordIdx_evens_pred4 {g : fn85 p j} {i n : ℕ} (hg : carrierEqAbsAtTopSingle.Within g n) (hi : i < n) {I : Finset CoordIdx}
    (hI : Disjoint (rangeImageEq (p ^ (j + 1)) evens n) I) {y : W.M.F} (hy : SupportedIn I y) : (coordIdxPowAdd evens g i).Pred49 W y := by
  have fix : (fn258 _ evens g)⁻¹ • y = y := inv_smul_eq_iff.2 (hy _ _ (renaming_one_rangeImage evens le_pow_add_one2 hg) hI.symm).symm
  rw [Struct4.Pred49, coordIdxPowAdd, fix]
  exact hy.offPart (hI.mono_left (Finset.singleton_subset_iff.2 (mem_rangeImage_iff_lt_coordIdx.2 hi)))

theorem inner__eq_inner_6 {B : Struct4} {x y u : W.M.F} (hN : InPolar x) (hx : B.Supported x) (hy : B.Pred49 W y) (hu : B.Pred49 W u) :
    inner_ (x ⊞₂ y) u = inner_ y u := by
  have cone : ZeroZero (Set.range fun c : ℝ≥0 => c • x) :=
    ⟨⟨0, MetricCone.zero_ge_zero_smul x⟩, by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩,
      by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (smul_eq_add_smul5 a b x).symm⟩⟩
  have := dist_pow_eq_dist5 (B := B) cone (by rintro _ ⟨c, rfl⟩; exact ⟨hN.smul c, (zeroZero_abs_supported_and B).1.smul c _ hx⟩)
    ⟨1, one_smul _ x⟩ cone.zero hy hu
  simpa using this.2.1

theorem aux349 (g : fn85 p j) (s : Finset ℕ) {x : ℕ → W.M.F} (hx : ∀ l, InPolar (x l) ∧ DependsOnRV (linFormEvensAbbrev (absEqGt g l)) (x l)) :
    ∃ 𝒦 : Set W.M.F, ZeroMemSmulGeZero 𝒦 ∧ ∀ l ∈ s, x l ∈ 𝒦 :=
  let ⟨𝒦, h, h', _⟩ := zeroMem_and_mem_and_mem_inPolar (isUniform_eq_gt_iff.1 (isUniform_eq_gt_linForm_absEq g (Function.Embedding.subtype (· ∈ s)))).2
    (x := fun l : s => x l) fun l => hx l
  ⟨𝒦, h, fun l hl => h' ⟨l, hl⟩⟩

theorem bigSum_eq_bigSum_erase (g : fn85 p j) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) {x : ℕ → W.M.F}
    (hx : ∀ l, InPolar (x l) ∧ DependsOnRV (linFormEvensAbbrev (absEqGt g l)) (x l)) : bigSum s x = x i ⊞₂ bigSum (s.erase i) x := by
  obtain ⟨𝒦, h, h'⟩ := aux349 g s hx
  rw [← bigSum_insert_eq_bigSum h (s.notMem_erase i) (by rwa [Finset.insert_erase hi]), Finset.insert_erase hi]

omit [W.IsDense] in
theorem bigSum_eq_bigSum4 {s : Finset ℕ} {x y : ℕ → W.M.F} (e : ∀ l ∈ s, x l = y l) : bigSum s x = bigSum s y := by
  rw [bigSum, bigSum, List.map_congr_left fun l hl => e l (Finset.mem_toList.1 hl)]

theorem disjoint_rangeImage_pow_add {D : ImpGeZeroImpOmega W} {η l : ℝ} (h : Struct39 p η l) {G : OmegaImpZMod W j} (hG : And3 D η l j G) {φ : Covec p}
    (hφ : IsFinCovec p φ) {n : ℕ} (hn : LtSingleOne p n φ) :
    ∃ I, Disjoint (rangeImageEq (p ^ (j + 1)) evens n) I ∧ SupportedIn I (existsLeImp D η l G φ) := by
  obtain ⟨m, hm⟩ := (IsFinCovec.single_one_eq_zero_of_atTop_le hφ).exists
  refine ⟨_, ?_, (supportedIn_image_eq_gt h hG hφ).2 (Finset.Ico n m) fun i hi => ?_⟩
  · rw [Finset.disjoint_right]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [mem_rangeImage_iff_lt_coordIdx, not_lt]
    exact (Finset.mem_Ico.1 hi).1
  · rcases lt_or_ge i n with hi' | hi'
    · exact hn i hi'
    · exact hm i (by rw [Finset.mem_Ico] at hi; omega)

variable {D : ImpGeZeroImpOmega W} {η l : ℝ} (h : Struct39 p η l) {G : OmegaImpZMod W j} (hG : And3 D η l j G)
include h hG

theorem eqvIs3 : EqvIsUniformImp (G.up (j + 1)) := (hG.bigSum_eq_gt_lt h j.le_succ).1

theorem inPolar_add_one_linForm {a : VecPow p j} (ha : mapRangePDigitZero a ≠ 0) :
    InPolar (G.up (j + 1) (linFormEvensAbbrev a)) ∧ DependsOnRV (linFormEvensAbbrev a) (G.up (j + 1) (linFormEvensAbbrev a)) :=
  ⟨(eqvIs3 h hG).inPolar _ (isUniform_linForm2 ha), (eqvIs3 h hG).eqv.dependsOnRV (isUniform_linForm2 ha)⟩

theorem inPolar_ofRVP_linForm_and {a : VecPow p j} (ha : mapRangePDigitZero a ≠ 0) : InPolar (ofRVPDigitZero G (linFormEvensAbbrev a)) ∧ DependsOnRV (linFormEvensAbbrev a) (ofRVPDigitZero G (linFormEvensAbbrev a)) :=
  ⟨(hG.eqvIs h).inPolar _ (isUniform_linForm2 ha), (hG.eqvIs h).eqv.dependsOnRV (isUniform_linForm2 ha)⟩

theorem inPolar_divZ_linForm_and {a : VecPow p j} (ha : mapRangePDigitZero a ≠ 0) : InPolar (divZCompDef D η l j (linFormEvensAbbrev a)) ∧ DependsOnRV (linFormEvensAbbrev a) (divZCompDef D η l j (linFormEvensAbbrev a)) :=
  ⟨(hG.eqvIs_divZ2 h).inPolar _ (isUniform_linForm2 ha), (hG.eqvIs_divZ2 h).eqv.dependsOnRV (isUniform_linForm2 ha)⟩

theorem nrm_add_one_pow_eq_mul {a : VecPow p j} (ha : mapRangePDigitZero a ≠ 0) : nrm (G.up (j + 1) (linFormEvensAbbrev a)) ^ 2 = j * logRatio η :=
  hG.nrm_pow_eq h ((isUniform_linForm2 ha).comp (cardDiv_truncMod_zMod_pow j.le_succ))

theorem coordIdx_evens_pred_bigSum (g : fn85 p j) (i : ℕ) (s : Finset ℕ) : (coordIdxPowAdd evens g i).Pred49 W (bigSumEqGt G g (s.erase i)) :=
  (coordIdxPowAdd evens g i).zeroZero_abs_pred_and.1.bigSum fun k hk =>
    coordIdx_evens_pred2 (Finset.ne_of_mem_erase hk) (inPolar_add_one_linForm h hG (mapRange_absEq_ne_zero g k)).2

theorem one_eq_add_one (g : fn85 p j) (i : ℕ) : ∀ᶠ n in atTop,
    one8 G n = G.up (j + 1) (linFormEvensAbbrev (absEqGt g i)) ⊞₂ bigSumEqGt G g ((Finset.range n).erase i) := by
  filter_upwards [theoremUnit_unit_one_eq h hG g, eventually_gt_atTop i] with n hn hi
  rw [hn.2]
  exact bigSum_eq_bigSum_erase g (Finset.mem_range.2 hi) fun k => inPolar_add_one_linForm h hG (mapRange_absEq_ne_zero g k)

theorem one_span_zMod_mapRange (g : fn85 p j) (i : ℕ) : ∀ᶠ n in atTop, one9 G (Submodule.span (ZMod p) {mapRangePDigitZero (absEqGt g i)}) n =
    ofRVPDigitZero G (linFormEvensAbbrev (absEqGt g i)) ⊞₂ bigSumEqGt G g ((Finset.range n).erase i) := by
  filter_upwards [carrierEqAbsAtTopSingle.within g, eventually_gt_atTop i] with n hn hi
  rw [one_finOption_eq_bigSum h hG (g := g) (s := {i}) ⟨hn, by simpa using hi, by simp⟩, bigSumRangeEqGtMem,
    bigSum_eq_bigSum_erase g (Finset.mem_range.2 hi) fun k => ?_, ite_eq_left (Finset.mem_singleton_self i), bigSumEqGt]
  · exact congrArg _ (bigSum_eq_bigSum4 fun k hk => ite_eq_right (by simpa using Finset.ne_of_mem_erase hk))
  · split_ifs
    exacts [inPolar_ofRVP_linForm_and h hG (mapRange_absEq_ne_zero g k), inPolar_add_one_linForm h hG (mapRange_absEq_ne_zero g k)]

theorem inner__one_span_zMod {g : fn85 p j} {i : ℕ} {u : W.M.F} (hu : (coordIdxPowAdd evens g i).Pred49 W u) : ∀ᶠ n in atTop,
    inner_ (one9 G (Submodule.span (ZMod p) {mapRangePDigitZero (absEqGt g i)}) n) u = inner_ (one8 G n) u ∧
    inner_ (bigSumEqGt G g ((Finset.range n).erase i)) u = inner_ (one8 G n) u := by
  filter_upwards [one_eq_add_one h hG g i, one_span_zMod_mapRange h hG g i] with n hV hz
  have hf := inPolar_ofRVP_linForm_and h hG (mapRange_absEq_ne_zero g i)
  have hG' := inPolar_add_one_linForm h hG (mapRange_absEq_ne_zero g i)
  rw [hV, hz, inner__eq_inner_6 hf.1 (coordIdx_evens_supported hf.2) (coordIdx_evens_pred_bigSum h hG g i _) hu,
    inner__eq_inner_6 hG'.1 (coordIdx_evens_supported hG'.2) (coordIdx_evens_pred_bigSum h hG g i _) hu]
  exact ⟨rfl, rfl⟩

theorem inner__one_linForm_eq {a : VecPow p j} (ha : mapRangePDigitZero a ≠ 0) {x : OmegaImpZMod W (j + 1)} (hx : Eqv x) (hle : Le x (ofRV W))
    (hip : ∀ L, IsUniform L → inner_ (x L) (G.up (j + 1) L) = j * logRatio η) : ∀ᶠ n in atTop, inner_ (one8 G n) (x (linFormEvensAbbrev a)) = j * logRatio η := by
  obtain ⟨g, rfl⟩ := absEq_zero_eq ha
  filter_upwards [atTop_single_linForm_absEq h hG g 0 hx (ϱ := 1) (by simpa using hle) (by simpa using hip),
    inner__one_evens_eq h hG g (Finsupp.single 0 ((1 : ℝ≥0) : ℝ))] with n hn e
  rw [hn.2, e]
  simp

theorem inner__one_ofRVP_linForm {a : VecPow p j} (ha : mapRangePDigitZero a ≠ 0) : ∀ᶠ n in atTop, inner_ (one8 G n) (ofRVPDigitZero G (linFormEvensAbbrev a)) = j * logRatio η :=
  inner__one_linForm_eq h hG ha (hG.eqvIs h).eqv (hG.ofRV2 h) fun _ hL => (hG.inner__ofRVP_add_one h hL).1

theorem inner__one_ofRV_linForm {a : VecPow p j} (ha : mapRangePDigitZero a ≠ 0) : ∀ᶠ n in atTop, inner_ (one8 G n) (ofRV W (linFormEvensAbbrev a)) = j * logRatio η :=
  inner__one_linForm_eq h hG ha eqv_ofRV_omega_imp ofRV_omega_imp_ofRV (hG.bigSum_eq_gt_lt h j.le_succ).2.2.2.2.1

theorem inner__one_add_one {a : VecPow p j} (ha : mapRangePDigitZero a ≠ 0) : ∀ᶠ n in atTop, inner_ (one8 G n) (G.up (j + 1) (linFormEvensAbbrev a)) = j * logRatio η :=
  (support_subset_range a).mono fun n hn => by rw [← one_bot_eq_one h hG, inner__one_finOption_add h hG bot_le ha hn]

theorem inner__one_eq_mul (n : ℕ) : inner_ (one8 G n) (one8 G n) = n * (j * logRatio η) := by
  rw [← one_bot_eq_one h hG, (inner__one_finOption_one_eq_mul_logRatio h hG bot_le bot_le).1]
  simp

theorem inner__one_finOption_eq_mul_logRatio {finOptionFin : Submodule (ZMod p) (Vec p)} {n : ℕ} (hB : finOptionFin ≤ firstCoords p n) :
    inner_ (one8 G n) (one9 G finOptionFin n) = n * (j * logRatio η) := by
  rw [← one_bot_eq_one h hG, (inner__one_finOption_one_eq_mul_logRatio h hG bot_le hB).1]
  simp

theorem nrm_one_span_zMod {d : Vec p} (hd : d ≠ 0) {n : ℕ} (hB : Submodule.span (ZMod p) {d} ≤ firstCoords p n) :
    nrm (one9 G (Submodule.span (ZMod p) {d}) n) ^ 2 = n * (j * logRatio η) + Real.log p := by
  rw [← inner__eq_nrm_pow2, (inner__one_finOption_one_eq_mul_logRatio h hG hB hB).1, inf_idem, finrank_span_singleton hd]
  simp

theorem and_one_span_zMod (d : Vec p) : And2 (one8 G) (one9 G (Submodule.span (ZMod p) {d})) :=
  let ⟨_, hn⟩ := (span_zMod_le_firstCoords2 d).exists
  and_one_finOption h hG hn

end NSAbsEqEq

end CoreLib.ModP
