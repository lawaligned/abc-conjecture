module

public import Arithmetic.CoreLib.ModP.SupportedInImageEqGt

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSDependsOnRV
open MetricCone Convexity Module
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ}

theorem firstCoords_le_firstCoords {d d' : ℕ} (h : d ≤ d') : firstCoords p d ≤ firstCoords p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))
theorem mem_firstCoords_iff_support {d : ℕ} {v : Vec p} : v ∈ firstCoords p d ↔ v.support ⊆ Finset.range d :=
  (Finsupp.mem_supported _ _).trans Finset.coe_subset
theorem mem_firstCoords2 {i d : ℕ} (h : i < d) : e p i ∈ firstCoords p d :=
  Finsupp.single_mem_supported _ _ (by simpa using h)
theorem mem_firstCoords (v : Vec p) : ∀ᶠ d in atTop, v ∈ firstCoords p d :=
  (eventually_gt_atTop (v.support.sup id)).mono fun _ hd => mem_firstCoords_iff_support.2 fun _ hi =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hi).trans_lt hd)
instance finiteZModFirstCoordsInst (d : ℕ) : Module.Finite (ZMod p) (firstCoords p d) := by
  rw [firstCoords, Finsupp.supported_eq_span_single]
  exact .span_of_finite _ ((Finset.finite_toSet _).image _)
theorem finOption_ker_firstCoords_eq {d : ℕ} {finOptionFin : Submodule (ZMod p) (Vec p)} (hB : finOptionFin ≤ firstCoords p d) {φ : Covec p} {v : Vec p}
    (fn94 : v ∈ finOptionFin) (hφ : φ v ≠ 0) : finOptionFin ⊔ LinearMap.ker φ ⊓ firstCoords p d = firstCoords p d := by
  refine le_antisymm (sup_le hB inf_le_right) fun w hw => ?_
  have hc : (φ w / φ v) • v ∈ finOptionFin := finOptionFin.smul_mem _ fn94
  refine Submodule.mem_sup.2 ⟨_, hc, w - (φ w / φ v) • v, ⟨?_, sub_mem hw (hB hc)⟩, add_sub_cancel _ _⟩
  simp [hφ]
def finrankZModAdd (finOptionFin arg68 : Submodule (ZMod p) (Vec p)) : ℝ :=
  (finrank (ZMod p) finOptionFin + finrank (ZMod p) arg68 - 2 * finrank (ZMod p) (finOptionFin ⊓ arg68 : Submodule (ZMod p) (Vec p))) *
    Real.log p

abbrev DependsOnRVCoordsOnRangeImage (j d : ℕ) (u : W.M.F) : Prop := DependsOnRV (coordsOn (rangeImageEq (p ^ (j + 1)) evens d)) u
theorem DependsOnRVCoordsOnRangeImage.mono {d d' : ℕ} {u : W.M.F} (h : DependsOnRVCoordsOnRangeImage j d u) (hd : d ≤ d') : DependsOnRVCoordsOnRangeImage j d' u :=
  DependsOnRV.mono h fun _ _ e => funext fun n => congrFun e ⟨n.1, Finset.image_subset_image (Finset.range_mono hd) n.2⟩
theorem DependsOnRVCoordsOnRangeImage.box {d : ℕ} {u u' : W.M.F} (h : DependsOnRVCoordsOnRangeImage j d u) (h' : DependsOnRVCoordsOnRangeImage j d u') : DependsOnRVCoordsOnRangeImage j d (u ⊞₂ u') :=
  (zeroZero_abs_dependsOnRV_and _).1.box _ h _ h'
omit [Fact p.Prime] in
theorem indep_linForm_basisVec_vecPow_coordsOn_pow (d : ℕ) : Indep (linFormEvensAbbrev (basisVec d : VecPow p j)) (coordsOn (rangeImageEq (p ^ (j + 1)) evens d)) := by
  refine indep11 (I := {coordIdx (p ^ (j + 1)) (evens d)}) (I' := rangeImageEq (p ^ (j + 1)) evens d) ?_ ?_ ?_
  · intro ω ω' e
    simp only [linFormEvensAbbrev, basisVec, linForm_single_one_eq, coordOf]
    rw [e _ (by simp)]
  · exact fun ω ω' e => funext fun n => e n n.2
  · refine Finset.disjoint_singleton_left.2 fun hd => ?_
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hd
    exact (Finset.mem_range.1 hi).ne (evens.injective (congrArg Prod.snd e))
theorem mapRange_basisVec_vecPow_ne_zero (d : ℕ) : mapRangePDigitZero (basisVec d : VecPow p j) ≠ 0 := fun e =>
  (isUnit_iff_pDigit_zero (p := p) (n := j) 1).1 isUnit_one (by simpa [mapRangePDigitZero] using DFunLike.congr_fun e d)

variable [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} (h : Struct39 p η l) {G : OmegaImpZMod W j} (hG : And3 D η l j G)
  {finOptionFin arg68 : Submodule (ZMod p) (Vec p)} {d₀ d : ℕ}
include h hG
theorem dependsOn_one_finOption (hB : finOptionFin ≤ firstCoords p d) : DependsOnRVCoordsOnRangeImage j d (one9 G finOptionFin d) := (zero_le_inner__one_of_inPolar_one h hG hB).2.1
private theorem inPolar_add_one_linForm_basisVec_and (d : ℕ) : InPolar (G.up (j + 1) (linFormEvensAbbrev (basisVec d))) ∧ DependsOnRV (linFormEvensAbbrev (basisVec d : VecPow p j)) (G.up (j + 1) (linFormEvensAbbrev (basisVec d))) :=
  have eqvIsEqvIsEqvIs := (hG.bigSum_eq_gt_lt h j.le_succ).1
  ⟨eqvIsEqvIsEqvIs.inPolar _ (isUniform_linForm2 (mapRange_basisVec_vecPow_ne_zero d)), eqvIsEqvIsEqvIs.eqv.dependsOnRV (isUniform_linForm2 (mapRange_basisVec_vecPow_ne_zero d))⟩

theorem inner__one_finOption_eq (hB : finOptionFin ≤ firstCoords p d₀) {u : W.M.F} (hu : DependsOnRVCoordsOnRangeImage j d₀ u) (hd : d₀ ≤ d) :
    inner_ (one9 G finOptionFin d) u = inner_ (one9 G finOptionFin d₀) u := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hB' := hB.trans (firstCoords_le_firstCoords hd)
    have hN := inPolar_add_one_linForm_basisVec_and h hG d
    have := (dist_pow_eq_dist4 (indep_linForm_basisVec_vecPow_coordsOn_pow d) hN.1 (x' := 0) (fun q _ => (inner__zero_eq_zero4 q).le) (by simpa using hN.1) hN.2
      (zeroZero_abs_dependsOnRV_and _).1.zero (dependsOn_one_finOption h hG hB') (hu.mono hd)).2.1
    rw [one_finOption_add_one h hG hB', eq70, ← ih]
    simpa using this

theorem one_finOption_eq_one (hB : finOptionFin ≤ firstCoords p d₀) (hB' : arg68 ≤ firstCoords p d₀) {u u' : W.M.F} (hu : DependsOnRVCoordsOnRangeImage j d₀ u) (hu' : DependsOnRVCoordsOnRangeImage j d₀ u')
    (e : one9 G finOptionFin d₀ ⊞₂ u = one9 G arg68 d₀ ⊞₂ u') (hd : d₀ ≤ d) : one9 G finOptionFin d ⊞₂ u = one9 G arg68 d ⊞₂ u' := by
  induction d, hd using Nat.le_induction with
  | base => exact e
  | succ d hd ih =>
    have hN := inPolar_add_one_linForm_basisVec_and h hG d
    have step : ∀ {finOptionFin : Submodule (ZMod p) (Vec p)} {u : W.M.F}, finOptionFin ≤ firstCoords p d₀ → DependsOnRVCoordsOnRangeImage j d₀ u →
        one9 G finOptionFin (d + 1) ⊞₂ u = G.up (j + 1) (linFormEvensAbbrev (basisVec d)) ⊞₂ (one9 G finOptionFin d ⊞₂ u) := fun hB hu => by
      have hB := hB.trans (firstCoords_le_firstCoords hd)
      rw [one_finOption_add_one h hG hB, (dist_eq_dist_and_eq (indep_linForm_basisVec_vecPow_coordsOn_pow d) hN.1 hN.2 (dependsOn_one_finOption h hG hB) (hu.mono hd)).2,
        eq70 (one9 G _ d)]
    rw [step hB hu, step hB' hu', ih]

theorem dist_one_finOption_one (hB : finOptionFin ≤ firstCoords p d) (hB' : arg68 ≤ firstCoords p d) : dist (one9 G finOptionFin d) (one9 G arg68 d) = √(finrankZModAdd finOptionFin arg68) := by
  rw [← Real.sqrt_sq (dist_nonneg (x := one9 G finOptionFin d)), dist_pow_eq_pow_add, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, (inner__one_finOption_one_eq_mul_logRatio h hG hB hB).1,
    (inner__one_finOption_one_eq_mul_logRatio h hG hB' hB').1, (inner__one_finOption_one_eq_mul_logRatio h hG hB hB').1, inf_idem, inf_idem, finrankZModAdd]
  congr 1
  ring
omit [W.IsDense] h hG in
theorem zero_le_finrankZ_finOption (hB : finOptionFin ≤ firstCoords p d) (hB' : arg68 ≤ firstCoords p d) : 0 ≤ finrankZModAdd finOptionFin arg68 := by
  have : Module.Finite (ZMod p) finOptionFin := Submodule.finiteDimensional_of_le hB
  have : Module.Finite (ZMod p) arg68 := Submodule.finiteDimensional_of_le hB'
  have h₁ : (finrank (ZMod p) (finOptionFin ⊓ arg68 : Submodule (ZMod p) (Vec p)) : ℝ) ≤ finrank (ZMod p) finOptionFin :=
    Nat.cast_le.2 (Submodule.finrank_mono inf_le_left)
  have h₂ : (finrank (ZMod p) (finOptionFin ⊓ arg68 : Submodule (ZMod p) (Vec p)) : ℝ) ≤ finrank (ZMod p) arg68 :=
    Nat.cast_le.2 (Submodule.finrank_mono inf_le_right)
  exact mul_nonneg (by linarith) (Real.log_natCast_nonneg p)

theorem inner__one_finOption_eq_mul_logRatio (hB : finOptionFin ≤ firstCoords p d₀) (hd : d₀ ≤ d) : inner_ (one8 G d) (one9 G finOptionFin d₀) = d₀ * (j * logRatio η) := by
  rw [← one_bot_eq_one h hG, inner__one_finOption_eq h hG bot_le (dependsOn_one_finOption h hG hB) hd, (inner__one_finOption_one_eq_mul_logRatio h hG bot_le hB).1]
  simp
theorem inner__one_finOption_one2 (hB : finOptionFin ≤ firstCoords p d₀) (hB' : arg68 ≤ firstCoords p d₀) (hd : d₀ ≤ d) :
    inner_ (one8 G d) (one9 G finOptionFin d₀ ⊞₂ one9 G arg68 d₀) = inner_ (one8 G d) (one9 G finOptionFin d₀) + inner_ (one8 G d) (one9 G arg68 d₀) := by
  rw [inner__one_finOption_eq_mul_logRatio h hG hB hd, inner__one_finOption_eq_mul_logRatio h hG hB' hd, ← one_bot_eq_one h hG,
    inner__one_finOption_eq h hG bot_le ((dependsOn_one_finOption h hG hB).box (dependsOn_one_finOption h hG hB')) hd, one_bot_eq_one h hG, inner__one_finOption_one_eq_inner__one h hG hB hB',
    inner__one_finOption_eq_mul_logRatio h hG hB le_rfl, inner__one_finOption_eq_mul_logRatio h hG hB' le_rfl]
theorem one_finOption_one_eq (hB : finOptionFin ≤ firstCoords p d₀) (hB' : arg68 ≤ firstCoords p d₀) (h6 : finOptionFin ⊓ arg68 = ⊥) (hd : d₀ ≤ d) :
    one9 G finOptionFin d ⊞₂ one9 G arg68 d₀ = one9 G (finOptionFin ⊔ arg68) d₀ ⊞₂ one8 G d ∧
    inner_ (one8 G d) (one9 G finOptionFin d ⊞₂ one9 G arg68 d₀) = inner_ (one8 G d) (one9 G finOptionFin d) + inner_ (one8 G d) (one9 G arg68 d₀) := by
  have hS := sup_le hB hB'
  have e : one9 G finOptionFin d ⊞₂ one9 G arg68 d₀ = one8 G d ⊞₂ one9 G (finOptionFin ⊔ arg68) d₀ := by
    rw [← one_bot_eq_one h hG]
    exact one_finOption_eq_one h hG hB bot_le (dependsOn_one_finOption h hG hB') (dependsOn_one_finOption h hG hS)
      (by rw [(inner__one_finOption_one_eq_mul_logRatio h hG hB hB').2, h6, eq70]) hd
  have self : ∀ x w : W.M.F, inner_ x (x ⊞₂ w) = inner_ x x + inner_ x w := fun x w => by
    rw [inner_, dist_eq_nrm2, nrm_pow_eq_nrm_pow_add_nrm, inner__eq_nrm_pow2]; ring
  refine ⟨e.trans (eq70 _ _), ?_⟩
  rw [e, self, inner__one_finOption_eq_mul_logRatio h hG hS hd, inner__one_finOption_eq_mul_logRatio h hG hB' hd, inner__one_finOption_eq_mul_logRatio h hG (hB.trans (firstCoords_le_firstCoords hd)) le_rfl]
  nth_rw 2 [← one_bot_eq_one h hG]
  rw [inner__one_finOption_eq_mul_logRatio h hG bot_le le_rfl]

omit [Fact p.Prime] h hG in
theorem within_one (d : ℕ) : carrierEqAbsAtTopSingle.Within (1 : fn85 p j) d :=
  ⟨fun _ _ => rfl, fun _ hl => Finsupp.support_single_subset.trans (by simpa using hl)⟩
theorem bigSum_one_oneFirst_eq (d₀ : ℕ) : bigSumRangeEqGtDivZ D η l (1 : fn85 p j) d₀ ⊞₂ oneFirstCoordsDef G d₀ = 0 :=
  (eq70 _ _).trans (pred_oneFirst_bigSum_add h hG (within_one d₀)).1
theorem aux377 (hB : finOptionFin ≤ firstCoords p d₀) (hd : d₀ ≤ d) :
    RFiltration.Pred64 (oneFirstCoordsDef G d₀) (bigSumRangeEqGtDivZ D η l (1 : fn85 p j) d₀) (one9 G finOptionFin d) := (pred_oneFirst_bigSum_add h hG (within_one d₀)).2.2.2.1 finOptionFin d hB hd
theorem struct63 (hB : finOptionFin ≤ firstCoords p d₀) (hd : d₀ ≤ d) : MetricCone.Struct39 (bigSumRangeEqGtDivZ D η l (1 : fn85 p j) d₀) (oneFirstCoordsDef G d₀) (one9 G finOptionFin d) :=
  MetricCone.Struct39.symm (((pred_oneFirst_bigSum_add h hG (within_one d₀)).1.eq_pred_iff _).1 (aux377 h hG hB hd))
theorem inner__one_finOption_one_bigSum_one_eq (hB : finOptionFin ≤ firstCoords p d₀) (hB' : arg68 ≤ firstCoords p d₀) (hd : d₀ ≤ d) :
    inner_ (one9 G finOptionFin d) (one9 G arg68 d₀ ⊞₂ bigSumRangeEqGtDivZ D η l (1 : fn85 p j) d₀) =
      inner_ (one9 G finOptionFin d) (one9 G arg68 d₀) + inner_ (one9 G finOptionFin d) (bigSumRangeEqGtDivZ D η l (1 : fn85 p j) d₀) :=
  MetricCone.Struct39.inner__add_inner__inner_ (bigSum_one_oneFirst_eq h hG d₀) (struct63 h hG hB' le_rfl) (struct63 h hG hB hd)
theorem inner__one_finOption_one (hB : finOptionFin ≤ arg68) (hB' : arg68 ≤ firstCoords p d₀) (hd : d₀ ≤ d) :
    inner_ (one9 G finOptionFin d) (one9 G arg68 d₀ ⊞₂ bigSumRangeEqGtDivZ D η l (1 : fn85 p j) d₀) = 0 := by
  have hA := hB.trans hB'
  have par : _ + _ = (0 : ℝ) := struct63 h hG hA hd
  rw [oneFirstCoordsDef, inner__one_finOption_eq h hG hA (dependsOn_one_finOption h hG le_rfl) hd, (inner__one_finOption_one_eq_mul_logRatio h hG hA le_rfl).1, inf_eq_left.2 hA] at par
  rw [inner__one_finOption_one_bigSum_one_eq h hG hA hB' hd, inner__one_finOption_eq h hG hA (dependsOn_one_finOption h hG hB') hd, (inner__one_finOption_one_eq_mul_logRatio h hG hA hB').1, inf_eq_left.2 hB,
    add_comm, par]

end CoreLib.ModP.NSDependsOnRV
