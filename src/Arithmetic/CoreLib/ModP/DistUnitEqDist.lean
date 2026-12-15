module

public import Arithmetic.CoreLib.ModP.BasisVec
import Arithmetic.CoreLib.ModP.WithinAndSupportSubset
import Arithmetic.CoreLib.ModP.InvFunPtEmb

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity NSEqvIsFlat
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ}

theorem isUniform_eq_gt_linForm_absEq (g : fn85 p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    IsUniform fun ω α => linFormEvensAbbrev (absEqGt g (i α)) ω := isUniform_eq_gt_linForm5 evens g i
theorem coordIdx_evens_linForm_absEq (g : fn85 p j) (l : ℕ) : (coordIdxPowAdd evens g l).Is (linFormEvensAbbrev (absEqGt g l)) := coordIdx_linForm evens g l
theorem isUniform_linForm2 {a : VecPow p j} (h : mapRangePDigitZero a ≠ 0) : IsUniform (linFormEvensAbbrev a) :=
  (isUniform_eq_gt_iff.1 (isUniform_eq_gt_linForm evens (fun _ : Unit => a) (linearIndependent_unique_iff.2 h))).1 ()

variable [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} (h : Struct39 p η l) {G : OmegaImpZMod W j} (hG : And3 D η l j G)
include h hG
theorem bigSum_eq_bigSum7 (g g' : fn85 p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (absEqGt g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (absEqGt g' '' s')) :
    bigSumEqGt G g s = bigSumEqGt G g' s' := eq382 (eqvIs_add_one_mul h hG) e
theorem theoremUnit_unit_one_eq (g : fn85 p j) : ∀ᶠ d in atTop, (theoremUnitEq W j).unit2 g (one8 G d) = one8 G d ∧ one8 G d = bigSumEqGt G g (Finset.range d) :=
  (carrierEqAbsAtTopSingle.within g).mono fun d hd => have range := one_range_eq_range (ι := evens) (eqvIs_add_one_mul h hG) hd
    ⟨(theoremUnit_unit_eq_evens g _).trans ((smul_eq_mul9 (eqvIs_add_one_mul h hG).eqvIsEqvIsEqvIs.eqv g).trans (by rw [mul_one]; exact range.symm)), range⟩
private theorem inner__one_evens_eq_sum_eq_gt {d : ℕ} {g : fn85 p j} (hg : carrierEqAbsAtTopSingle.Within g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) :
    inner_ (one8 G d) (fn151 W evens g β) = (β.sum fun _ b => b) * (j * logRatio η) :=
  (congrArg (inner_ · _) (one_range_eq_range (eqvIs_add_one_mul h hG) hg)).trans (inner__eq_sum_eq (eqvIs_add_one_mul h hG) hβ)
theorem inner__one_evens_eq (g : fn85 p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, inner_ (one8 G d) (fn151 W evens g β) = (β.sum fun _ b => b) * (j * logRatio η) :=
  (within_and_support_subset g β).mono fun _ hd => inner__one_evens_eq_sum_eq_gt h hG hd.1 hd.2
theorem inner__one_le_inner_ {d : ℕ} {g : fn85 p j} (hg : carrierEqAbsAtTopSingle.Within g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) {u : W.M.F}
    (hu : ExistsSupportedAndPred d g β u) : inner_ (one8 G d) u ≤ inner_ (one8 G d) (fn151 W evens g β) :=
  (inner__evens_one_range (eqvIs_add_one_mul h hG) hg hβ hu).trans_eq (inner__one_evens_eq_sum_eq_gt h hG hg hβ).symm
private theorem inner__one_evens_sum {d : ℕ} {g : fn85 p j} (hg : carrierEqAbsAtTopSingle.Within g d) {τ : Type} (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    inner_ (one8 G d) (fn151 W evens g (∑ v ∈ C, β v)) = ∑ v ∈ C, inner_ (one8 G d) (fn151 W evens g (β v)) := by
  have aux25 : one8 G d ∈ Pred51 W evens g :=
    Set.mem_of_eq_of_mem (one_range_eq_range (eqvIs_add_one_mul h hG) hg) (mem_pred5 (eqvIs_add_one_mul h hG).eqvIsEqvIsEqvIs.eqv)
  rw [(struct_pred_sum_mem evens g C β).inner__eq _ aux25]
  exact Finset.sum_congr rfl fun v _ => ((struct_pred_eq_gt evens g (β v)).inner__eq _ aux25).symm
theorem existsSupported_add {d : ℕ} {g : fn85 p j} (hg : carrierEqAbsAtTopSingle.Within g d) {β β' : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d)
    (hβ' : β'.support ⊆ Finset.range d) {u u' : W.M.F} (hu : ExistsSupportedAndPred d g β u) (hu' : ExistsSupportedAndPred d g β' u')
    (e : inner_ (one8 G d) u = inner_ (one8 G d) (fn151 W evens g β)) (e' : inner_ (one8 G d) u' = inner_ (one8 G d) (fn151 W evens g β')) :
    ExistsSupportedAndPred d g (β + β') (u ⊞₂ u') ∧ inner_ (one8 G d) (u ⊞₂ u') = inner_ (one8 G d) (fn151 W evens g (β + β')) ∧
      inner_ (one8 G d) (u ⊞₂ u') = inner_ (one8 G d) u + inner_ (one8 G d) u' := by
  have supp : (β + β').support ⊆ Finset.range d := Finsupp.support_add.trans (Finset.union_subset hβ hβ')
  have upper := inner__one_le_inner_ h hG hg supp (NSEqvIsFlat.existsSupported_add hu hu')
  have lower := inner__add_inner__inner_ (one8 G d) u u'
  have add : inner_ (one8 G d) (fn151 W evens g (β + β')) = inner_ (one8 G d) u + inner_ (one8 G d) u' := by
    rw [e, e', inner__one_evens_eq_sum_eq_gt h hG hg supp, inner__one_evens_eq_sum_eq_gt h hG hg hβ, inner__one_evens_eq_sum_eq_gt h hG hg hβ',
      Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, add_mul]
  exact ⟨NSEqvIsFlat.existsSupported_add hu hu', by linarith, by linarith⟩
theorem atTop_evens (g : fn85 p j) (β : ℕ →₀ ℝ) : AtTopAndInner_ G g β (fn151 W evens g β) :=
  (within_and_support_subset g β).mono fun _ hd => ⟨existsSupported_evens hd.1 hd.2, rfl⟩
theorem atTop_zero (g : fn85 p j) {y : W.M.F} (hy : ExistsSupportedInAndCoordIdxPow p j y) : AtTopAndInner_ G g 0 y :=
  (carrierEqAbsAtTopSingle.within g).mono fun d hd => ⟨existsSupported_zero hy, by
    obtain ⟨I, on, off⟩ := hy
    have nice := eqvIs_add_one_mul h hG
    rw [zero_eq_zero24, inner__zero_eq_zero3]
    exact inner__eq_zero22 (disjoint_rangeImage (fun l => off _) d).symm (inPolar11 nice.eqvIsEqvIsEqvIs)
      ((one_range_eq_range nice hd).symm ▸ supportedIn_rangeImage_pow_add_one_range nice.eqvIsEqvIsEqvIs.eqv hd) on⟩
theorem atTop_single_linForm_absEq (g : fn85 p j) (i : ℕ) {x : OmegaImpZMod W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0} (hle : Le x fun E => ϱ • ofRV W E)
    (hip : ∀ L, IsUniform L → inner_ (x L) (G.up (j + 1) L) = ϱ * (j * logRatio η)) :
    AtTopAndInner_ G g (Finsupp.single i ϱ) (x (linFormEvensAbbrev (absEqGt g i))) := by
  filter_upwards [within_and_support_subset g (Finsupp.single i ϱ), eventually_gt_atTop i] with d hd hi
  refine ⟨existsSupported_single_linForm hd.1 hi hx hle, ?_⟩
  have nice := eqvIs_add_one_mul h hG
  rw [inner__one_evens_eq_sum_eq_gt h hG hd.1 hd.2, Finsupp.sum_single_index rfl, ← hip _ (isUniform_linForm4 evens g i), inner__eq_inner_ (x _),
    ← inner__eq_inner__linForm nice.eqvIsEqvIsEqvIs (Finset.mem_range.2 hi) (hx.dependsOnRV (isUniform_linForm4 evens g i)), ← one_range_eq_range nice hd.1]
  rfl
theorem AtTopAndInner_.box {g : fn85 p j} {β β'} {u u' : W.M.F} (hu : AtTopAndInner_ G g β u) (hu' : AtTopAndInner_ G g β' u') :
    AtTopAndInner_ G g (β + β') (u ⊞₂ u') := by
  filter_upwards [hu, hu', within_and_support_subset g β, within_and_support_subset g β'] with d a a' b b'
  exact (existsSupported_add h hG b.1 b.2 b'.2 a.1 a'.1 a.2 a'.2).imp_right And.left
theorem AtTopAndInner_.smul {g : fn85 p j} {β} {u : W.M.F} (hu : AtTopAndInner_ G g β u) (c : ℝ≥0) : AtTopAndInner_ G g ((c : ℝ) • β) (c • u) :=
  hu.mono fun _ hd => ⟨existsSupported_smul hd.1 c, by rw [smul_eq_smul17, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, hd.2]⟩
theorem AtTopAndInner_.inclOf_mem_unit {g : fn85 p j} {β} {u : ℕ → W.M.F} (hu : ∀ i, AtTopAndInner_ G g β (u i)) (N : ℕ) : AtTopAndInner_ G g β (inclOf u N) := by
  filter_upwards [(eventually_all_finset (Finset.range (N + 1))).2 fun i _ => hu i, within_and_support_subset g β] with d a b
  have prec := existsSupported_inclOf (fun i => (hu i).exists.choose_spec.1.1)
    fun i hi => (a i (Finset.mem_range_succ_iff.2 hi)).1
  refine ⟨prec, le_antisymm (inner__one_le_inner_ h hG b.1 b.2 prec) ?_⟩
  have lower := (inclOf_mem u N).1 (one8 G d)
  rw [Finset.sum_congr rfl fun i hi => (inner__eq_inner_ _ _).trans (a i hi).2, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_succ, mul_div_cancel_left₀ _ (by positivity)] at lower
  exact lower.trans_eq (inner__eq_inner_ _ _)
theorem AtTopAndInner_.eq20 {g : fn85 p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, AtTopAndInner_ G g (β v) (z v)) (s) :
    AtTopAndInner_ G g (∑ v ∈ C, β v) (eqGtEq5 p C z s) := by
  filter_upwards [(eventually_all_finset C).2 hz, within_and_support_subset g (∑ v ∈ C, β v)] with d a b
  have prec := existsSupported_sum_mem_eqGt (fun v fn94 => (a v fn94).1) s
  refine ⟨prec, le_antisymm (inner__one_le_inner_ h hG b.1 b.2 prec) ?_⟩
  rw [inner__one_evens_sum h hG b.1, ← Finset.sum_congr rfl fun v fn94 => (a v fn94).2]
  exact sum_mem_inner__le_inner__eqGt _
theorem AtTopAndInner_.move {g : fn85 p j} {β} {u : W.M.F} (hu : AtTopAndInner_ G g β u) (g' : fn85 p j) :
    AtTopAndInner_ G (g' * g) β (fn258 _ evens g' • u) := by
  filter_upwards [hu, within_and_support_subset g β, carrierEqAbsAtTopSingle.within g', theoremUnit_unit_one_eq h hG g'] with d a b hg' fix
  refine ⟨existsSupported_mul_evens_smul b.1 b.2 hg' a.1, ?_⟩
  rw [← smul_eq_mul13, ← fix.1, theoremUnit_unit_eq_evens, inner_SmulEqInner_, inner_SmulEqInner_, a.2]
theorem AtTopAndInner_.congr {g g' : fn85 p j} {β β'} {u : W.M.F} (hu : AtTopAndInner_ G g β u) (e : fn151 W evens g β = fn151 W evens g' β') :
    AtTopAndInner_ G g' β' u := by
  obtain ⟨d, b, b'⟩ := ((within_and_support_subset g β).and (within_and_support_subset g' β')).exists
  obtain ⟨τ, flip⟩ := smul_evens_eq_eqGt W j d
  have e' : fn151 W eqGtMul g β = fn151 W eqGtMul g' β' := by rw [← flip g β b.1 b.2, e, flip g' β' b'.1 b'.2]
  simpa only [AtTopAndInner_, ExistsSupportedAndPred, e, e'] using hu
theorem evens_eq_evens (g g' : fn85 p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (absEqGt g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (absEqGt g' '' s'))
    (ϱ : ℝ≥0) (β : ℕ →₀ ℝ) (β' : ℕ →₀ ℝ) (hβ : ∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0)
    (hβ' : ∀ i, β' i = if i ∈ s' then (ϱ : ℝ) else 0) : fn151 W evens g β = fn151 W evens g' β' := by
  have ones : ∀ {s : Finset ℕ} {β : ℕ →₀ ℝ}, (∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0) →
      β = (ϱ : ℝ) • ∑ l ∈ s, Finsupp.single l 1 := fun hβ => Finsupp.ext fun i => by
    simp [hβ, Finsupp.single_apply]
  rw [ones hβ, ones hβ', smul_eq_smul17, smul_eq_smul17, sum_mem_single_one_eq_ofRV_eq, sum_mem_single_one_eq_ofRV_eq]
  refine congrArg _ (ofRV_eq_ofRV3 (fun _ _ statement_eq => funext fun i => factorsThru_linForm_eq_gt ?_ _ _ statement_eq)
    fun _ _ statement_eq => funext fun i => factorsThru_linForm_eq_gt ?_ _ _ statement_eq)
  exacts [e ▸ Submodule.subset_span ⟨i, i.2, rfl⟩, e ▸ Submodule.subset_span ⟨i, i.2, rfl⟩]
theorem zeroZero_closureAbs_and_isClosed (g : fn85 p j) : ZeroZero (closureAbsExistsTheoremModPSystem G g) ∧ IsClosed (closureAbsExistsTheoremModPSystem G g) :=
  ⟨ZeroZero.closure2 ⟨⟨0, zero_eq_zero24 (W := W) ▸ atTop_evens h hG g 0⟩, fun c _ ⟨_, hu⟩ => ⟨_, hu.smul h hG c⟩,
    fun _ ⟨_, hu⟩ _ ⟨_, hu'⟩ => ⟨_, hu.box h hG hu'⟩⟩, isClosed_closure⟩
variable (T : FinSystemZeroFbar (theoremUnitEq W j) (one8 G))
theorem dist_unit_eq_dist3 {g : fn85 p j} {u u' : W.M.F} (hu : u ∈ closureAbsExistsTheoremModPSystem G g) (hu' : u' ∈ closureAbsExistsTheoremModPSystem G g) :
    dist (T.eq53.unit2 u) (T.eq53.unit2 u') = dist u u' ∧ T.eq53.unit2 (u ⊞₂ u') = T.eq53.unit2 u ⊞₂ T.eq53.unit2 u' ∧
      inner_ (T.eq53.unit2 u) (T.eq53.unit2 u') = inner_ u u' := by
  have norm : ∀ x, nrm (T.eq53.unit2 x) = nrm x := fun x => (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ x x).2
  have subLe : LipschitzWith 1 T.eq53.unit2 := LipschitzWith.mk_one fun x y =>
    (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by
      have : inner_ x y ≤ inner_ (T.eq53.unit2 x) (T.eq53.unit2 y) := (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ x y).1
      rw [dist_pow_eq_pow_add, dist_pow_eq_pow_add, norm, norm]
      linarith)
  have cont := subLe.continuous
  have iso : dist (T.eq53.unit2 u) (T.eq53.unit2 u') = dist u u' := by
    have closed : IsClosed {q : W.M.F × W.M.F | dist (T.eq53.unit2 q.1) (T.eq53.unit2 q.2) = dist q.1 q.2} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    refine closed.closure_subset_iff.2 ?_ (closure_prod_eq.ge (Set.mk_mem_prod hu hu'))
    rintro ⟨x, x'⟩ ⟨⟨β, hx⟩, β', hx'⟩
    refine (T.dist_unit_eq_dist_and_unit_eq ?_).1
    filter_upwards [hx, hx', within_and_support_subset g β, within_and_support_subset g β'] with d a a' b b'
    exact (existsSupported_add h hG b.1 b.2 b'.2 a.1 a'.1 a.2 a'.2).2.2
  exact ⟨iso, eq312 subLe T.smul_eq_smul30 iso, by rw [inner_, inner_, norm, norm, iso]⟩
theorem unit_inclOf_eq_inclOf {g : fn85 p j} {u : ℕ → W.M.F} (hu : ∀ i, u i ∈ closureAbsExistsTheoremModPSystem G g) (N : ℕ) :
    T.eq53.unit2 (inclOf u N) = inclOf (fun i => T.eq53.unit2 (u i)) N :=
  inclOf_eq_inclOf_eq ((zeroZero_closureAbs_and_isClosed h hG g).1.isClosedConvex isClosed_closure) (fun _ hx _ hy => (dist_unit_eq_dist3 h hG T hx hy).1) hu N
theorem eqGt_eq_gt2 {g : fn85 p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, AtTopAndInner_ G g (β v) (z v)) (s) :
    T.eq53.unit2 (eqGtEq5 p C z s) = eqGtEq5 p C (fun v => T.eq53.unit2 (z v)) s := by
  refine T.bot C z s ?_
  filter_upwards [AtTopAndInner_.eq20 h hG C hz s, (eventually_all_finset C).2 hz, carrierEqAbsAtTopSingle.within g] with d a b hg
  rw [a.2, inner__one_evens_sum h hG hg, Finset.sum_congr rfl fun v fn94 => (b v fn94).2]

end CoreLib.ModP
