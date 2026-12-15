module

public import Arithmetic.CoreLib.ModP.ImageEqGtCoordIdxTheorem

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j d : ℕ}

namespace NSExistsSetZero
theorem coordIdx_evens_ne_coordIdx (q l l' : ℕ) : coordIdx q (evens l) ≠ coordIdx q (eqGtMul l') := fun e => by
  have : 2 * l = 2 * l' + 1 := congrArg Prod.snd e
  omega
theorem coordIdx_eqGt_not_mem_rangeImage {q : ℕ} (l : ℕ) : coordIdx q (eqGtMul l) ∉ rangeImageEq q evens d := fun h =>
  let ⟨l', _, e⟩ := Finset.mem_image.1 h
  coordIdx_evens_ne_coordIdx q l' l e
omit [Fact p.Prime] in
theorem permute_linForm_eq_gt_linForm_add_linForm {σ : Ren} (hσ : Struct5 p j d σ) {a : VecPow p j} (ha : a.support ⊆ Finset.range d) :
    permute σ (linFormEvensAbbrev a) = (fun ω => linFormEvensAbbrev a ω + linForm _ eqGtMul a ω) ∧ permute σ (linForm _ eqGtMul a) = linForm _ eqGtMul a := by
  have coords := fun l hl => hσ.2 l (Finset.mem_range.1 (ha hl))
  refine ⟨funext fun ω => Eq.trans ?_ Finset.sum_add_distrib, funext fun ω => ?_⟩
  · exact Finset.sum_congr rfl fun l hl => (congrArg (a l * ·) (congrFun (coords l hl).1 ω)).trans (mul_add _ _ _)
  · exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (coords l hl).2 ω)
omit [Fact p.Prime] in
theorem indep_linForm_basisVec_vecPow_coordsOn_pow {a : ℕ} {t : Finset ℕ} (ha : a ∉ t) : Indep (linFormEvensAbbrev (basisVec a : VecPow p j)) (coordsOn (imageEqGtCoordIdxTheorem (p ^ (j + 1)) evens t)) :=
  indep11 (dependsOn_linForm_imageEq_set evens (s := {a}) Finsupp.support_single_subset) (dependsOn_coordsOn_set_coordIdx _)
    (disjoint_imageEq (by simpa using ha))
theorem support_subset_and_eq (s : Finset ℕ) : ∃ β : ℕ →₀ ℝ, β.support ⊆ s ∧ ∀ i, β i = if i ∈ s then 1 else 0 :=
  ⟨Finsupp.onFinset s (fun i => if i ∈ s then 1 else 0) fun i => by simp, Finsupp.support_onFinset_subset,
    fun _ => rfl⟩

variable [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} (h : Struct39 p η l) {G : OmegaImpZMod W j} (hG : And3 D η l j G) {g : fn85 p j}
omit h hG in
theorem existsSupported2 {β : ℕ →₀ ℝ} {u : W.M.F} (hu : SupportedIn (rangeImageEq (p ^ (j + 1)) evens d) u)
    (hσ : ∀ σ, Struct5 p j d σ → σ • (u ⊞₂ fn151 W eqGtMul g β) = u ⊞₂ fn151 W eqGtMul g β) : ExistsSupportedAndPred d g β u :=
  ⟨⟨_, hu, coordIdx_eqGt_not_mem_rangeImage⟩, hu.pred5, hσ⟩
include h hG
theorem existsSupported_single_linForm (hg : carrierEqAbsAtTopSingle.Within g d) {i : ℕ} (hi : i < d) (c : Prop) [Decidable c] :
    ExistsSupportedAndPred d g (Finsupp.single i 1) (pointOf G c (linFormEvensAbbrev (absEqGt g i))) ∧
      inner_ (one8 G d) (pointOf G c (linFormEvensAbbrev (absEqGt g i))) = inner_ (one8 G d) (fn151 W evens g (Finsupp.single i 1)) := by
  have theta : ∀ ι, fn151 W ι g (Finsupp.single i 1) = ofRV W (linForm _ ι (absEqGt g i)) := fun ι => by
    rw [eq_bigSum_eq_gt ι g (s := {i}) fun i' => by simp [Finsupp.single_apply, eq_comm], bigSum_eq4]
  have u := isUniform_linForm_absEq2 g i
  have u' := isUniform_linForm_absEq eqGtMul g i
  have dep := fun ι => dependsOn_linForm_rangeImage_set ι (hg.2 i hi)
  refine ⟨existsSupported2 ((inPolar_pointOf_and_dependsOnRV h hG u).2.supportedIn5 (dep evens)) fun σ hσ => ?_, ?_⟩
  · have ind : Indep (linFormEvensAbbrev (absEqGt g i)) (linForm _ eqGtMul (absEqGt g i)) := indep11 (dep evens) (dep eqGtMul)
      (Finset.disjoint_right.2 fun n hn => by
        obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hn
        exact coordIdx_eqGt_not_mem_rangeImage l')
    rw [theta, smulEqSmul, (eqvIs_pointOf h hG).eqv σ _ u, smul_ofRV_eq_ofRV σ u'.1, (permute_linForm_eq_gt_linForm_add_linForm hσ (hg.2 i hi)).1,
      (permute_linForm_eq_gt_linForm_add_linForm hσ (hg.2 i hi)).2]
    exact pointOf_ofRV h hG _ _ (isUniform_paired_iff_isUniform.2 ⟨u, u', ind⟩)
  · have prod := fun y => inner__bigSum_eq_inner_ (Z := fun i => linFormEvensAbbrev (absEqGt g i)) (absEq_absEq g (Finset.range d))
      (fun i _ => inPolar_pointOf_and_dependsOnRV (c := i ∈ (∅ : Finset ℕ)) h hG (isUniform_linForm_absEq2 g i)) (Finset.mem_range.2 hi) (y := y)
    rw [theta, one_eq_bigSum_empty h hG hg, bigSum_eq_bigSum_range_eq_gt_pointOf, (prod _ (inPolar_pointOf h hG u)).1, (prod _ (inPolar_ofRV u (inPolar_pointOf_and_dependsOnRV h hG u))).1,
      inner__pointOf_eq_mul h hG u, inner__pointOf_ofRV_eq h hG u]
    simp
theorem existsSupported_bigSum_eq_gt (hg : carrierEqAbsAtTopSingle.Within g d) (c : ℕ → Prop) [DecidablePred c] {s : Finset ℕ} (hs : s ⊆ Finset.range d)
    {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) : ExistsSupportedAndPred d g β (bigSum s fun i => pointOf G (c i) (linFormEvensAbbrev (absEqGt g i))) ∧
      inner_ (one8 G d) (bigSum s fun i => pointOf G (c i) (linFormEvensAbbrev (absEqGt g i))) = inner_ (one8 G d) (fn151 W evens g β) := by
  induction s using Finset.induction_on generalizing β with
  | empty =>
    rw [eq_bigSum_eq_gt evens g hβ, bigSum_empty_eq_zero, bigSum_empty_eq_zero]
    refine ⟨existsSupported2 (zeroZero_abs_supportedIn_and _).1.zero fun σ _ => ?_, rfl⟩
    rw [eq_bigSum_eq_gt eqGtMul g hβ, bigSum_empty_eq_zero, zero_eq, smul_zero_eq_zero3]
  | insert a s ha ih =>
    obtain ⟨β', supp, hβ'⟩ := support_subset_and_eq s
    have hs' := (Finset.subset_insert a s).trans hs
    have x2 := hs (Finset.mem_insert_self a s)
    have e : β = Finsupp.single a 1 + β' := Finsupp.ext fun i => by
      rcases eq_or_ne i a with rfl | hi
      · simp [hβ, hβ', ha]
      · simp [hβ, hβ', hi]
    obtain ⟨p₁, i₁⟩ := existsSupported_single_linForm h hG hg (Finset.mem_range.1 x2) (c a)
    obtain ⟨p₂, i₂⟩ := ih hs' hβ'
    have := existsSupported_add h hG hg (Finsupp.support_single_subset.trans (by simpa using x2)) (supp.trans hs') p₁ p₂ i₁ i₂
    rw [(existsSet_eq_gt_pointOf h hG g _ c).insert2 ha, e]
    exact ⟨this.1, this.2.1⟩
theorem existsSupported_one_finOption_and {finOptionFin : Submodule (ZMod p) (Vec p)} (hB : finOptionFin ≤ firstCoords p d) (hg : carrierEqAbsAtTopSingle.Within g d) {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i < d then 1 else 0) {d' : ℕ} (hd : d ≤ d') :
    ExistsSupportedAndPred d' g β (one9 G finOptionFin d) ∧ inner_ (one8 G d') (one9 G finOptionFin d) = inner_ (one8 G d') (fn151 W evens g β) := by
  obtain ⟨k, s, ha⟩ := pred_finOption (j := j) hB
  have hβ' : ∀ i, β i = if i ∈ Finset.range d then 1 else 0 := by simpa using hβ
  have theta : ∀ ι, fn151 W ι g β = fn151 W ι k β := fun ι => by
    rw [eq_bigSum_eq_gt ι g hβ', eq_bigSum_eq_gt ι k hβ', ← ofRV_coordsOn_rangeImage_pow ι hg, ← ofRV_coordsOn_rangeImage_pow ι ha.1]
  rw [one_finOption_eq_bigSum h hG ha, ExistsSupportedAndPred, theta, theta]
  exact existsSupported_bigSum_eq_gt h hG (within2 ha.1 hd) (· ∈ s) (Finset.range_mono hd) hβ'
end NSExistsSetZero
open NSExistsSetZero

variable [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} (h : Struct39 p η l) {G : OmegaImpZMod W j} (hG : And3 D η l j G)
  {finOptionFin arg68 : Submodule (ZMod p) (Vec p)}
include h hG
theorem existsSupported_one_finOption_and_inner__one (hB : finOptionFin ≤ firstCoords p d) {g : fn85 p j} (hg : carrierEqAbsAtTopSingle.Within g d) (β : ℕ →₀ ℝ)
    (hβ : ∀ i, β i = if i < d then 1 else 0) :
    ExistsSupportedAndPred d g β (one9 G finOptionFin d) ∧ inner_ (one8 G d) (one9 G finOptionFin d) = inner_ (one8 G d) (fn151 W evens g β) :=
  existsSupported_one_finOption_and h hG hB hg hβ le_rfl
theorem inner__one_finOption_one_eq_inner__one (hB : finOptionFin ≤ firstCoords p d) (hB' : arg68 ≤ firstCoords p d) :
    inner_ (one8 G d) (one9 G finOptionFin d ⊞₂ one9 G arg68 d) = inner_ (one8 G d) (one9 G finOptionFin d) + inner_ (one8 G d) (one9 G arg68 d) := by
  obtain ⟨β, supp, hβ⟩ := support_subset_and_eq (Finset.range d)
  obtain ⟨p₁, i₁⟩ := existsSupported_one_finOption_and_inner__one h hG hB (aux437 d) β (by simpa using hβ)
  obtain ⟨p₂, i₂⟩ := existsSupported_one_finOption_and_inner__one h hG hB' (aux437 d) β (by simpa using hβ)
  exact (existsSupported_add h hG (aux437 d) supp supp p₁ p₂ i₁ i₂).2.2

theorem and_one_finOption {d₀ : ℕ} (hB : finOptionFin ≤ firstCoords p d₀) : And2 (one8 G) (one9 G finOptionFin) := by
  refine and8 (y := one9 G finOptionFin d₀) (y' := one8 G d₀) (eventually_atTop.2 ⟨d₀, fun d hd => ?_⟩)
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hd' := hB.trans (firstCoords_le_firstCoords hd)
    have mem := inPolar_pointOf_and_dependsOnRV (c := False) h hG (isUniform_linForm_absEq2 1 d)
    rw [pointOf_eq_add_one G not_false] at mem
    have zero : ∀ y : W.M.F, DependsOnRV (coordsOn (rangeImageEq (p ^ (j + 1)) evens d)) y → inner_ (G.up (j + 1) (linFormEvensAbbrev (basisVec d))) y = 0 :=
      fun y => inner__eq_zero8 (indep_linForm_basisVec_vecPow_coordsOn_pow Finset.notMem_range_self) mem.1 mem.2
    have f₁ := (zero_le_inner__one_of_inPolar_one h hG hd').2.1
    have f₂ := (zero_le_inner__one_of_inPolar_one h hG (bot_le (a := firstCoords p d))).2.1
    rw [← ih, ← one_bot_eq_one h hG, ← one_bot_eq_one h hG, one_finOption_add_one h hG hd', one_finOption_add_one h hG bot_le]
    refine jointMap_eq_jointMap _ _ _ ?_
    rw [zero _ f₁, zero _ f₂, zero _ ((zeroZero_abs_dependsOnRV_and _).1.box _ f₁ _ f₂), add_zero]
theorem and_one_eq_gt (g : fn85 p j) (i : ℕ) : And2 (one8 G) fun d => bigSumEqGt G g ((Finset.range d).erase i) := by
  refine and8 (y := 0) (y' := G.up (j + 1) (linFormEvensAbbrev (absEqGt g i))) ?_
  filter_upwards [carrierEqAbsAtTopSingle.within g, eventually_gt_atTop i] with d hg hi
  rw [one_eq_bigSum_empty h hG hg, bigSum_eq_bigSum_range_eq_gt_pointOf, (existsSet_eq_gt_pointOf h hG g _ _).erase (Finset.mem_range.2 hi),
    ← jointMap_eq_jointMap (bigSumEqGt G g ((Finset.range d).erase i)) 0 _ (by simp), zero_eq10]
  rfl

end CoreLib.ModP
