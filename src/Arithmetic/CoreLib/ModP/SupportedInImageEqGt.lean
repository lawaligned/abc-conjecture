module

public import Arithmetic.CoreLib.ModP.PredOneFirstBigSumAdd

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ}

namespace NSExistsSetZero
private def bigSumEqGtPointOfNe (D : ImpGeZeroImpOmega W) (η l : ℝ) (G : OmegaImpZMod W j) (g : fn85 p j) (i : ℕ) (t : Finset ℕ) : W.M.F :=
  (bigSum t (fun a => pointOf G (a ≠ i) (linFormEvensAbbrev (absEqGt g a))) ⊞₂ bigSum t fun a => divZCompDef D η l j (linFormEvensAbbrev (absEqGt 1 a))) ⊞₂
    leSubTopDef W (imageEqGtCoordIdxTheorem (p ^ (j + 1)) evens t)

variable [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} (h : Struct39 p η l) {G : OmegaImpZMod W j} (hG : And3 D η l j G) {g : fn85 p j}
  {i : ℕ} {t : Finset ℕ}
include h hG
private theorem dependsOnRV_coordsOn_imageEq_pow (hg : ∀ a, (absEqGt g a).support ⊆ {a, i}) (hi : i ∈ t) :
    DependsOnRV (coordsOn (imageEqGtCoordIdxTheorem (p ^ (j + 1)) evens t)) (bigSum t fun a => pointOf G (a ≠ i) (linFormEvensAbbrev (absEqGt g a))) ∧
      DependsOnRV (coordsOn (imageEqGtCoordIdxTheorem (p ^ (j + 1)) evens t)) (bigSum t fun a => divZCompDef D η l j (linFormEvensAbbrev (absEqGt 1 a))) :=
  ⟨(inPolar_bigSum_eq_gt h hG g t _ fun a ha => (hg a).trans (Finset.insert_subset ha (by simpa using hi))).2,
    (inPolar_bigSum_eq_gt_divZ_linForm_absEq h hG 1 t fun _ ha => Finsupp.support_single_subset.trans (by simpa using ha)).2⟩
private theorem supportedIn_imageEq_pow_add (hg : ∀ a, (absEqGt g a).support ⊆ {a, i}) (hi : i ∈ t) :
    SupportedIn (imageEqGtCoordIdxTheorem (p ^ (j + 1)) evens t) (bigSumEqGtPointOfNe D η l G g i t) :=
  have cone := (zeroZero_abs_supportedIn_and (X := W.M.F) (imageEqGtCoordIdxTheorem (p ^ (j + 1)) evens t)).1
  cone.box _ (cone.box _ ((dependsOnRV_coordsOn_imageEq_pow h hG hg hi).1.supportedIn5 (dependsOn_coordsOn_set_coordIdx _)) _
    ((dependsOnRV_coordsOn_imageEq_pow h hG hg hi).2.supportedIn5 (dependsOn_coordsOn_set_coordIdx _))) _ (oneEq_sub_eq_leSub2 (W := W) _ ▸ oneEq_supported_iff_supportedIn.1 (Struct4.supported_top _).2)
private theorem bigSum_insert_eq_bigSum2 (hg : ∀ a, (absEqGt g a).support ⊆ {a, i}) (hi : i ∈ t) {a : ℕ} (ha : a ∉ t)
    (e : absEqGt g a = basisVec a) : bigSumEqGtPointOfNe D η l G g i (insert a t) = bigSumEqGtPointOfNe D η l G g i t := by
  obtain ⟨f₁, f₂⟩ := dependsOnRV_coordsOn_imageEq_pow h hG hg hi
  have u : IsUniform (linFormEvensAbbrev (basisVec a : VecPow p j)) := isUniform_linForm_absEq2 1 a
  have x2 := inPolar_ofRVP_divZ h hG u
  have flat : ExistsSetZeroMem (insert a t) fun a => divZCompDef D η l j (linFormEvensAbbrev (absEqGt 1 a)) :=
    existsSet (Z := fun a => linFormEvensAbbrev (absEqGt 1 a)) (absEq_absEq 1 _) fun a _ => inPolar_divZ_and_dependsOnRV h hG (isUniform_linForm_absEq2 1 a)
  have top : ofRV W (linFormEvensAbbrev (basisVec a : VecPow p j)) = ofRV W (coordsOn (imageEqGtCoordIdxTheorem (p ^ (j + 1)) evens {a})) := by
    rw [ofRV_coordsOn_imageEq_eq, bigSum_eq4, linFormEvensAbbrev, linForm_single_one_eq, ← (oneEq_coordIdx_coordOf (le202 p j) _).top, oneEq_top_eq_ofRV]
  have names : imageEqGtCoordIdxTheorem (p ^ (j + 1)) evens (insert a t) = imageEqGtCoordIdxTheorem (p ^ (j + 1)) evens t ∪ imageEqGtCoordIdxTheorem (p ^ (j + 1)) evens {a} := by
    rw [← Finset.image_union, Finset.union_comm, ← Finset.insert_eq]
  have x3 := (((zeroZero_abs_dependsOnRV_and _).1.box _ f₁ _ f₂).supportedIn5 (dependsOn_coordsOn_set_coordIdx _)).mono (names.ge.trans' Finset.subset_union_left)
  have x4 := ((dependsOnRV_ofRV (W := W) ⟨_, dependsOn_coordsOn_set_coordIdx _⟩).supportedIn5 (dependsOn_coordsOn_set_coordIdx _)).mono
    (names.ge.trans' Finset.subset_union_right)
  rw [bigSumEqGtPointOfNe, bigSumEqGtPointOfNe, (existsSet_eq_gt_pointOf h hG g _ (· ≠ i)).insert2 ha, flat.insert2 ha,
    pointOf_eq_ofRVP G (c := a ≠ i) fun e => ha (e ▸ hi), e,
    show absEqGt (1 : fn85 p j) a = basisVec a from rfl,
    (dist_pow_eq_dist4 (indep_linForm_basisVec_vecPow_coordsOn_pow ha) x2.inPolar x2.inPolar2 x2.box x2.fix x2.fix' f₁ f₂).2.2, hG.ofRVP_divZ_eq_ofRV h u, top,
    eq70 (ofRV W _), ← leSub_eq_leSub2 x3 x4, names, ← leSub_eq_ofRV_leSub_union (disjoint_imageEq (by simpa using ha))]
private theorem bigSum_eq_bigSum (hg : ∀ a, (absEqGt g a).support ⊆ {a, i}) (hi : i ∈ t) (e : ∀ a ∉ t, absEqGt g a = basisVec a)
    {t' : Finset ℕ} (ht : t ⊆ t') : bigSumEqGtPointOfNe D η l G g i t' = bigSumEqGtPointOfNe D η l G g i t := by
  rw [← Finset.union_eq_right.2 ht]
  clear ht
  induction t' using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert a r _ ih =>
    rw [Finset.union_insert]
    by_cases ha : a ∈ t ∪ r
    · rw [Finset.insert_eq_of_mem ha, ih]
    · rw [bigSum_insert_eq_bigSum2 h hG hg (Finset.mem_union_left r hi) ha (e a fun ha' => ha (Finset.mem_union_left r ha')), ih]

private theorem kerFirst_one_eq_bigSum {φ : Covec p} (hφ : IsFinCovec p φ) : ∃ (g : fn85 p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ a, a ∈ t ↔ φ (Finsupp.single a 1) ≠ 0) ∧ absEqGt g i = basisVec i ∧ (∀ a, (absEqGt g a).support ⊆ {a, i}) ∧
    ∀ d, (∀ a, d ≤ a → φ (Finsupp.single a 1) = 0) → kerFirstCoordsDef D η l G 1 φ d = bigSumEqGtPointOfNe D η l G g i t := by
  obtain ⟨g, i, t, hi, ht, off, self, supp, ad⟩ := pred_range_erase_ker (j := j) hφ
  refine ⟨g, i, t, hi, ht, self, supp, fun d hd => ?_⟩
  have sub : t ⊆ Finset.range d := fun a ha => Finset.mem_range.2 (lt_of_not_ge fun hda => (ht a).1 ha (hd a hda))
  have z : one9 G (LinearMap.ker φ ⊓ firstCoords p d) d = bigSum (Finset.range d) fun a => pointOf G (a ≠ i) (linFormEvensAbbrev (absEqGt g a)) :=
    (one_finOption_eq_bigSum h hG (ad d sub)).trans (bigSum_eq_bigSum4 fun a ha => if_congr (by simp [ha]) rfl rfl)
  obtain ⟨f₁, f₂⟩ := dependsOnRV_coordsOn_imageEq_pow h hG supp (sub hi)
  rw [← bigSum_eq_bigSum h hG supp hi off sub, kerFirstCoordsDef, z, bigSumRangeEqGtDivZ, bigSumEqGtPointOfNe]
  exact leSub_eq_leSub2 (f₁.supportedIn5 (dependsOn_coordsOn_set_coordIdx _)) (f₂.supportedIn5 (dependsOn_coordsOn_set_coordIdx _))
end NSExistsSetZero
open NSExistsSetZero

variable [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} (h : Struct39 p η l) {G : OmegaImpZMod W j} (hG : And3 D η l j G) {d : ℕ}
include h hG
variable {φ : Covec p} (hφ : IsFinCovec p φ)
include hφ
theorem existsLe_eq_kerFirst_one (hd : ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0) : existsLeImp D η l G φ = kerFirstCoordsDef D η l G 1 φ d := by
  obtain ⟨g, i, t, -, -, -, -, e⟩ := kerFirst_one_eq_bigSum h hG hφ
  have ex : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 := ⟨d, hd⟩
  rw [existsLeImp, dite_eq_left ex, e _ ex.choose_spec, e d hd]
theorem supportedIn_image_eq_gt : InPolar (existsLeImp D η l G φ) ∧ ∀ s : Finset ℕ, (∀ i ∉ s, φ (Finsupp.single i 1) = 0) →
    SupportedIn (s.image fun i => coordIdx (p ^ (j + 1)) (evens i)) (existsLeImp D η l G φ) := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 hφ.2
  rw [existsLe_eq_kerFirst_one h hG hφ hd]
  refine ⟨?_, fun s hs => ?_⟩
  · obtain ⟨opposite2, inPolar, on, pred5, -⟩ := pred_oneFirst_bigSum_add h hG (aux437 d)
    simpa [kerFirstCoordsDef] using (inPolar_smul_and_inPolar opposite2 ⟨(zero_le_inner__one_of_inPolar_one h hG le_rfl).1, _, supportedIn_rangeImage_pow_add_one_evens_one h hG le_rfl⟩ ⟨inPolar, _, on⟩
      (zero_le_inner__one_of_inPolar_one h hG inf_le_right).1 (pred5 (LinearMap.ker φ ⊓ firstCoords p d) d inf_le_right le_rfl) 1).2
  · obtain ⟨g, i, t, hi, ht, -, supp, e⟩ := kerFirst_one_eq_bigSum h hG hφ
    rw [e d hd]
    exact (supportedIn_imageEq_pow_add h hG supp hi).mono (Finset.image_subset_image fun a ha => not_not.1 (mt (hs a) ((ht a).1 ha)))
theorem inner__one_existsLe_eq : ∀ᶠ d in atTop, inner_ (one8 G d) (existsLeImp D η l G φ) = 0 := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  obtain ⟨opposite2, -, -, pred5, -⟩ := pred_oneFirst_bigSum_add h hG (aux437 d)
  have par : ∀ finOptionFin ≤ firstCoords p d, MetricCone.Struct39 (bigSumRangeEqGtDivZ D η l 1 d) (oneFirstCoordsDef G d) (one9 G finOptionFin d) := fun finOptionFin hB =>
    MetricCone.Struct39.symm ((opposite2.eq_pred_iff _).1 (pred5 finOptionFin d hB le_rfl))
  have bot := par ⊥ bot_le
  rw [existsLe_eq_kerFirst_one h hG hφ fun i hi => hd₀ i (hd.trans hi), kerFirstCoordsDef, ← one_bot_eq_one h hG,
    MetricCone.Struct39.inner__add_inner__inner_ ((eq70 _ _).trans opposite2) (par _ inf_le_right) bot, (inner__one_finOption_one_eq_mul_logRatio h hG bot_le inf_le_right).1]
  rw [MetricCone.Struct39, oneFirstCoordsDef, (inner__one_finOption_one_eq_mul_logRatio h hG bot_le le_rfl).1] at bot
  rw [bot_inf_eq] at bot ⊢
  linarith
omit hφ in
theorem existsLe_lapply_eq_add (i : ℕ) : existsLeImp D η l G (Finsupp.lapply i) =
    G.up (j + 1) (linFormEvensAbbrev (basisVec i)) ⊞₂ (divZCompDef D η l j (linFormEvensAbbrev (basisVec i)) ⊞₂ (coordIdxPowAdd evens (1 : fn85 p j) i).sub6 W) := by
  have val : ∀ a, (Finsupp.lapply i : Covec p) (Finsupp.single a 1) ≠ 0 ↔ a = i := fun a => by
    simp [Finsupp.single_apply]
  have field35 : ∀ a, i + 1 ≤ a → (Finsupp.lapply i : Covec p) (Finsupp.single a 1) = 0 := fun a ha =>
    not_not.1 (mt (val a).1 (by omega))
  have hφ : IsFinCovec p (Finsupp.lapply i) :=
    ⟨fun e => (val i).2 rfl (by rw [e, LinearMap.zero_apply]), eventually_atTop.2 ⟨i + 1, field35⟩⟩
  obtain ⟨g, i', t, hi, ht, self, supp, e⟩ := kerFirst_one_eq_bigSum h hG hφ
  obtain rfl : i' = i := (val i').1 ((ht i').1 hi)
  obtain rfl : t = {i'} := Finset.ext fun a => by rw [ht, val, Finset.mem_singleton]
  obtain ⟨f₁, f₂⟩ := dependsOnRV_coordsOn_imageEq_pow h hG supp hi
  rw [existsLe_eq_kerFirst_one h hG hφ field35, e _ field35, bigSumEqGtPointOfNe, ← leSub_eq_leSub2 (f₁.supportedIn5 (dependsOn_coordsOn_set_coordIdx _)) (f₂.supportedIn5 (dependsOn_coordsOn_set_coordIdx _)),
    bigSum_eq4, bigSum_eq4, pointOf_eq_add_one G (by simp), self, imageEqGtCoordIdxTheorem, Finset.image_singleton, Struct4.sub6, coordIdxPowAdd, map_one,
    one_smul]
  rfl

end CoreLib.ModP
