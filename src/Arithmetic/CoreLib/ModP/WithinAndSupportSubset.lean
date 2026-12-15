module

public import Arithmetic.CoreLib.ModP.EqvIsAddOneMul
import Arithmetic.CoreLib.ModP.InvFunPtEmb

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSEqvIsFlat
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ} {g g' : fn85 p j} {d : ℕ} {β β' : ℕ →₀ ℝ} {u u' : W.M.F}

theorem smul_eqGt_eq_eqGt_of_existsSupported_iff : ExistsSupportedAndPred d g β u ↔ ExistsSupportedInAnd p j u ∧
    MetricCone.Struct39 (ofRV W (coordsOn (rangeImageEq (p ^ (j + 1)) evens d))) (leSubTopDef W (rangeImageEq (p ^ (j + 1)) evens d)) u ∧
    ∀ σ, RenamingOneBoth (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ fn151 W eqGtMul g β) = u ⊞₂ fn151 W eqGtMul g β := by
  simp only [ExistsSupportedAndPred, struct_iff_renamingOne_pow]
  exact and_congr_right fun _ => and_congr_left' ((opposite_ofRV_coordsOn_leSub _).eq_pred_iff u)

theorem mem_supportedIn_and_coordIdx {τ : Type} {s : Finset τ} {z : τ → W.M.F} (h : ∀ i ∈ s, ExistsSupportedInAnd p j (z i)) :
    ∃ I, (∀ i ∈ s, SupportedIn I (z i)) ∧ ∀ l, coordIdx (p ^ (j + 1)) (eqGtMul l) ∉ I := by
  choose! I on off using h
  exact ⟨s.biUnion I, fun i hi => (on i hi).mono (Finset.subset_biUnion_of_mem I hi),
    fun l hl => let ⟨i, hi, mem⟩ := Finset.mem_biUnion.1 hl; off i hi l mem⟩

omit [Fact p.Prime] in
theorem within_and_support_subset (g : fn85 p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, carrierEqAbsAtTopSingle.Within g d ∧ β.support ⊆ Finset.range d :=
  (carrierEqAbsAtTopSingle.within g).and ((eventually_gt_atTop (β.support.sup id)).mono fun _ h _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt h))

theorem existsSupported_mul_evens_smul (hg : carrierEqAbsAtTopSingle.Within g d) (hβ : β.support ⊆ Finset.range d) (hg' : carrierEqAbsAtTopSingle.Within g' d) (hu : ExistsSupportedAndPred d g β u) :
    ExistsSupportedAndPred d (g' * g) β (fn258 _ evens g' • u) := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := smul_eqGt_eq_eqGt_of_existsSupported_iff.1 hu
  have eq_gt_eq_gt2 := renaming_one_rangeImage evens (le202 p j) hg'
  refine smul_eqGt_eq_eqGt_of_existsSupported_iff.2 ⟨⟨I ∪ rangeImageEq _ evens d, (on.mono Finset.subset_union_left).renaming
    (eq_gt_eq_gt2.mono Finset.subset_union_right), fun l hl => (Finset.mem_union.1 hl).elim (off l) (coordIdx_eqGt_not_mem_rangeImage_evens d l)⟩, ?_,
    fun σ hσ => ?_⟩
  · rwa [MetricCone.Struct39, ← inner_SmulEqInner_ (fn258 _ evens g'), ← inner_SmulEqInner_ (fn258 _ evens g') u, (smul_ofRV_coordsOn_eq eq_gt_eq_gt2).1, (smul_ofRV_coordsOn_eq eq_gt_eq_gt2).2] at par
  · have both : fn258 _ evens g' • u ⊞₂ fn151 W eqGtMul (g' * g) β =
        (fn258 _ evens g' * fn258 _ eqGtMul g') • (u ⊞₂ fn151 W eqGtMul g β) := by
      have supp : SupportedIn (rangeImageEq (p ^ (j + 1)) eqGtMul d) (fn151 W eqGtMul (g' * g) β) := smul_eq_mul13 (W := W) g' ▸
        (supportedIn_rangeImage_pow_add hg hβ).renaming (renaming_one_rangeImage eqGtMul (le202 p j) hg')
      rw [smulEqSmul, mul_smul, mul_smul, smul_eq7 on off, smul_eq_mul13, supp _ _ eq_gt_eq_gt2 (disjoint_rangeImage_evens_rangeImage d d).symm]
    rw [both, ← mul_smul, hσ.eq562 (le202 p j) hg', mul_smul, fix σ hσ]

variable [W.IsDense]
theorem mem_pred_eqGt (h : ExistsSupportedInAnd p j u) (g : fn85 p j) : u ∈ Pred51 W eqGtMul g :=
  let ⟨_, on, off⟩ := h
  mem_pred3 on off g
theorem struct_ofRV_coordsOn_leSub2 {I J : Finset CoordIdx} (h : SupportedIn I u) (hd : Disjoint J I) :
    MetricCone.Struct39 (ofRV W (coordsOn J)) (leSubTopDef W J) u :=
  ((opposite_ofRV_coordsOn_leSub J).eq_pred_iff u).1 fun t => pred_ofRV_coordsOn_leSub2 (h.offPart hd t)
theorem existsSupported2 (h : SupportedIn (rangeImageEq (p ^ (j + 1)) evens d) u)
    (fix : ∀ σ, RenamingOneBoth (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ fn151 W eqGtMul g β) = u ⊞₂ fn151 W eqGtMul g β) :
    ExistsSupportedAndPred d g β u :=
  smul_eqGt_eq_eqGt_of_existsSupported_iff.2 ⟨⟨_, h, coordIdx_eqGt_not_mem_rangeImage_evens d⟩, ((opposite_ofRV_coordsOn_leSub _).eq_pred_iff u).1 h.pred5, fix⟩

theorem inner__evens_one_range {x : OmegaImpZMod W (j + 1)} {m : ℝ} (hx : EqvIsFlatOfRV x m) (hg : carrierEqAbsAtTopSingle.Within g d) (hβ : β.support ⊆ Finset.range d)
    (hu : ExistsSupportedAndPred d g β u) : inner_ (V evens x 1 (Finset.range d)) u ≤ (β.sum fun _ b => b) * m := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := smul_eqGt_eq_eqGt_of_existsSupported_iff.1 hu
  obtain ⟨σ, hσ⟩ := renamingOne (le202 p j) (Finset.range d)
  have level := struct_pred_eq_gt (W := W) eqGtMul g β
  have aux25 := mem_pred3 on off g
  have s3 : SupportedIn (rangeImageEq _ evens d) (V evens x 1 (Finset.range d)) := one_range_eq_range hx hg ▸ supportedIn_rangeImage_pow_add_one_range hx.eqvIsEqvIsEqvIs.eqv hg
  have s4 : SupportedIn (rangeImageEq _ eqGtMul d) (V eqGtMul x g (Finset.range d)) := supportedIn_rangeImage_pow_add_one_range hx.eqvIsEqvIsEqvIs.eqv hg
  have x2 := supportedIn_rangeImage_pow_add (W := W) (ι := eqGtMul) hg hβ
  have h₁ : inner_ (V evens x 1 (Finset.range d)) u = inner_ (σ • V evens x 1 (Finset.range d)) (u ⊞₂ fn151 W eqGtMul g β) := by
    rw [← fix σ hσ, inner_SmulEqInner_, level.inner__add_inner__inner_ aux25 (mem_pred3 s3 (coordIdx_eqGt_not_mem_rangeImage_evens d) g),
      inner__eq_zero22 (disjoint_rangeImage_evens_rangeImage d d) (inPolar11 hx.eqvIsEqvIsEqvIs) s3 x2, add_zero]
  have h₂ := inner__add_inner__inner_ (u ⊞₂ fn151 W eqGtMul g β) (σ • V evens x 1 (Finset.range d)) (ofRV W (coordsOn (rangeImageEq (p ^ (j + 1)) evens d)))
  rw [smul_evens_one_range hx hσ, one_range_eq_range (ι := eqGtMul) hx hg, MetricCone.Struct39.inner__add_inner__inner_ (opposite_ofRV_coordsOn_leSub _) (struct_ofRV_coordsOn_leSub2 s4 (disjoint_rangeImage_evens_rangeImage d d))
    (par.box (opposite_ofRV_coordsOn_leSub _) (struct_ofRV_coordsOn_leSub2 x2 (disjoint_rangeImage_evens_rangeImage d d)))] at h₂
  have h₃ : inner_ (V eqGtMul x g (Finset.range d)) (u ⊞₂ fn151 W eqGtMul g β) = (β.sum fun _ b => b) * m := by
    rw [level.inner__add_inner__inner_ aux25 (mem_pred5 hx.eqvIsEqvIsEqvIs.eqv), inner__eq_zero22 (disjoint_rangeImage off d).symm (inPolar11 hx.eqvIsEqvIsEqvIs) s4 on, zero_add,
      inner__eq_sum_eq hx hβ]
  rw [h₁, ← h₃, inner__eq_inner_, inner__eq_inner_ (V eqGtMul x g _)]
  linarith

theorem existsSupported_add (hu : ExistsSupportedAndPred d g β u) (hu' : ExistsSupportedAndPred d g β' u') : ExistsSupportedAndPred d g (β + β') (u ⊞₂ u') := by
  obtain ⟨off, par, fix⟩ := smul_eqGt_eq_eqGt_of_existsSupported_iff.1 hu
  obtain ⟨x2, par', fix'⟩ := smul_eqGt_eq_eqGt_of_existsSupported_iff.1 hu'
  refine smul_eqGt_eq_eqGt_of_existsSupported_iff.2 ⟨?_, par.box (opposite_ofRV_coordsOn_leSub _) par', fun σ hσ => ?_⟩
  · obtain ⟨I, on, hI⟩ := off
    obtain ⟨I', field137, hI'⟩ := x2
    exact ⟨I ∪ I', (zeroZero_abs_supportedIn_and _).1.box _ (on.mono Finset.subset_union_left) _ (field137.mono Finset.subset_union_right),
      fun l hl => (Finset.mem_union.1 hl).elim (hI l) (hI' l)⟩
  · rw [add_eq16, ← (struct_pred_eq_gt eqGtMul g β).eq532 zeroZero_pred (struct_pred_eq_gt eqGtMul g β') (mem_pred_eqGt off g)
      (mem_pred_eqGt x2 g), smulEqSmul, fix σ hσ, fix' σ hσ]

theorem existsSupported_smul (hu : ExistsSupportedAndPred d g β u) (c : ℝ≥0) : ExistsSupportedAndPred d g ((c : ℝ) • β) (c • u) := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := smul_eqGt_eq_eqGt_of_existsSupported_iff.1 hu
  refine smul_eqGt_eq_eqGt_of_existsSupported_iff.2 ⟨⟨I, (zeroZero_abs_supportedIn_and I).1.smul c u on, off⟩, par.smul c, fun σ hσ => ?_⟩
  rw [smul_eq_smul17, ← smul_eq_smul, smul_comm, fix σ hσ]

theorem existsSupported_inclOf {z : ℕ → W.M.F} {N : ℕ} (off : ∀ i, ExistsSupportedInAnd p j (z i)) (hz : ∀ i ≤ N, ExistsSupportedAndPred d g β (z i)) :
    ExistsSupportedAndPred d g β (inclOf z N) := by
  have mem := fun (z : ℕ → W.M.F) {𝒦} (h : ZeroZero 𝒦 ∧ IsClosed 𝒦) => (inclOf_mem z N).2.2.2 𝒦 (h.1.isClosedConvex h.2)
  obtain ⟨I, on, hI⟩ := mem_supportedIn_and_coordIdx (s := Finset.Iic N) fun i _ => off i
  refine smul_eqGt_eq_eqGt_of_existsSupported_iff.2 ⟨⟨I, mem z (zeroZero_abs_supportedIn_and I) fun i hi => on i (Finset.mem_Iic.2 hi), hI⟩,
    (inclOf_mem z N).2.2.2 _ (isClosedConvex_abs_struct (opposite_ofRV_coordsOn_leSub _)) fun i hi => (smul_eqGt_eq_eqGt_of_existsSupported_iff.1 (hz i hi)).2.1, fun σ hσ => ?_⟩
  rw [(struct_pred_eq_gt eqGtMul g β).inclOf_eq_inclOf_eq_gt fun i => mem_pred_eqGt (off i) g]
  exact mem _ (zeroZero_abs_mem_smul {σ}) (fun i hi _ e => e ▸ (smul_eqGt_eq_eqGt_of_existsSupported_iff.1 (hz i hi)).2.2 σ hσ) σ rfl

theorem struct_pred_sum_mem {τ : Type} (ι : ℕ ↪ ℕ) (g : fn85 p j) (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    Struct61 (Pred51 W ι g) (fn151 W ι g (∑ v ∈ C, β v))
      fun z => ∑ v ∈ C, (β v).sum fun l b => b * inner_ z ((coordIdxPowAdd ι g l).top W) :=
  (struct_pred_eq_gt ι g _).congr fun _ _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm

theorem existsSupported_sum_mem_eqGt {C : Finset (OnePoint (ZMod p))} {β : OnePoint (ZMod p) → ℕ →₀ ℝ} {z : OnePoint (ZMod p) → W.M.F}
    (hz : ∀ v ∈ C, ExistsSupportedAndPred d g (β v) (z v)) (s) : ExistsSupportedAndPred d g (∑ v ∈ C, β v) (eqGtEq5 p C z s) := by
  obtain ⟨I, on, hI⟩ := mem_supportedIn_and_coordIdx fun v fn94 => (hz v fn94).1
  refine smul_eqGt_eq_eqGt_of_existsSupported_iff.2 ⟨⟨I, fun a I' ha hd => ?_, hI⟩,
    (eqGt_eqGt_eq_gt (opposite_ofRV_coordsOn_leSub _) fun v fn94 => (smul_eqGt_eq_eqGt_of_existsSupported_iff.1 (hz v fn94)).2.1).1, fun σ hσ => ?_⟩
  · rw [smul_eqGt_eq_eqGt_eq_gt_smul]
    exact eqGt_eq_eqGt8 fun v fn94 => on v fn94 a I' ha hd
  · rw [← eqGt_eq_gt_eq_eqGt zeroZero_pred (fun v fn94 => mem_pred3 (on v fn94) hI g) (fun v => struct_pred_eq_gt eqGtMul g (β v))
      (struct_pred_sum_mem eqGtMul g C β), smul_eqGt_eq_eqGt_eq_gt_smul]
    exact eqGt_eq_eqGt8 fun v fn94 => (smul_eqGt_eq_eqGt_of_existsSupported_iff.1 (hz v fn94)).2.2 σ hσ

theorem existsSupported_zero (h : ExistsSupportedInAndCoordIdxPow p j u) : ExistsSupportedAndPred d g 0 u := by
  obtain ⟨I, on, off⟩ := h
  refine smul_eqGt_eq_eqGt_of_existsSupported_iff.2 ⟨⟨I, on, fun l => off _⟩, struct_ofRV_coordsOn_leSub2 on (disjoint_rangeImage (fun l => off _) d).symm, fun σ hσ => ?_⟩
  rw [zero_eq_zero24, zero_eq]
  refine on σ _ hσ.1 (Finset.disjoint_right.2 fun n hn => ?_)
  obtain ⟨l, -, rfl | rfl⟩ := mem_both_iff_exists.1 hn <;> exact off _

theorem existsSupported_single_linForm (hg : carrierEqAbsAtTopSingle.Within g d) {i : ℕ} (hi : i < d) {x : OmegaImpZMod W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • ofRV W E) : ExistsSupportedAndPred d g (Finsupp.single i ϱ) (x (linFormAbsEqTheorem evens g i)) := by
  have x2 := dependsOn_linForm_rangeImage_set evens (hg.2 i hi)
  have isUniform : IsUniform (paired (linFormAbsEqTheorem evens g i) (linFormAbsEqTheorem eqGtMul g i)) := isUniform_paired_iff_isUniform.2 ⟨isUniform_linForm4 evens g i, isUniform_linForm4 eqGtMul g i,
    indep11 x2 (dependsOn_linForm_rangeImage_set eqGtMul (hg.2 i hi)) (disjoint_rangeImage_evens_rangeImage d d)⟩
  refine existsSupported2 ((hx.dependsOnRV (isUniform_linForm4 evens g i)).supportedIn5 x2) fun σ hσ => ?_
  rw [single_eq_smul_ofRV, smulEqSmul, hx _ _ (isUniform_linForm4 evens g i), smul_comm, smul_ofRV_eq_ofRV _ (isUniform_linForm4 eqGtMul g i).1,
    hσ.permute_linForm_evens_eq (hg.2 i hi), hσ.permute_linForm_eqGt_eq (hg.2 i hi)]
  exact hle _ _ isUniform

theorem existsSupported_evens (hg : carrierEqAbsAtTopSingle.Within g d) (hβ : β.support ⊆ Finset.range d) : ExistsSupportedAndPred d g β (fn151 W evens g β) := by
  have add : ∀ a b, ExistsSupportedAndPred d g a (fn151 W evens g a) → ExistsSupportedAndPred d g b (fn151 W evens g b) →
      ExistsSupportedAndPred d g (a + b) (fn151 W evens g (a + b)) := fun a b ha hb => add_eq16 (W := W) ▸ existsSupported_add ha hb
  have zero : ExistsSupportedAndPred d g 0 (fn151 W evens g 0) :=
    existsSupported_zero ⟨∅, fun a _ _ _ => by rw [zero_eq_zero24, smul_zero_eq_zero3], fun _ => Finset.notMem_empty _⟩
  have pos : ∀ l < d, ∀ c : ℝ≥0, ExistsSupportedAndPred d g (Finsupp.single l c) (fn151 W evens g (Finsupp.single l c)) := fun l hl c => by
    rw [single_eq_smul_ofRV]
    exact existsSupported_single_linForm hg hl (x := fun E => c • ofRV W E) (fun a E hE => by rw [smul_comm, smul_ofRV_eq_ofRV a hE.1]) (ofRV_omega_imp_ofRV.smul c)
  have neg : ExistsSupportedAndPred d g (∑ l ∈ Finset.range d, Finsupp.single l (-1))
      (fn151 W evens g (∑ l ∈ Finset.range d, Finsupp.single l (-1))) := by
    rw [(sum_mem_range_single hg).2]
    refine existsSupported2 (by simpa [Struct4.Supported, Struct4.sub6, Struct4.oneEq] using (Struct4.oneEq _).supported_top.2) fun σ hσ => ?_
    rw [(sum_mem_range_single hg).2, ← leSub_union_eq_leSub (disjoint_rangeImage_evens_rangeImage d d)]
    exact (smul_ofRV_coordsOn_eq hσ.1).2
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, ∀ l, 0 ≤ β l + c := by
    obtain ⟨c, hc⟩ := β.finite_range.bddBelow
    exact ⟨(-c).toNNReal, fun l => by linarith [hc ⟨l, rfl⟩, Real.le_coe_toNNReal (-c)]⟩
  have split : β = ∑ l ∈ Finset.range d, Finsupp.single l (β l + c) +
      (c : ℝ) • ∑ l ∈ Finset.range d, Finsupp.single l (-1) := by
    ext l
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with hl
    · simp
    · simpa using Finsupp.notMem_support_iff.1 fun h => hl (hβ h)
  rw [split]
  exact add _ _ (Finset.sum_induction _ (fun a => ExistsSupportedAndPred d g a (fn151 W evens g a)) add zero
    fun l hl => pos l (Finset.mem_range.1 hl) ⟨_, hc l⟩) (smul_eq_smul17 (W := W) c ▸ existsSupported_smul neg c)

end CoreLib.ModP.NSEqvIsFlat
