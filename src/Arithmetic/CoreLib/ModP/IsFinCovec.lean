module

public import Arithmetic.CoreLib.ModP.OfRVTheoremCovec

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
namespace NSEq16
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {ι : ℕ ↪ ℕ}

theorem Eq5.mono {s t : Finset ℕ} {φ : Covec p} (h : Eq5 s φ) (hst : s ⊆ t) : Eq5 t φ :=
  fun l hl => h l fun hs => hl (hst hs)
theorem range2 {φ : Covec p} (h : IsFinCovec p φ) : ∀ᶠ n in atTop, Eq5 (Finset.range n) φ :=
  (eventually_forall_ge_atTop.2 h.2).mono fun _ => single_one_eq_zero_of_range_iff.2
theorem Eq5.isFinCovec {s : Finset ℕ} {φ : Covec p} (h : Eq5 s φ) (h₀ : φ ≠ 0) : IsFinCovec p φ :=
  ⟨h₀, Nat.cofinite_eq_atTop ▸ s.eventually_cofinite_notMem.mono h⟩
theorem coordFn2 (l : ℕ) : Eq5 {l} (coordFn p l) := fun m hm => by
  simp [coordFn, Finsupp.single_eq_of_ne' (by simpa using hm : m ≠ l)]

def rangeSInfAbs (W : ModPSystem p) (ι : ℕ ↪ ℕ) (φ : Covec p) : W.M.F :=
  ofRVTheoremCovec W ι (Finset.range (sInf {n | Eq5 (Finset.range n) φ})) φ
theorem rangeS_eq_ofRV [W.IsDense] {s : Finset ℕ} {φ : Covec p} (h : Eq5 s φ) : rangeSInfAbs W ι φ = ofRVTheoremCovec W ι s φ := by
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  exact ofRV_eq_ofRV (Nat.sInf_mem (s := {n | Eq5 (Finset.range n) φ}) ⟨n, h.mono hn⟩) h
theorem rangeS_coordFn_eq_leSub [W.IsDense] (l : ℕ) : rangeSInfAbs W ι (coordFn p l) = leSubTopDef W (oneEq p ι {l}) := by
  rw [rangeS_eq_ofRV (coordFn2 l), ofRVTheoremCovec, ofRV_eq_ofRV_linForm (S := hyp {l} _) (d := 0) ⟨by simp, by simp⟩,
    ofRV_eq_ofRV3 (Z' := fun _ => ()) (fun _ _ _ => rfl) fun _ _ _ => rfl, ofRV_eq_gt_eq, zero_eq10]
  rintro d ⟨sub, ker⟩
  rw [Finsupp.support_subset_singleton.1 sub, show d l = 0 from ker, Finsupp.single_zero]
  exact Submodule.zero_mem _
theorem ofRV_linForm_eq_ofRV (l : ℕ) : ofRV W (linForm p ι (e p l)) = ofRV W (coordsOn (oneEq p ι {l})) := by
  rw [e, linForm_single_one_eq]
  exact ofRV_eq_ofRV3 (fun _ _ h => (coordsOn_oneEq_eq_coordsOn ι).1 h l (by simp)) fun _ _ h => (coordsOn_oneEq_eq_coordsOn ι).2 (by simpa using h)

def eq_gt_eq_gt2 (ι : ℕ ↪ ℕ) : GLfin p →* Ren :=
  (fn258 p ι).comp (Subgroup.inclusion (show GLfin p ≤ carrierEqAbsAtTopSingle (ZMod p) from fun _ h => h))
theorem permute_eqGt_linForm_eq (g : GLfin p) (d : Vec p) : permute (eq_gt_eq_gt2 ι g) (linForm p ι d) = linForm p ι (g.1 d) :=
  permute_linForm_eq_linForm_one ι le202 ⟨g.1, g.2⟩ d
def actOn (W : ModPSystem p) (ι : ℕ ↪ ℕ) : SysAction (GLfin p) W.M where
  hom := (W.act.pullback (eq_gt_eq_gt2 ι)).hom
  one := (W.act.pullback (eq_gt_eq_gt2 ι)).one
  mul := (W.act.pullback (eq_gt_eq_gt2 ι)).mul
  dimOf g := W.fintypeSubDimOf (eq_gt_eq_gt2 ι g)
theorem actOn_unit_eq_eqGt (g : GLfin p) (y : W.M.F) : (actOn W ι).unit2 g y = eq_gt_eq_gt2 ι g • y := rfl

theorem supportSubset_one {g : carrierEqAbsAtTopSingle (ZMod p)} {n : ℕ} (hg : carrierEqAbsAtTopSingle.Within g n) {d : Vec p} (hd : SupportSubsetRange p n d) : SupportSubsetRange p n (g.1 d) := by
  rw [← d.sum_single, map_finsuppSum]
  refine Finsupp.support_sum.trans (Finset.biUnion_subset.2 fun l hl => ?_)
  rw [← Finsupp.smul_single_one, g.1.map_smul]
  exact Finsupp.support_smul.trans (hg.2 l (Finset.mem_range.1 (hd hl)))

theorem eqGt_smul_rangeS_eq [W.IsDense] (g : GLfin p) {φ : Covec p} (hφ : IsFinCovec p φ) :
    eq_gt_eq_gt2 ι g • rangeSInfAbs W ι φ = rangeSInfAbs W ι (φ ∘ₗ g.1.symm.toLinearMap) := by
  obtain ⟨n, hn, hg, hg'⟩ := ((range2 hφ).and
    ((carrierEqAbsAtTopSingle.within ⟨g.1, g.2⟩).and (carrierEqAbsAtTopSingle.within ⟨g⁻¹.1, g⁻¹.2⟩))).exists
  have hn' : Eq5 (Finset.range n) (φ ∘ₗ g.1.symm.toLinearMap) := single_one_eq_zero_of_range_iff.2 fun l hl =>
    (congrArg φ (hg'.1 l hl)).trans (single_one_eq_zero_of_range_iff.1 hn l hl)
  rw [rangeS_eq_ofRV hn, rangeS_eq_ofRV hn', smul_ofRV_eq_ofRV_permute_smul_leSub, ofRVTheoremCovec,
    smul_leSub_eq_leSub (g := eq_gt_eq_gt2 ι g) (I := oneEq p ι (Finset.range n)) (renaming_one_rangeImage ι le202 hg)]
  have val : ∀ ω d, permute (eq_gt_eq_gt2 ι g) (fn90 ι (hyp (Finset.range n) φ)) ω d = linForm p ι (g.1 d) ω :=
    fun ω d => congrFun (permute_eqGt_linForm_eq g d.1) ω
  refine congrArg (· ⊞₂ _) (ofRV_eq_ofRV3 (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun d => ?_)
  · rw [val, val]
    exact congrFun h ⟨g.1 d, supportSubset_one hg d.2.1, by simpa using d.2.2⟩
  · have := congrFun h ⟨g.1.symm d, supportSubset_one hg' d.2.1, d.2.2⟩
    rwa [val, val, g.1.apply_symm_apply] at this

theorem rangeS_smul_eq_rangeS {c : ZMod p} (hc : c ≠ 0) (φ : Covec p) : rangeSInfAbs W ι (c • φ) = rangeSInfAbs W ι φ := by
  have aux241 : ∀ s, Eq5 s (c • φ) ↔ Eq5 s φ := fun s => by simp [Eq5, hc]
  have ker : ∀ s, hyp s (c • φ) = hyp s φ := fun s => by simp [hyp, hc]
  simp only [rangeSInfAbs, aux241]
  rw [ofRVTheoremCovec, ker, ofRVTheoremCovec]

theorem isUniform_linForm3 {d : Vec p} (hd : d ≠ 0) : IsUniform (linForm p ι d) :=
  (isUniform_eq_gt_iff.1 (isUniform_eq_gt_linForm2 ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))).1 ()
theorem isUniform_paired3 {d d' : Vec p} (h : LinearIndependent (ZMod p) ![d, d']) :
    IsUniform (paired (linForm p ι d) (linForm p ι d')) :=
  (isUniform_eq_gt_linForm2 ι _ h).comp (cardDiv (finTwoArrowEquiv _))
theorem linearIndependent_zMod3 : LinearIndependent (ZMod p) ![e p 0, e p 1] :=
  LinearIndependent.pair_iff.2 fun a b h => by
    simpa [e] using And.intro (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)
theorem ofRV_eq_gt_mul {c : ZMod p} (hc : c ≠ 0) (E : Omega → ZMod p) : ofRV W (fun ω => c * E ω) = ofRV W E :=
  ofRV_eq_ofRV3 (fun _ _ h => congrArg (c * ·) h) fun _ _ h => mul_left_cancel₀ hc h
theorem ofRV_linForm_add_ofRV {d d' : Vec p} (h : LinearIndependent (ZMod p) ![d, d']) :
    ofRV W (linForm p ι (d + d')) ⊞₂ ofRV W (linForm p ι d') = ofRV W (linForm p ι d) ⊞₂ ofRV W (linForm p ι d') := by
  rw [linForm_add_eq_linForm_add_linForm]
  exact ofRV_omega_imp_ofRV _ _ (isUniform_paired3 h)

variable [W.IsDense]
theorem rangeS_eq_ofRV_linForm {φ : Covec p} (hφ : Eq5 {0, 1} φ) {d : Vec p} (hd : d ∈ hyp {0, 1} φ)
    (span : ∀ a b : ZMod p, φ (a • e p 0 + b • e p 1) = 0 → ∃ c : ZMod p, c • d = a • e p 0 + b • e p 1) :
    rangeSInfAbs W ι φ = ofRV W (linForm p ι d) ⊞₂ leSubTopDef W (oneEq p ι {0, 1}) := by
  rw [rangeS_eq_ofRV hφ, ofRVTheoremCovec, ofRV_eq_ofRV_linForm hd]
  rintro d' ⟨sub, ker⟩
  have aux38 : d' = d' 0 • e p 0 + d' 1 • e p 1 := by
    ext l
    by_cases h₀ : l = 0
    · simp [e, h₀]
    by_cases h₁ : l = 1
    · simp [e, h₁]
    simpa [e, h₀, h₁, Finsupp.single_apply, Ne.symm h₀, Ne.symm h₁] using
      Finsupp.notMem_support_iff.1 fun h => by simpa [h₀, h₁] using sub h
  rw [aux38] at ker ⊢
  exact Submodule.mem_span_singleton.2 (span _ _ ker)

theorem rangeS_coordFn_zero_add : rangeSInfAbs W ι (coordFn p 0 + coordFn p 1) ⊞₂ rangeSInfAbs W ι (coordFn p 1) =
    rangeSInfAbs W ι (coordFn p 0) ⊞₂ rangeSInfAbs W ι (coordFn p 1) := by
  have s₀ : (e p 0).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s₁ : (e p 1).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s₂ : (-e p 1 + e p 0).support ⊆ {0, 1} :=
    Finsupp.support_add.trans (Finset.union_subset (by rwa [Finsupp.support_neg]) s₀)
  have w₀ : Eq5 {0, 1} (coordFn p 0) := (coordFn2 0).mono (by simp)
  have w₁ : Eq5 {0, 1} (coordFn p 1) := (coordFn2 1).mono (by simp)
  have w₂ : Eq5 {0, 1} (coordFn p 0 + coordFn p 1) := fun l hl => by
    rw [LinearMap.add_apply, w₀ l hl, w₁ l hl, add_zero]
  have opposite2 := opposite_ofRV_coordsOn_leSub (W := W) (oneEq p ι {0, 1})
  have aux482 := (eq70 _ _).trans opposite2
  have par : ∀ {d : Vec p}, d.support ⊆ {0, 1} → MetricCone.Struct39 _ _ (ofRV W (linForm p ι d)) := fun hd =>
    Struct39.symm ((opposite2.eq_pred_iff _).1 (supportedIn_oneEq_ofRV_linForm hd).pred5)
  have h6 : ∀ {d d' : Vec p}, d.support ⊆ {0, 1} → d'.support ⊆ {0, 1} →
      (ofRV W (linForm p ι d) ⊞₂ leSubTopDef W (oneEq p ι {0, 1})) ⊞₂ (ofRV W (linForm p ι d') ⊞₂ leSubTopDef W (oneEq p ι {0, 1})) =
      ofRV W (linForm p ι d) ⊞₂ ofRV W (linForm p ι d') ⊞₂ leSubTopDef W (oneEq p ι {0, 1}) ⊞₂ leSubTopDef W (oneEq p ι {0, 1}) :=
    fun hd hd' => by
      rw [← Struct39.eq520 aux482 (Struct39.box aux482 (par hd) (struct50 aux482)) (par hd'), eq70 _ (ofRV W _),
        ← Struct39.eq520 aux482 (par hd') (par hd), eq70 (ofRV W _) (ofRV W _)]
  have indep : LinearIndependent (ZMod p) ![-e p 1, e p 0] := LinearIndependent.pair_iff.2 fun a b h => by
    simpa [e] using And.intro (DFunLike.congr_fun h 1) (DFunLike.congr_fun h 0)
  rw [rangeS_eq_ofRV_linForm w₂ ⟨s₂, by simp [e, coordFn]⟩, rangeS_eq_ofRV_linForm w₁ ⟨s₀, by simp [e, coordFn]⟩,
    rangeS_eq_ofRV_linForm w₀ ⟨s₁, by simp [e, coordFn]⟩, h6 s₂ s₀, h6 s₁ s₀, ofRV_linForm_add_ofRV indep, ← neg_one_smul (ZMod p) (e p 1),
    linForm_smul_eq_gt, ofRV_eq_gt_mul (by simp)]
  · exact fun a b h => ⟨b, by simp [show a = 0 by simpa [e, coordFn] using h]⟩
  · exact fun a b h => ⟨a, by simp [show b = 0 by simpa [e, coordFn] using h]⟩
  · exact fun a b h => ⟨a, by
      rw [eq_neg_of_add_eq_zero_right (show a + b = 0 by simpa [e, coordFn] using h)]
      module⟩

def fn279 (W : ModPSystem p) [W.IsDense] (ι : ℕ ↪ ℕ) : VecImpCovec (actOn W ι) where
  F d := ofRV W (linForm p ι d)
  H := rangeSInfAbs W ι
  gLfinNeZeroImpUnit g d _ := by rw [actOn_unit_eq_eqGt, smul_ofRV_eq_ofRV _ (loc_linForm d), permute_eqGt_linForm_eq]
  gLfinImpUnit g _ hφ := eqGt_smul_rangeS_eq g hφ
  zModNeZeroImpSmul c d hc := by rw [linForm_smul_eq_gt, ofRV_eq_gt_mul hc]
  zModNeZeroImpSmul2 _ φ hc := rangeS_smul_eq_rangeS hc φ
  mean := (inPolar_ofRV3 (loc_linForm _)).average
  opposite2 := by
    rw [ofRV_linForm_eq_ofRV, rangeS_coordFn_eq_leSub]
    exact opposite_ofRV_coordsOn_leSub _
  inner_ZeroOneEqZero := (ofRV_paired_eq_ofRV (isUniform_paired_iff_isUniform.1 (isUniform_paired3 linearIndependent_zMod3)).2.2).2
  inner_ZeroCoordFnOneEq := by
    rw [rangeS_coordFn_eq_leSub]
    exact inner__eq_zero22 (disjoint_oneEq2 ι (by simp)) (inPolar_ofRV3 (loc_linForm _))
      (supportedIn_oneEq_ofRV_linForm Finsupp.support_single_subset) (supportedIn_leSub _)
  inner_CoordFnZeroCoordFnOne := by
    rw [rangeS_coordFn_eq_leSub, rangeS_coordFn_eq_leSub]
    exact inner__eq_zero22 (disjoint_oneEq2 ι (by simp)) (inPolar_leSub _) (supportedIn_leSub _) (supportedIn_leSub _)
  zeroAddOneEqZero := ofRV_linForm_add_ofRV linearIndependent_zMod3
  coordFnZeroAddCoordFnOne := rangeS_coordFn_zero_add
end NSEq16

end CoreLib.ModP
