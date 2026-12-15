module

public import Arithmetic.CoreLib.ModP.ModPSystem
import Arithmetic.CoreLib.NeZeroImp.ToOrderIsoMoveSymm

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p}

def linFormOneNamespace (ι : ℕ ↪ ℕ) (i : ℕ) (φ : Covec p) : Omega → ({d : Vec p // SupportSubsetRange p i d ∧ φ d = 0} → ZMod p) :=
  fun ω d => linForm p ι d.1 ω

namespace NSEq16
theorem le202 : 2 ≤ p := (Fact.out : p.Prime).two_le

theorem ofRV_paired_coordsOn_leSub [W.IsDense] {Γ : Type} {Z : Omega → Γ} {I J : Finset CoordIdx} (eqGt5 : DependsOn Z (I : Set CoordIdx))
    (hd : Disjoint I J) : ofRV W (paired Z (coordsOn J)) ⊞₂ leSubTopDef W (I ∪ J) = ofRV W Z ⊞₂ leSubTopDef W I := by
  have tendstoAtTop : DependsOn (coordsOn J) (J : Set CoordIdx) := dependsOn_set_coordIdx_iff.2 le_rfl
  have opposite2 := opposite_ofRV_coordsOn_leSub (W := W) (I ∪ J)
  have par : ∀ {y : W.M.F}, SupportedIn (I ∪ J) y → MetricCone.Struct39 (leSubTopDef W (I ∪ J)) (ofRV W (coordsOn (I ∪ J))) y := fun hy =>
    Struct39.symm ((opposite2.eq_pred_iff _).1 hy.pred5)
  rw [(ofRV_paired_eq_ofRV (indep11 eqGt5 tendstoAtTop hd)).1, leSub_eq_ofRV_leSub_union hd]
  exact Struct39.eq520 ((eq70 _ _).trans opposite2)
    (par (((dependsOnRV_ofRV ⟨I, eqGt5⟩).supportedIn5 eqGt5).mono Finset.subset_union_left))
    (par (((dependsOnRV_ofRV ⟨J, tendstoAtTop⟩).supportedIn5 tendstoAtTop).mono Finset.subset_union_right))

theorem smul_leSub_eq_leSub {g : Ren} {I : Finset CoordIdx} (hg : Renaming g.1 I) : g • leSubTopDef W I = leSubTopDef W I :=
  (Struct4.sub_eq_sub9 (B := ⟨g, I⟩) (B' := Struct4.oneEq I) hg.ofCoords_move_eq_ofCoords_move.2).trans (one_smul _ _)

variable (ι : ℕ ↪ ℕ)
def oneEq (p : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset CoordIdx := s.image fun l => coordIdx p (ι l)
def fn90 (S : Set (Vec p)) : Omega → (S → ZMod p) := fun ω d => linForm p ι d.1 ω
def hyp (s : Finset ℕ) (φ : Covec p) : Set (Vec p) := {d | d.support ⊆ s ∧ φ d = 0}
def Eq5 (s : Finset ℕ) (φ : Covec p) : Prop := ∀ l ∉ s, φ (Finsupp.single l 1) = 0
def ofRVTheoremCovec (W : ModPSystem p) (ι : ℕ ↪ ℕ) (s : Finset ℕ) (φ : Covec p) : W.M.F :=
  ofRV W (fn90 ι (hyp s φ)) ⊞₂ leSubTopDef W (oneEq p ι s)

theorem single_one_eq_zero_of_range_iff {i : ℕ} {φ : Covec p} :
    Eq5 (Finset.range i) φ ↔ ∀ l, i ≤ l → φ (Finsupp.single l 1) = 0 := by simp [Eq5]

omit [Fact p.Prime] in
theorem oneEq_union_eq_oneEq (s t : Finset ℕ) : oneEq p ι (s ∪ t) = oneEq p ι s ∪ oneEq p ι t := Finset.image_union _ _
omit [Fact p.Prime] in
theorem disjoint_oneEq2 {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (oneEq p ι s) (oneEq p ι t) :=
  (Finset.disjoint_image fun _ _ e => ι.injective (congrArg Prod.snd e)).2 h

theorem eq_eq_gt (d : Vec p) (ω : Omega) :
    linForm p ι d ω = Finsupp.linearCombination (ZMod p) (fun l => coordOf p (ι l) ω) d := rfl
theorem coordOf_eq_coordOf_iff_coordIdx_eq_coordIdx {l : ℕ} {ω ω' : Omega} : coordOf p l ω = coordOf p l ω' ↔ ω (coordIdx p l) = ω' (coordIdx p l) := by
  have h : Setoid.ker (coordOf p l) = ofCoords {coordIdx p l} := oneEq_coordIdx_coordOf le202 l
  simpa [NeZeroImp.ofCoords_iff_mem_eq] using Setoid.ext_iff.1 h ω ω'
theorem coordsOn_oneEq_eq_coordsOn {s : Finset ℕ} {ω ω' : Omega} :
    coordsOn (oneEq p ι s) ω = coordsOn (oneEq p ι s) ω' ↔ ∀ l ∈ s, coordOf p (ι l) ω = coordOf p (ι l) ω' := by
  simp only [coordOf_eq_coordOf_iff_coordIdx_eq_coordIdx]
  exact NeZeroImp.ofCoords_iff_mem_eq.trans Finset.forall_mem_image

variable {ι}
theorem linForm_eq_linForm3 {d : Vec p} {ω ω' : Omega} (h : ∀ l ∈ d.support, coordOf p (ι l) ω = coordOf p (ι l) ω') :
    linForm p ι d ω = linForm p ι d ω' := Finsupp.sum_congr fun l hl => by rw [h l hl]
theorem dependsOn_linForm_oneEq_set {d : Vec p} {s : Finset ℕ} (h : d.support ⊆ s) :
    DependsOn (linForm p ι d) (oneEq p ι s : Set CoordIdx) := fun _ _ e => linForm_eq_linForm3 fun _ hl =>
  coordOf_eq_coordOf_iff_coordIdx_eq_coordIdx.2 (e _ (Finset.mem_image_of_mem _ (h hl)))
theorem loc_linForm (d : Vec p) : Loc (linForm p ι d) := ⟨_, dependsOn_linForm_oneEq_set subset_rfl⟩
theorem dependsOn_oneEq_set_coordIdx (s : Finset ℕ) (φ : Covec p) : DependsOn (fn90 ι (hyp s φ)) (oneEq p ι s : Set CoordIdx) :=
  fun _ _ e => funext fun d => dependsOn_linForm_oneEq_set d.2.1 e
theorem linForm_eq_linForm4 {S : Set (Vec p)} {ω ω' : Omega} (h : ∀ d ∈ S, linForm p ι d ω = linForm p ι d ω') {d : Vec p}
    (hd : d ∈ Submodule.span (ZMod p) S) : linForm p ι d ω = linForm p ι d ω' := by
  simp only [eq_eq_gt] at h ⊢
  exact LinearMap.eqOn_span h hd
theorem ofRV_eq_ofRV_linForm {S : Set (Vec p)} {d : Vec p} (hd : d ∈ S) (h : S ⊆ Submodule.span (ZMod p) {d}) :
    ofRV W (fn90 ι S) = ofRV W (linForm p ι d) :=
  ofRV_eq_ofRV3 (fun _ _ e => funext fun d' => linForm_eq_linForm4 (by simpa using e) (h d'.2))
    fun _ _ e => congrFun e ⟨d, hd⟩

theorem eq_zero15 {φ : Covec p} {d : Vec p} (h : ∀ l ∈ d.support, φ (Finsupp.single l 1) = 0) : φ d = 0 := by
  rw [← d.sum_single, map_finsuppSum]
  refine Finset.sum_eq_zero fun l hl => ?_
  beta_reduce
  rw [← Finsupp.smul_single_one, φ.map_smul, h l hl, _root_.smul_zero]

theorem ofRV_union_eq_ofRV {s t : Finset ℕ} {φ : Covec p} (h : ∀ l ∈ t, φ (Finsupp.single l 1) = 0) :
    ofRV W (fn90 ι (hyp (s ∪ t) φ)) = ofRV W (paired (fn90 ι (hyp s φ)) (coordsOn (oneEq p ι t))) := by
  refine ofRV_eq_ofRV3 (fun ω ω' e => funext fun d => ?_) fun ω ω' e => Prod.ext (funext fun d => ?_) ?_
  · obtain ⟨d, sub, ker⟩ := d
    have field35 : ∀ l ∈ (d.filter (· ∉ s)).support, l ∈ t := fun l hl => by
      rw [Finsupp.support_filter, Finset.mem_filter] at hl
      exact (Finset.mem_union.1 (sub hl.1)).resolve_left hl.2
    have sum := d.filter_add_filter_not (· ∈ s)
    have imp2 : d.filter (· ∈ s) ∈ hyp s φ := by
      refine ⟨fun l hl => (Finset.mem_filter.1 hl).2, ?_⟩
      rwa [← sum, map_add, eq_zero15 fun l hl => h l (field35 l hl), add_zero] at ker
    change linForm p ι d ω = linForm p ι d ω'
    rw [← sum, linForm_add_eq_linForm_add_linForm]
    exact congrArg₂ (· + ·) (congrFun (congrArg Prod.fst e) ⟨_, imp2⟩)
      (linForm_eq_linForm3 fun l hl => (coordsOn_oneEq_eq_coordsOn ι).1 (congrArg Prod.snd e) l (field35 l hl))
  · exact congrFun e ⟨d.1, d.2.1.trans Finset.subset_union_left, d.2.2⟩
  · refine (coordsOn_oneEq_eq_coordsOn ι).2 fun l hl => ?_
    rw [← linForm_single_one_eq]
    exact congrFun e ⟨Finsupp.single l 1,
      Finsupp.support_single_subset.trans (by simp [hl]), h l hl⟩

theorem smul_ofRV_eq_ofRV_permute_smul_leSub (g : Ren) (s : Finset ℕ) (φ : Covec p) :
    g • ofRVTheoremCovec W ι s φ = ofRV W (permute g (fn90 ι (hyp s φ))) ⊞₂ g • leSubTopDef W (oneEq p ι s) := by
  rw [ofRVTheoremCovec, smulEqSmul, smul_ofRV_eq_ofRV g ⟨_, dependsOn_oneEq_set_coordIdx s φ⟩]
theorem supportedIn_oneEq_ofRV_linForm {d : Vec p} {s : Finset ℕ} (h : d.support ⊆ s) : SupportedIn (oneEq p ι s) (ofRV W (linForm p ι d)) :=
  (dependsOnRV_ofRV (loc_linForm d)).supportedIn5 (dependsOn_linForm_oneEq_set h)
theorem supportedIn_oneEq_ofRV2 (s : Finset ℕ) (φ : Covec p) : SupportedIn (oneEq p ι s) (ofRV W (fn90 ι (hyp s φ))) :=
  (dependsOnRV_ofRV ⟨_, dependsOn_oneEq_set_coordIdx s φ⟩).supportedIn5 (dependsOn_oneEq_set_coordIdx s φ)
theorem supportedIn_leSub (I : Finset CoordIdx) : SupportedIn I (leSubTopDef W I) := supportedIn4 (VarPath.leSub_tame le_top)
theorem inPolar_leSub (I : Finset CoordIdx) : InPolar (leSubTopDef W I) := inPolar12 ⟨I, VarPath.leSub_tame le_top⟩
theorem supportedIn_oneEq_ofRV (s : Finset ℕ) (φ : Covec p) : SupportedIn (oneEq p ι s) (ofRVTheoremCovec W ι s φ) :=
  (zeroZero_abs_supportedIn_and _).1.box _ (supportedIn_oneEq_ofRV2 s φ) _ (supportedIn_leSub _)

variable [W.IsDense]
theorem inPolar_ofRV2 (s : Finset ℕ) (φ : Covec p) : InPolar (ofRVTheoremCovec W ι s φ) := by
  have top : DependsOn (coordsOn (oneEq p ι s)) (oneEq p ι s : Set CoordIdx) := dependsOn_set_coordIdx_iff.2 le_rfl
  simpa [ofRVTheoremCovec] using (inPolar_smul_and_inPolar (opposite_ofRV_coordsOn_leSub (oneEq p ι s)) ⟨inPolar_ofRV3 ⟨_, top⟩, (dependsOnRV_ofRV ⟨_, top⟩).existsSupported ⟨_, top⟩⟩
    ⟨inPolar_leSub _, _, supportedIn_leSub _⟩ (inPolar_ofRV3 ⟨_, dependsOn_oneEq_set_coordIdx s φ⟩) (supportedIn_oneEq_ofRV2 s φ).pred5 1).2
theorem ofRV_eq_ofRV {s t : Finset ℕ} {φ : Covec p} (hs : Eq5 s φ) (ht : Eq5 t φ) :
    ofRVTheoremCovec W ι s φ = ofRVTheoremCovec W ι t φ := by
  have fn166 : ∀ {s : Finset ℕ} (t : Finset ℕ), Eq5 s φ → ofRVTheoremCovec W ι (s ∪ t) φ = ofRVTheoremCovec W ι s φ := fun {s} t hs => by
    rw [← Finset.union_sdiff_self_eq_union, ofRVTheoremCovec, ofRV_union_eq_ofRV fun l hl => hs l (Finset.mem_sdiff.1 hl).2,
      oneEq_union_eq_oneEq, ofRV_paired_coordsOn_leSub (dependsOn_oneEq_set_coordIdx s φ) (disjoint_oneEq2 ι Finset.disjoint_sdiff), ofRVTheoremCovec]
  rw [← fn166 t hs, ← fn166 s ht, Finset.union_comm]
end NSEq16

end CoreLib.ModP
