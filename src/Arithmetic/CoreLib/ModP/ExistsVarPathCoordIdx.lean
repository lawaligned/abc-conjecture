module

public import Arithmetic.CoreLib.ModP.ImpGeZeroImpOmega
public import Arithmetic.CoreLib.ModP.OneLmapDomainEqLmapDomain
import Arithmetic.CoreLib.NeZeroImp.ToOrderIsoMoveSymm

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSExistsVarPath
open MetricCone
variable {p : ℕ} [hp : Fact p.Prime] {i : ℕ} {u u' : ℕ ↪ ℕ}

abbrev all : ℕ ↪ ℕ := Function.Embedding.refl ℕ
def eq_gt_eq_gt2 (g : GLfin p) : Ren := fn258 p all g
theorem permute_eqGt_linForm_all (g : GLfin p) (d : Vec p) : permute (eq_gt_eq_gt2 g) (linForm p all d) = linForm p all (g.1 d) :=
  permute_linForm_eq_linForm_one all hp.out.two_le g d

theorem mem_span_zMod_iio {d : Vec p} (h : SupportSubsetRange p i d) : d ∈ Submodule.span (ZMod p) (e p '' Set.Iio i) := by
  have : d ∈ Finsupp.supported (ZMod p) (ZMod p) (Set.Iio i) := fun l hl => Finset.mem_range.1 (h hl)
  rwa [Finsupp.supported_eq_span_single] at this
theorem supportSubset_one2 {g : GLfin p} (hg : carrierEqAbsAtTopSingle.Within (R := ZMod p) g i) {d : Vec p} (h : SupportSubsetRange p i d) : SupportSubsetRange p i (g.1 d) := by
  have : Submodule.span (ZMod p) (e p '' Set.Iio i) ≤
      (Finsupp.supported (ZMod p) (ZMod p) (Finset.range i)).comap g.1.toLinearMap :=
    Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hg.2 l hl)
  exact this (mem_span_zMod_iio h)

structure Struct9 (i : ℕ) (u u' : ℕ ↪ ℕ) where
  σ : Equiv.Perm ℕ
  fin : ∀ᶠ n in atTop, σ n = n
  eq : ∀ m < i, σ (u m) = u' m
theorem Struct9.nonempty6 (i : ℕ) (u u' : ℕ ↪ ℕ) : Nonempty (Struct9 i u u') := by
  induction i with
  | zero => exact ⟨1, .of_forall fun _ => rfl, by simp⟩
  | succ i ih =>
    obtain ⟨c⟩ := ih
    refine ⟨Equiv.swap (c.σ (u i)) (u' i) * c.σ, (c.fin.and (swap_eq (c.σ (u i)) (u' i))).mono fun n hn => ?_,
      fun m hm => ?_⟩
    · rw [Equiv.Perm.mul_apply, hn.1, hn.2]
    · rcases (Nat.lt_succ_iff.1 hm).eq_or_lt with rfl | hm
      · exact Equiv.swap_apply_left _ _
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simpa using hm.ne)
          (by rw [c.eq m hm]; simpa using hm.ne), c.eq m hm]
def Struct9.fn61 (c : Struct9 i u u') (p : ℕ) [Fact p.Prime] : GLfin p := theoremAtTopSwap c.σ c.fin
theorem Struct9.one_eq15 (c : Struct9 i u u') (n : ℕ) : (c.fn61 p).1 (e p n) = e p (c.σ n) := theoremAt_eq_one_eq _ _ n
theorem Struct9.one_lmapDomain_eq_lmapDomain2 (c : Struct9 i u u') {d : Vec p} (h : SupportSubsetRange p i d) : (c.fn61 p).1 (lmapDomainDefCovec u d) = lmapDomainDefCovec u' d :=
  LinearMap.eqOn_span' (f := (c.fn61 p).1.toLinearMap ∘ₗ lmapDomainDefCovec u) (g := lmapDomainDefCovec u')
    (by rintro _ ⟨m, hm, rfl⟩; simp [c.one_eq15, c.eq m hm]) (mem_span_zMod_iio h)
theorem eq_zero95 {φ : Covec p} (h : ∀ l, i ≤ l → φ (e p l) = 0) {n : ℕ} (hn : ∀ m < i, u m ≠ n) :
    fn174 u φ (e p n) = 0 := by
  by_cases h' : n ∈ Set.range u
  · obtain ⟨m, rfl⟩ := h'
    rw [← lmapDomain_eq, lmapDomain_eq2, h m (not_lt.1 fun hm => hn m hm rfl)]
  · exact eq_zero25 φ h'
theorem Struct9.aux_eq11 (c : Struct9 i u u') {φ : Covec p} (h : ∀ l, i ≤ l → φ (e p l) = 0) :
    aux49 (c.fn61 p) (fn174 u φ) = fn174 u' φ := eq207 fun n => by
  obtain ⟨n, rfl⟩ := c.σ.surjective n
  have : aux49 (c.fn61 p) (fn174 u φ) (e p (c.σ n)) = fn174 u φ (e p n) := by simp [← c.one_eq15]
  rw [this]
  by_cases hn : ∃ m < i, u m = n
  · obtain ⟨m, hm, rfl⟩ := hn
    rw [c.eq m hm, ← lmapDomain_eq, ← lmapDomain_eq, lmapDomain_eq2, lmapDomain_eq2]
  · rw [eq_zero95 h (by simpa using hn), eq_zero95 h fun m hm e => hn ⟨m, hm, ?_⟩]
    exact c.σ.injective ((c.eq m hm).trans e)

omit hp in
theorem injective_coordIdx : Function.Injective (coordIdx p) := fun _ _ e => congrArg Prod.snd e
theorem ofCoords_image_coordIdx_iff (S : Finset ℕ) (ω ω' : Omega) :
    ofCoords (S.image (coordIdx p)) ω ω' ↔ ∀ l ∈ S, coordOf p l ω = coordOf p l ω' := by
  rw [NeZeroImp.ofCoords_iff_mem_eq, Finset.forall_mem_image]
  refine forall₂_congr fun l _ => ?_
  have : Setoid.ker (coordOf p l) = ofCoords {coordIdx p l} := oneEq_coordIdx_coordOf hp.out.two_le l
  rw [← Setoid.ker_def, this, NeZeroImp.ofCoords_iff_mem_eq]
  simp
theorem Struct9.ofCoords_move_eq_ofCoords_move (c : Struct9 i u u') (S : Finset ℕ) :
    (ofCoords (S.image (coordIdx p))).move (eq_gt_eq_gt2 (c.fn61 p)).1 = ofCoords ((S.image c.σ).image (coordIdx p)) := by
  have coord : ∀ l ω, coordOf p l ((eq_gt_eq_gt2 (c.fn61 p)).1.symm ω) = coordOf p (c.σ l) ω := fun l ω => by
    have := congrFun (permute_eqGt_linForm_all (c.fn61 p) (e p l)) ω
    rwa [c.one_eq15, e, e, linForm_single_one_eq, linForm_single_one_eq] at this
  ext ω ω'
  simp only [NeZeroImp.move_iff_symm, ofCoords_image_coordIdx_iff, Finset.forall_mem_image, coord]
theorem Struct9.field144 (c : Struct9 i u u') (S : Finset ℕ) :
    (offPart (S.image (coordIdx p))).move (eq_gt_eq_gt2 (c.fn61 p)).1 = offPart ((S.image c.σ).image (coordIdx p)) := by
  obtain ⟨n, hn, hS⟩ := ((carrierEqAbsAtTopSingle.within (R := ZMod p) (c.fn61 p)).and
    (tendsto_finset_range.eventually_ge_atTop S)).exists
  have eq_gt_eq_gt2 : Renaming (eq_gt_eq_gt2 (c.fn61 p)).1 ((Finset.range n).image (coordIdx p)) := renaming_one_rangeImage all hp.out.two_le hn
  have keep : (Finset.range n).image c.σ = Finset.range n := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun l hl => ?_)
      (Finset.card_image_of_injective _ c.σ.injective).ge
    have := hn.2 l (Finset.mem_range.1 hl)
    rw [← e, c.one_eq15] at this
    exact this (by simp [e])
  have split : ∀ S ⊆ Finset.range n, offPart (S.image (coordIdx p)) =
      ofCoords ((Finset.range n \ S).image (coordIdx p)) ⊓ offPart ((Finset.range n).image (coordIdx p)) := fun S hS => by
    rw [← offPart_eq_ofCoords_offPart2, ← Finset.image_sdiff _ _ injective_coordIdx, Finset.sdiff_sdiff_eq_self hS]
  rw [split S hS, split _ ((Finset.image_subset_image hS).trans keep.le), VarT.move_eq_move2, eq_gt_eq_gt2.ofCoords_move_eq_ofCoords_move.2, c.ofCoords_move_eq_ofCoords_move,
    Finset.image_sdiff _ _ c.σ.injective, keep]
theorem Struct9.move (c : Struct9 i u u') : (ofCoords (rangeImageEq p u i)).move (eq_gt_eq_gt2 (c.fn61 p)).1 = ofCoords (rangeImageEq p u' i) ∧
    (offPart (rangeImageEq p u i)).move (eq_gt_eq_gt2 (c.fn61 p)).1 = offPart (rangeImageEq p u' i) := by
  have aux23 : ∀ u : ℕ ↪ ℕ, rangeImageEq p u i = ((Finset.range i).image u).image (coordIdx p) := fun u => by
    rw [Finset.image_image]; rfl
  have : ((Finset.range i).image u).image c.σ = (Finset.range i).image u' := by
    rw [Finset.image_image]
    exact Finset.image_congr fun m hm => c.eq m (Finset.mem_range.1 hm)
  rw [aux23, aux23, ← this]
  exact ⟨c.ofCoords_move_eq_ofCoords_move _, c.field144 _⟩
omit hp in
theorem disjoint_rangeImage (h : Disjoint (Set.range u) (Set.range u')) : Disjoint (rangeImageEq p u i) (rangeImageEq p u' i) := by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
  exact Set.disjoint_left.1 h ⟨m, rfl⟩ ⟨m', injective_coordIdx e⟩

theorem isUniform_linForm3 (ι : ℕ ↪ ℕ) {d : Vec p} (hd : d ≠ 0) : IsUniform (linForm p ι d) :=
  (isUniform_eq_gt_linForm2 ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd)).comp
    (cardDiv (Equiv.funUnique Unit _))
theorem dependsOn_linForm_rangeImage_set_coordIdx (ι : ℕ ↪ ℕ) (φ : Covec p) : DependsOn (linFormOneNamespace ι i φ) (rangeImageEq p ι i : Set CoordIdx) :=
  fun _ _ h => funext fun d => dependsOn_linForm_rangeImage_set ι d.2.1 h

theorem leSub_eq_leSub {K : Type} [Field K] {W : FieldSystem K} {Y : VarT CoordIdx} {I : Finset CoordIdx} (h : Y.Supported I) :
    W.F (.leSubOne Y I) = W.F (.F Y) ⊞₂ leSubTopDef W I := by
  have on := VarPath.leSub_tame h
  have lift : (VarPath.leSubOne Y I).lift ((1 : ℝ≥0) : ℝ) I = .F Y := by
    funext t
    simp only [VarPath.lift, VarPath.fn70, VarPath.leSubOne, VarPath.F, NNReal.coe_one, tsub_le_iff_right, neg_add_cancel, zero_add]
    split_ifs
    · rw [bot_sup_eq]
      refine le_bot_iff.1 fun a b e => funext fun n => ?_
      by_cases hn : n ∈ I
      exacts [NeZeroImp.ofCoords_iff_mem_eq.1 e.1 n hn, NeZeroImp.offPart_iff_not_mem_eq.1 e.2 n hn]
    · refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
      have imp2 : ofCoords I a fun n => if n ∈ I then a n else b n := NeZeroImp.ofCoords_iff_mem_eq.2 fun n hn => (ite_eq_left hn).symm
      exact (Y ⊓ offPart I ⊔ ofCoords I).trans' (le_sup_right (a := Y ⊓ offPart I) imp2) (le_sup_left (b := ofCoords I)
        ⟨Y.trans' (Y.symm' (h imp2)) e, NeZeroImp.offPart_iff_not_mem_eq.2 fun n hn => ite_eq_right hn⟩)
    · exact top_sup_eq _
  have pred5 := W.pred_ofCoords_leSub_top on (VarPath.trivObj_varPath_tame (I := ∅)) (Finset.disjoint_empty_right I)
  rw [VarPath.add_trivObj_eq, (W.opposite_ofCoords_leSub_top I).eq_pred_iff] at pred5
  rw [← lift, W.lift 1 I _ on, one_smul, eq70 (W.F (.F _))]
  exact (Struct39.aux340 (W.opposite_ofCoords_leSub_top I) pred5).symm

variable {W : ModPSystem p} (D : ImpGeZeroImpOmega W)
theorem one_eq16 {d : Vec p} (hd : d ≠ 0) : (D.B all).F 1 d = ofRV W (linForm p all d) :=
  (D.link all 1 d (AdmissibleWt.const 1) hd).trans (D.one _ (isUniform_linForm3 all hd))
theorem eqGt_smul_all_one_eq_all_one (g : GLfin p) {d : Vec p} (hd : d ≠ 0) : eq_gt_eq_gt2 g • (D.B all).F 1 d = (D.B all).F 1 (g.1 d) := by
  rw [one_eq16 D hd, one_eq16 D (by simpa using hd), smul_ofRV_eq_ofRV _ (isUniform_linForm3 all hd).1, permute_eqGt_linForm_all]
theorem eqGt_smul_all_one (g : GLfin p) {φ : Covec p} (hφ : IsFinCovec p φ) :
    eq_gt_eq_gt2 g • (D.B all).H 1 φ = (D.B all).H 1 (aux49 g φ) := by
  obtain ⟨n, ⟨hg, hg'⟩, h₁, h₂⟩ := (((carrierEqAbsAtTopSingle.within (R := ZMod p) g).and (carrierEqAbsAtTopSingle.within (R := ZMod p) g⁻¹)).and
    ((eventually_forall_ge_atTop.2 hφ.2).and (eventually_forall_ge_atTop.2 (hφ.aux49 g).2))).exists
  have eq_gt_eq_gt2 : Renaming (eq_gt_eq_gt2 g).1 (rangeImageEq p all n) := renaming_one_rangeImage all hp.out.two_le hg
  have neg : NSExistsVarPath.eq_gt_eq_gt2 g • leSubTopDef W (rangeImageEq p all n) = leSubTopDef W (rangeImageEq p all n) :=
    (Struct4.sub_eq_sub9 (B := ⟨_, _⟩) (B' := .oneEq _) eq_gt_eq_gt2.ofCoords_move_eq_ofCoords_move.2).trans (one_smul _ _)
  have val : ∀ ω d, permute (NSExistsVarPath.eq_gt_eq_gt2 g) (linFormOneNamespace all n φ) ω d = linForm p all (g.1 d) ω := fun ω d =>
    congrFun (permute_eqGt_linForm_all g d) ω
  rw [D.leImpSingle all φ n h₁ hφ.1, D.leImpSingle all _ n h₂ (hφ.aux49 g).1, smulEqSmul, neg, smul_ofRV_eq_ofRV _ ⟨_, dependsOn_linForm_rangeImage_set_coordIdx all φ⟩]
  refine congrArg (· ⊞₂ _) (ofRV_eq_ofRV3 (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun d => ?_)
  · rw [val, val]
    exact congrFun h ⟨g.1 d, supportSubset_one2 hg d.2.1, by simpa using d.2.2⟩
  · have := congrFun h ⟨g.1.symm d, supportSubset_one2 hg' d.2.1, d.2.2⟩
    rwa [val, val, LinearEquiv.apply_symm_apply] at this

structure ExistsVarPathCoordIdx (i : ℕ) (y : (ℕ ↪ ℕ) → W.M.F) : Prop where
  field39 : ∃ x : VarPath CoordIdx, x.Tame (rangeImageEq p all i) ∧ W.F x = y all
  carry : ∀ u u' (c : Struct9 i u u'), eq_gt_eq_gt2 (c.fn61 p) • y u = y u'
theorem ExistsVarPathCoordIdx.tame_rangeImage_and_eq {y : (ℕ ↪ ℕ) → W.M.F} (h : ExistsVarPathCoordIdx i y) (u : ℕ ↪ ℕ) :
    ∃ x : VarPath CoordIdx, x.Tame (rangeImageEq p u i) ∧ W.F x = y u := by
  obtain ⟨x, on, hx⟩ := h.field39
  obtain ⟨c⟩ := Struct9.nonempty6 i all u
  exact ⟨_, on.move c.move.1 c.move.2, by rw [← smul_eq_move_one _ ⟨_, on⟩, hx, h.carry]⟩

theorem existsVar_eq_gt_all {d : Vec p} (hd : d ≠ 0) : ∀ᶠ i in atTop, ExistsVarPathCoordIdx i fun u => (D.B all).F 1 (lmapDomainDefCovec u d) := by
  filter_upwards [tendsto_finset_range.eventually_ge_atTop d.support] with i hi
  refine ⟨⟨_, VarPath.tame4 (dependsOn_set_coordIdx_iff.1 (dependsOn_linForm_rangeImage_set all hi)), ?_⟩, fun u u' c => ?_⟩
  · rw [show lmapDomainDefCovec all d = d from Finsupp.mapDomain_id, one_eq16 D hd, ofRV]
  · rw [eqGt_smul_all_one_eq_all_one D _ (lmapDomain_ne_zero hd), c.one_lmapDomain_eq_lmapDomain2 hi]
theorem existsVar_eq_gt_all_one {φ : Covec p} (hφ : IsFinCovec p φ) : ∀ᶠ i in atTop, ExistsVarPathCoordIdx i fun u => (D.B all).H 1 (fn174 u φ) := by
  filter_upwards [eventually_forall_ge_atTop.2 hφ.2] with i hi
  refine ⟨⟨_, VarPath.leSub_tame (dependsOn_set_coordIdx_iff.1 (dependsOn_linForm_rangeImage_set_coordIdx all φ)), ?_⟩, fun u u' c => ?_⟩
  · have : fn174 all φ = φ := eq207 fun n => (congrArg _ (lmapDomain_eq all n).symm).trans (lmapDomain_eq2 all φ _)
    rw [this, D.leImpSingle all φ i hi hφ.1, leSub_eq_leSub (dependsOn_set_coordIdx_iff.1 (dependsOn_linForm_rangeImage_set_coordIdx all φ)), ofRV]
  · rw [eqGt_smul_all_one D _ (hφ.fn174 u), c.aux_eq11 hi]

end CoreLib.ModP.NSExistsVarPath
