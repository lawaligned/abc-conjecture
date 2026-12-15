module

public import Arithmetic.CoreLib.ModP.Omega
import Arithmetic.CoreLib.NeZeroImp.ToOrderIsoMoveSymm

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace CoreLib.ModP
variable {Γ Δ Θ : Type}

namespace NSImpFinSize
abbrev ImpFinSizeCoordIdxTheorem (I : Finset CoordIdx) : Type := (n : I) → Fin (Alphabet.size (n : CoordIdx))

theorem coordsOn_extend2_eq (I : Finset CoordIdx) (x : ImpFinSizeCoordIdxTheorem I) : coordsOn I (extend2 I x) = x :=
  funext fun n => dite_eq_left n.2

theorem extend2_coordsOn_eq {Z : Omega → Γ} {I : Finset CoordIdx} (h : DependsOn Z (I : Set CoordIdx)) (ω : Omega) :
    Z (extend2 I (coordsOn I ω)) = Z ω :=
  h fun _ hn => dite_eq_left hn

theorem dependsOn_coordsOn_set_coordIdx (I : Finset CoordIdx) : DependsOn (coordsOn I) (I : Set CoordIdx) :=
  fun _ _ h => funext fun n => h n n.2

theorem loc_coordsOn (I : Finset CoordIdx) : Loc (coordsOn I) := ⟨I, dependsOn_coordsOn_set_coordIdx I⟩

theorem dependsOn {Z : Omega → Γ} {Z' : Omega → Δ} {S : Set CoordIdx} (h : DependsOn Z S) (h' : FactorsThru Z' Z) :
    DependsOn Z' S := fun _ _ e => h' _ _ (h e)

theorem dependsOn_paired_coordIdx_set_coordIdx {Z : Omega → Γ} {Z' : Omega → Δ} {I I' : Finset CoordIdx} (h : DependsOn Z (I : Set CoordIdx))
    (h' : DependsOn Z' (I' : Set CoordIdx)) : DependsOn (paired Z Z') ((I ∪ I' : Finset CoordIdx) : Set CoordIdx) :=
  fun _ _ e => Prod.ext (h fun n hn => e n (by simp [show n ∈ I from hn]))
    (h' fun n hn => e n (by simp [show n ∈ I' from hn]))

theorem factorsThru (Z : Omega → Γ) (f : Γ → Δ) : FactorsThru (fun ω => f (Z ω)) Z := fun _ _ e => congrArg f e

theorem eq_gt_of_exists {Z : Omega → Γ} {A : Omega → Prop} (h : FactorsThru A Z) : ∃ P : Γ → Prop, A = fun ω => P (Z ω) :=
  ⟨fun c => ∃ ω, Z ω = c ∧ A ω, funext fun ω => propext
    ⟨fun a => ⟨ω, rfl, a⟩, fun ⟨ω', e, a⟩ => h ω' ω e ▸ a⟩⟩
end NSImpFinSize

theorem dependsOn_set_coordIdx_iff {Z : Omega → Γ} {I : Finset CoordIdx} :
    DependsOn Z (I : Set CoordIdx) ↔ VarT.Supported (Setoid.ker Z) I :=
  ⟨fun h _ _ e => h (NeZeroImp.ofCoords_iff_mem_eq.1 e), fun h _ _ e => h (NeZeroImp.ofCoords_iff_mem_eq.2 e)⟩

theorem Loc.aux405 {Z : Omega → Γ} {Z' : Omega → Δ} (h : Loc Z) (h' : FactorsThru Z' Z) : Loc Z' :=
  h.imp fun _ hI => NSImpFinSize.dependsOn hI h'
theorem Loc.comp {Z : Omega → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (f ∘ Z) := h.aux405 (NSImpFinSize.factorsThru Z f)
theorem Loc.paired {Z : Omega → Γ} {Z' : Omega → Δ} (h : Loc Z) (h' : Loc Z') : Loc (paired Z Z') :=
  let ⟨_, hI⟩ := h
  let ⟨_, hI'⟩ := h'
  ⟨_, NSImpFinSize.dependsOn_paired_coordIdx_set_coordIdx hI hI'⟩
theorem Loc.piProd {σ : Type} [Finite σ] {Γ : σ → Type} {Z : ∀ α, Omega → Γ α} (h : ∀ α, Loc (Z α)) :
    Loc fun ω α => Z α ω := by
  have := Fintype.ofFinite σ
  choose I hI using h
  refine ⟨Finset.univ.biUnion I, fun ω ω' e => funext fun α => hI α fun n hn => e n ?_⟩
  exact Finset.mem_biUnion.2 ⟨α, Finset.mem_univ α, hn⟩
theorem Loc.range_finite2 {Z : Omega → Γ} (h : Loc Z) : (Set.range Z).Finite := by
  obtain ⟨I, hI⟩ := h
  refine (Set.finite_range fun x => Z (extend2 I x)).subset ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨coordsOn I ω, NSImpFinSize.extend2_coordsOn_eq hI ω⟩

theorem ker_permute_eq_move (g : Ren) (Z : Omega → Γ) : Setoid.ker (permute g Z) = VarT.move g.1 (Setoid.ker Z) := rfl
theorem ker_coordsOn_eq_ofCoords (I : Finset CoordIdx) : Setoid.ker (coordsOn I) = ofCoords I := rfl
theorem permute_eq_iff_mem {g : Ren} {Z : Omega → Γ} : permute g Z = Z ↔ g ∈ fn26 (Setoid.ker Z) := by
  refine ⟨fun h ω => ?_, fun h => funext fun ω => ?_⟩
  · simpa using (congrFun h (g.1 ω)).symm
  · simpa using (h (g.1.symm ω)).symm

namespace NSImpFinSize
theorem permute_mul_eq_permute (g h : Ren) (Z : Omega → Γ) : permute (g * h) Z = permute g (permute h Z) := rfl
theorem permute_inv_eq (g : Ren) (Z : Omega → Γ) : permute g (permute g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)

theorem dependsOn_permute_set_coordIdx {g : Ren} {I : Finset CoordIdx} (hg : Renaming g.1 I) {Z : Omega → Γ}
    (h : DependsOn Z (I : Set CoordIdx)) : DependsOn (permute g Z) (I : Set CoordIdx) :=
  fun _ _ e => h (NeZeroImp.ofCoords_iff_mem_eq.1 (hg.inv2.2 _ _ (NeZeroImp.ofCoords_iff_mem_eq.2 e)))

theorem and10 {Z : Omega → Γ} (h : Loc Z) (g : Ren) :
    ∃ I : Finset CoordIdx, DependsOn Z (I : Set CoordIdx) ∧ Renaming g.1 I := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, tendstoAtTop⟩ := g.2
  exact ⟨I ∪ J, hI.mono (by simp), tendstoAtTop.mono Finset.subset_union_right⟩

theorem dependsOn_set_coordIdx_and {Z : Omega → Γ} {Z' : Omega → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset CoordIdx, DependsOn Z (I : Set CoordIdx) ∧ DependsOn Z' (I : Set CoordIdx) :=
  let ⟨I, hI⟩ := h.paired h'
  ⟨I, fun _ _ e => congrArg Prod.fst (hI e), fun _ _ e => congrArg Prod.snd (hI e)⟩

theorem measurable_coordsOn (I : Finset CoordIdx) : Measurable (coordsOn I) :=
  Measurable.of_eval fun n => measurable_pi_apply n.1

theorem map_coordsOn_real_eq (I : Finset CoordIdx) (x : ImpFinSizeCoordIdxTheorem I) :
    (eqGt12.map (coordsOn I)).real {x} = 1 / Fintype.card (ImpFinSizeCoordIdxTheorem I) := by
  have h : eqGt12.map (coordsOn I) = _ := Measure.infinitePi_map_restrict _
  rw [h, measureReal_def, Measure.pi_singleton]
  simp [ENNReal.toReal_prod]

theorem prOf_eq_gt_eq5 {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (p : Y → Prop) :
    ImpAbbrevAbbrevAux.prOf (fun x => p (e x)) = ImpAbbrevAbbrevAux.prOf p := by
  classical
  unfold ImpAbbrevAbbrevAux.prOf
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e fun x => by simp
end NSImpFinSize

theorem Loc.permute {Z : Omega → Γ} (h : Loc Z) (g : Ren) : Loc (permute g Z) :=
  let ⟨I, hI, hg⟩ := NSImpFinSize.and10 h g
  ⟨I, NSImpFinSize.dependsOn_permute_set_coordIdx hg hI⟩

theorem prOf_eq_prOf3 {A : Omega → Prop} {I : Finset CoordIdx} (h : DependsOn A (I : Set CoordIdx)) : prOf A = prOfImpFinSize I A := by
  classical
  have e : {ω | A ω} = coordsOn I ⁻¹' (Finset.univ.filter fun x => A (extend2 I x) : Finset (NSImpFinSize.ImpFinSizeCoordIdxTheorem I)) := by
    ext ω
    simp [NSImpFinSize.extend2_coordsOn_eq h]
  rw [prOf, e, ← map_measureReal_apply (NSImpFinSize.measurable_coordsOn I) MeasurableSet.of_discrete, ← sum_measureReal_singleton]
  simp only [NSImpFinSize.map_coordsOn_real_eq, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  unfold prOfImpFinSize ImpAbbrevAbbrevAux.prOf
  congr

theorem prOf_permute_eq_prOf (g : Ren) {A : Omega → Prop} (h : Loc A) : prOf (permute g A) = prOf A := by
  obtain ⟨I, hI, hg⟩ := NSImpFinSize.and10 h g
  let f : NSImpFinSize.ImpFinSizeCoordIdxTheorem I → NSImpFinSize.ImpFinSizeCoordIdxTheorem I := fun x => coordsOn I (g.1.symm (extend2 I x))
  have inj : Function.Injective f := fun x y e => by
    have := hg.2 _ _ e
    rw [g.1.apply_symm_apply, g.1.apply_symm_apply] at this
    exact (NSImpFinSize.coordsOn_extend2_eq I x).symm.trans (Eq.trans this (NSImpFinSize.coordsOn_extend2_eq I y))
  rw [prOf_eq_prOf3 hI, prOf_eq_prOf3 (NSImpFinSize.dependsOn_permute_set_coordIdx hg hI), prOfImpFinSize, prOfImpFinSize,
    ← NSImpFinSize.prOf_eq_gt_eq5 (Equiv.ofBijective f inj.bijective_of_finite) fun x => A (extend2 I x)]
  exact congrArg ImpAbbrevAbbrevAux.prOf (funext fun x => (NSImpFinSize.extend2_coordsOn_eq hI _).symm)

namespace NSImpFinSize
theorem zero_le_prOf2 (A : Omega → Prop) : 0 ≤ prOf A := measureReal_nonneg
theorem prOf_le_one2 (A : Omega → Prop) : prOf A ≤ 1 := measureReal_le_one
theorem prOf_eq_prOf2 {A B : Omega → Prop} (h : ∀ ω, A ω ↔ B ω) : prOf A = prOf B :=
  congrArg prOf (funext fun ω => propext (h ω))
theorem prOf_eq_one {A : Omega → Prop} (h : ∀ ω, A ω) : prOf A = 1 := by
  rw [prOf, Set.eq_univ_of_forall (s := {ω | A ω}) h, probReal_univ]
theorem prOf_eq_zero {A : Omega → Prop} (h : ∀ ω, ¬ A ω) : prOf A = 0 := by
  rw [prOf, Set.eq_empty_of_forall_notMem (s := {ω | A ω}) h, measureReal_empty]

theorem measurableSet_abs {A : Omega → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  have e : {ω | A ω} = coordsOn I ⁻¹' {x | A (extend2 I x)} := by
    ext ω
    simp [extend2_coordsOn_eq hI]
  exact e ▸ measurable_coordsOn I MeasurableSet.of_discrete

theorem zero_lt_prOf {A : Omega → Prop} (h : Loc A) {ω : Omega} (hω : A ω) : 0 < prOf A := by
  classical
  obtain ⟨I, hI⟩ := h
  rw [prOf_eq_prOf3 hI, prOfImpFinSize, ImpAbbrevAbbrevAux.prOf]
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨coordsOn I ω, ?_⟩)) (Nat.cast_pos.2 Fintype.card_pos)
  simpa [extend2_coordsOn_eq hI] using hω

theorem sum_mem_prOf_eq_gt_eq_and {Z : Omega → Γ} {A : Omega → Prop} (eqGt5 : Loc Z) (hA : Loc A) {s : Finset Γ}
    (hs : ∀ ω, A ω → Z ω ∈ s) : ∑ c ∈ s, prOf (fun ω => Z ω = c ∧ A ω) = prOf A := by
  have e : {ω | A ω} = ⋃ c ∈ s, {ω | Z ω = c ∧ A ω} := by
    ext ω
    simpa using hs ω
  rw [prOf, e, measureReal_biUnion_finset]
  · rfl
  · exact fun c _ c' _ ne => Set.disjoint_left.2 fun ω h h' => ne (h.1.symm.trans h'.1)
  · exact fun c _ => measurableSet_abs ((eqGt5.paired hA).comp fun x => x.1 = c ∧ x.2)

open Classical in
theorem prOf_eq_gt_eq_prOf_eq {Z : Omega → Γ} (eqGt5 : Loc Z) (P : Γ → Prop) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    prOf (fun ω => P (Z ω)) = ∑ c ∈ s.filter P, prOf fun ω => Z ω = c := by
  rw [← sum_mem_prOf_eq_gt_eq_and (A := fun ω => P (Z ω)) eqGt5 (eqGt5.comp P) (s := s.filter P) fun ω h => Finset.mem_filter.2 ⟨hs ω, h⟩]
  refine Finset.sum_congr rfl fun c hc => prOf_eq_prOf2 fun ω => ⟨And.left, fun e => ⟨e, ?_⟩⟩
  exact (e ▸ (Finset.mem_filter.1 hc).2 : P (Z ω))

theorem mem39 {Z : Omega → Γ} (h : Loc Z) : ∃ s : Finset Γ, ∀ ω, Z ω ∈ s :=
  ⟨h.range_finite2.toFinset, fun ω => by simp⟩

theorem sum_mem_prOf_eq_eq {Z : Omega → Γ} (eqGt5 : Loc Z) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    ∑ c ∈ s, prOf (fun ω => Z ω = c) = 1 := by
  have h := sum_mem_prOf_eq_gt_eq_and (A := fun _ => True) eqGt5 (eqGt5.comp fun _ => True) (s := s) fun ω _ => hs ω
  rw [prOf_eq_one fun _ => trivial] at h
  simpa using h

theorem prOf_eq_gt_eq4 [Fintype Γ] {E : Omega → Γ} (h : IsUniform E) (P : Γ → Prop) : prOf (fun ω => P (E ω)) = ImpAbbrevAbbrevAux.prOf P := by
  rw [prOf_eq_gt_eq_prOf_eq h.1 P (s := Finset.univ) fun _ => Finset.mem_univ _, ImpAbbrevAbbrevAux.prOf]
  simp [h.2, div_eq_mul_inv]

theorem prOf_eq_gt_and {A A' : Omega → Prop} {I I' : Finset CoordIdx} (h : DependsOn A (I : Set CoordIdx))
    (h' : DependsOn A' (I' : Set CoordIdx)) (hd : Disjoint I I') : prOf (fun ω => A ω ∧ A' ω) = prOf A * prOf A' := by
  have coords : ProbabilityTheory.iIndepFun (fun n (ω : Omega) => ω n) eqGt12 :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have ind := (coords.indepFun_finset I I' hd measurable_pi_apply).measure_inter_preimage_eq_mul
    {x | A (extend2 I x)} {x | A' (extend2 I' x)} MeasurableSet.of_discrete MeasurableSet.of_discrete
  have e : (fun (ω : Omega) (n : I) => ω n) ⁻¹' {x | A (extend2 I x)} = {ω | A ω} :=
    Set.ext fun ω => (extend2_coordsOn_eq h ω).to_iff
  have e' : (fun (ω : Omega) (n : I') => ω n) ⁻¹' {x | A' (extend2 I' x)} = {ω | A' ω} :=
    Set.ext fun ω => (extend2_coordsOn_eq h' ω).to_iff
  rw [e, e'] at ind
  exact (congrArg ENNReal.toReal ind).trans ENNReal.toReal_mul
end NSImpFinSize

end CoreLib.ModP
