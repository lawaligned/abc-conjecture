module

public import Arithmetic.CoreLib.CarrierEqAbsRenamingMulMem

@[expose] public section

noncomputable section
namespace CoreLib
namespace NSEq31

theorem eq348 {g : Equiv.Perm (Sample CoordIdx)} {S : Finset CoordIdx} (hg : Renaming g S) (ω : Sample CoordIdx)
    {n : CoordIdx} (hn : n ∉ S) : g ω n = ω n := congrFun (hg.1 ω) ⟨n, hn⟩

theorem ofCoords2 {g : Equiv.Perm (Sample CoordIdx)} {S I : Finset CoordIdx} (hg : Renaming g S)
    (hd : Disjoint S I) (ω : Sample CoordIdx) : ofCoords I (g ω) ω :=
  funext fun n => eq348 hg ω (Finset.disjoint_right.1 hd n.2)

private theorem eq316 {g h : Equiv.Perm (Sample CoordIdx)} {S T : Finset CoordIdx} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) (ω : Sample CoordIdx) {n : CoordIdx} (hn : n ∉ T) :
    g (h ω) n = h (g ω) n := by
  rw [eq348 hh _ hn]
  by_cases hS : n ∈ S
  · exact congrFun (hg.2 _ _ (ofCoords2 hh hd.symm ω)) ⟨n, hS⟩
  · rw [eq348 hg _ hS, eq348 hg _ hS, eq348 hh _ hn]

theorem mul_eq_mul4 {g h : Equiv.Perm (Sample CoordIdx)} {S T : Finset CoordIdx} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) : g * h = h * g := by
  ext1 ω
  funext n
  by_cases hn : n ∈ T
  · exact (eq316 hh hg hd.symm ω (Finset.disjoint_right.1 hd hn)).symm
  · exact eq316 hg hh hd ω hn

theorem renaming_inv_mul {s g : Equiv.Perm (Sample CoordIdx)} {T T' : Finset CoordIdx} (hg : Renaming g T)
    (h6 : (ofCoords T).move s = ofCoords T') (hoff : (offPart T).move s = offPart T') : Renaming (s * g * s⁻¹) T' := by
  rw [Renaming, ← h6, ← hoff]
  refine ⟨fun ω => ?_, fun ω ω' hω => ?_⟩
  · change offPart T (s.symm (s (g (s.symm ω)))) (s.symm ω)
    rw [s.symm_apply_apply]
    exact hg.1 _
  · change ofCoords T (s.symm (s (g (s.symm ω)))) (s.symm (s (g (s.symm ω'))))
    rw [s.symm_apply_apply, s.symm_apply_apply]
    exact hg.2 _ _ hω

theorem ofCoords_le_ofCoords2 {I J : Finset CoordIdx} (h : I ⊆ J) : ofCoords J ≤ ofCoords I :=
  fun _ _ e => funext fun n => congrFun e ⟨n, h n.2⟩

theorem le259 {Z Z' : VarT CoordIdx} (h : Z ≤ Z') : fn26 Z ≤ fn26 Z' := fun _ hg ω => h (hg ω)

variable (I I' : Finset CoordIdx)

def fn79 (S : Finset CoordIdx) : Subgroup (RenamingGroup CoordIdx) :=
  fn26 (ofCoords (I ∩ I')) ⊓ (carrierEqAbsRenamingMul_mem' (S \ (I \ I'))).subgroupOf (RenamingGroup CoordIdx)

variable {I I'}

theorem mem_iff_mem_ofCoords {S : Finset CoordIdx} {g : RenamingGroup CoordIdx} :
    g ∈ fn79 I I' S ↔ g ∈ fn26 (ofCoords (I ∩ I')) ∧ Renaming g.1 (S \ (I \ I')) := Iff.rfl

theorem monotone23 : Monotone (fn79 I I') := fun _ _ h _ hg =>
  mem_iff_mem_ofCoords.2 ⟨hg.1, (mem_iff_mem_ofCoords.1 hg).2.mono (Finset.sdiff_subset_sdiff_left _ h)⟩

theorem le_ofCoords (S : Finset CoordIdx) : fn79 I I' S ≤ fn26 (ofCoords I) := fun g hg ω => funext fun n => by
  obtain ⟨hstab, h6⟩ := mem_iff_mem_ofCoords.1 hg
  by_cases hn : n.1 ∈ I'
  · exact congrFun (hstab ω) ⟨n, Finset.mem_inter.2 ⟨n.2, hn⟩⟩
  · exact eq348 h6 ω fun hS => (Finset.mem_sdiff.1 hS).2 (Finset.mem_sdiff.2 ⟨n.2, hn⟩)

theorem mem_ofCoords_and_mem (S : Finset CoordIdx) {g : RenamingGroup CoordIdx} (hg : g ∈ fn26 (ofCoords (I ∩ I'))) :
    ∃ s : RenamingGroup CoordIdx, s ∈ fn26 (ofCoords I') ∧ (∀ h ∈ fn79 I I' S, s * h = h * s) ∧
      ∃ S', s * g * s⁻¹ ∈ fn79 I I' S' := by
  obtain ⟨T, hT⟩ := g.2
  obtain ⟨σ, size, eq571, aux55, supp⟩ := eq_of_exists_perm (I \ I') (I' ∪ S ∪ T)
  obtain ⟨s, hs, -, h6⟩ := renaming_and_eq_and σ (fun n => congrArg (· + 2) (size n)) _ supp
  have h8 : ∀ {B}, B ⊆ I' ∪ S ∪ T → Disjoint ((I \ I').image σ) B := fun hB =>
    aux55.mono_right (hB.trans Finset.subset_union_left)
  have pred5 : (⟨s, _, hs⟩ : RenamingGroup CoordIdx) ∈ fn26 (ofCoords I') := ofCoords2 hs <|
    Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint,
      h8 (Finset.subset_union_left.trans Finset.subset_union_left)⟩
  refine ⟨⟨s, _, hs⟩, pred5, fun h hh => Subtype.ext ?_, T.image σ, mem_iff_mem_ofCoords.2 ⟨?_, ?_⟩⟩
  · refine mul_eq_mul4 hs (mem_iff_mem_ofCoords.1 hh).2 (Finset.disjoint_union_left.2 ⟨Finset.disjoint_sdiff, h8 ?_⟩)
    exact Finset.sdiff_subset.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  · have pred4 := le259 (ofCoords_le_ofCoords2 (Finset.inter_subset_right (s₁ := I))) pred5
    exact mul_mem (mul_mem pred4 hg) (inv_mem pred4)
  · have d4 : Disjoint (T.image σ) (I \ I') := Finset.disjoint_left.2 fun n hn tendstoAtTop => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hn
      have back : σ (σ t) = t := congrArg (fun τ : Equiv.Perm CoordIdx => τ t) eq571
      exact Finset.disjoint_left.1 (h8 Finset.subset_union_right) (Finset.mem_image.2 ⟨_, tendstoAtTop, back⟩) ht
    rw [Finset.sdiff_eq_self_of_disjoint d4]
    exact renaming_inv_mul hT (h6 T).1 (h6 T).2

end NSEq31
end CoreLib
