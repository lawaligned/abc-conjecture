module

public import Arithmetic.CoreLib.ModP.IsUniformPairedIffIsUniform

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace CoreLib.ModP
variable {Γ Δ Θ : Type}

namespace NSImpFinSize
theorem prOf_eq_gt_eq_prOf_impFin_eq {Z : Omega → Γ} {I : Finset CoordIdx} (h : DependsOn Z (I : Set CoordIdx)) (P : Γ → Prop) :
    prOf (fun ω => P (Z ω)) = ImpAbbrevAbbrevAux.prOf fun x : ImpFinSizeCoordIdxTheorem I => P (Z (extend2 I x)) :=
  prOf_eq_prOf3 (dependsOn h (factorsThru Z P))

theorem eq_impFin_eq_gt {Z : Omega → Γ} {I : Finset CoordIdx} (h : DependsOn Z (I : Set CoordIdx)) :
    H Z = ImpAbbrevAbbrevAux.H fun x : ImpFinSizeCoordIdxTheorem I => Z (extend2 I x) := by
  classical
  rw [H, ImpAbbrevAbbrevAux.H, finsum_eq_sum_of_support_subset (s := Finset.univ.image fun x : ImpFinSizeCoordIdxTheorem I => Z (extend2 I x))]
  · exact Finset.sum_congr (by congr) fun c _ => congrArg _ (prOf_eq_gt_eq_prOf_impFin_eq h (· = c))
  · intro c hc
    by_contra hc'
    refine hc ((congrArg _ (prOf_eq_zero fun ω e => hc' ?_)).trans Real.negMulLog_zero)
    exact Finset.mem_image.2 ⟨coordsOn I ω, Finset.mem_univ _, (extend2_coordsOn_eq h ω).trans e⟩

theorem dependsOn_paired {Z : Omega → Γ} {Z' : Omega → Δ} {S : Set CoordIdx} (h : DependsOn Z S) (h' : DependsOn Z' S) :
    DependsOn (paired Z Z') S := fun _ _ e => Prod.ext (h e) (h' e)
end NSImpFinSize

theorem eq_entropy_ker {Z : Omega → Γ} {I : Finset CoordIdx} (h : DependsOn Z (I : Set CoordIdx)) : H Z = entropy I (Setoid.ker Z) := by
  rw [NSImpFinSize.eq_impFin_eq_gt h, fin_size_eq_gt_of_entropy_eq]
  exact ImpAbbrevAbbrevAux.eq204 fun _ _ => Quotient.eq
theorem zero_le24 (Z : Omega → Γ) : 0 ≤ H Z :=
  finsum_nonneg fun _ => Real.negMulLog_nonneg (NSImpFinSize.zero_le_prOf2 _) (NSImpFinSize.prOf_le_one2 _)
theorem IsUniform.H [Fintype Γ] {E : Omega → Γ} (h : IsUniform E) : H E = Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h.1
  rw [NSImpFinSize.eq_impFin_eq_gt hI]
  exact ImpAbbrevAbbrevAux.eq_log_card fun c => (NSImpFinSize.prOf_eq_gt_eq_prOf_impFin_eq hI (· = c)).symm.trans (h.2 c)
theorem le199 {Z : Omega → Γ} {Z' : Omega → Δ} (h : Loc Z) (h' : FactorsThru Z' Z) : H Z' ≤ H Z := by
  obtain ⟨I, hI⟩ := h
  rw [NSImpFinSize.eq_impFin_eq_gt hI, NSImpFinSize.eq_impFin_eq_gt (NSImpFinSize.dependsOn hI h')]
  exact ImpAbbrevAbbrevAux.le131 fun _ _ => h' _ _
theorem le_add10 {Z : Omega → Γ} {Z' : Omega → Δ} (h : Loc Z) (h' : Loc Z') : H (paired Z Z') ≤ H Z + H Z' := by
  obtain ⟨I, hI, hI'⟩ := NSImpFinSize.dependsOn_set_coordIdx_and h h'
  rw [NSImpFinSize.eq_impFin_eq_gt hI, NSImpFinSize.eq_impFin_eq_gt hI', NSImpFinSize.eq_impFin_eq_gt (NSImpFinSize.dependsOn_paired hI hI')]
  exact ImpAbbrevAbbrevAux.le_add10 _ _
theorem Indep.H {Z : Omega → Γ} {Z' : Omega → Δ} (h : Indep Z Z') : H (paired Z Z') = H Z + H Z' := by
  obtain ⟨I, hI, hI'⟩ := NSImpFinSize.dependsOn_set_coordIdx_and h.1 h.2.1
  rw [NSImpFinSize.eq_impFin_eq_gt hI, NSImpFinSize.eq_impFin_eq_gt hI', NSImpFinSize.eq_impFin_eq_gt (NSImpFinSize.dependsOn_paired hI hI')]
  refine ImpAbbrevAbbrevAux.eq_gt_eq_add fun a b => ?_
  rw [← NSImpFinSize.prOf_eq_gt_eq_prOf_impFin_eq hI (· = a), ← NSImpFinSize.prOf_eq_gt_eq_prOf_impFin_eq hI' (· = b), ← h.2.2]
  exact (NSImpFinSize.prOf_eq_gt_eq_prOf_impFin_eq (NSImpFinSize.dependsOn_paired hI hI') fun x => x.1 = a ∧ x.2 = b).symm
theorem paired_sub_le_binEntropy {Z Z' : Omega → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ} (hN : (Set.range Z).ncard ≤ N) :
    H (paired Z Z') - H Z' ≤ Real.binEntropy (prOf fun ω => Z ω ≠ Z' ω) + (prOf fun ω => Z ω ≠ Z' ω) * Real.log N := by
  obtain ⟨I, hI, hI'⟩ := NSImpFinSize.dependsOn_set_coordIdx_and h h'
  have field119 := ImpAbbrevAbbrevAux.eqGt_le_binEntropy_prOf (fun x : NSImpFinSize.ImpFinSizeCoordIdxTheorem I => Z (extend2 I x)) (fun x => Z' (extend2 I x)) id h.range_finite2.toFinset
    fun x => by simp
  have log : Real.log h.range_finite2.toFinset.card ≤ Real.log N :=
    Real.log_le_log (Nat.cast_pos.2 (Finset.card_pos.2 ⟨Z 0, by simp⟩))
      (Nat.cast_le.2 (Set.ncard_eq_toFinset_card _ h.range_finite2 ▸ hN))
  rw [NSImpFinSize.eq_impFin_eq_gt hI', NSImpFinSize.eq_impFin_eq_gt (NSImpFinSize.dependsOn_paired hI hI'),
    NSImpFinSize.prOf_eq_gt_eq_prOf_impFin_eq (NSImpFinSize.dependsOn_paired hI hI') fun x => x.1 ≠ x.2]
  exact field119.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left log (ImpAbbrevAbbrevAux.zero_le_prOf2 _)))
theorem le_binEntropy_prOf_eq [Fintype Γ] {Z : Omega → Γ} (h : Loc Z) (c₀ : Γ) : H Z ≤ Real.binEntropy (prOf fun ω => Z ω ≠ c₀) +
    (prOf fun ω => Z ω ≠ c₀) * Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  have field119 := ImpAbbrevAbbrevAux.field119 (fun x : NSImpFinSize.ImpFinSizeCoordIdxTheorem I => Z (extend2 I x)) (fun _ => ()) fun _ => c₀
  have unit : ImpAbbrevAbbrevAux.H (fun _ : NSImpFinSize.ImpFinSizeCoordIdxTheorem I => ()) ≤ 0 := by simpa using ImpAbbrevAbbrevAux.le_log_card2 fun _ : NSImpFinSize.ImpFinSizeCoordIdxTheorem I => ()
  have mono : ImpAbbrevAbbrevAux.H (fun x : NSImpFinSize.ImpFinSizeCoordIdxTheorem I => Z (extend2 I x)) ≤ ImpAbbrevAbbrevAux.H fun x : NSImpFinSize.ImpFinSizeCoordIdxTheorem I => (Z (extend2 I x), ()) :=
    ImpAbbrevAbbrevAux.le131 fun _ _ => congrArg Prod.fst
  rw [NSImpFinSize.eq_impFin_eq_gt hI, NSImpFinSize.prOf_eq_gt_eq_prOf_impFin_eq hI (· ≠ c₀)]
  rw [ImpAbbrevAbbrevAux.eqGtSubSectionTheorem] at field119
  linarith

end CoreLib.ModP
