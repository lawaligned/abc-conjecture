module

public import Arithmetic.CoreLib.ModP.PermutePairedEqPaired
import Arithmetic.CoreLib.ModP.DistProjPowEq

@[expose] public section

noncomputable section
namespace CoreLib.ModP.NSOneAndImp
open Convexity

variable {X : Type} [MulAction Ren X]

def absRenFinset (X : Type) [MulAction Ren X] (Q : Ren → Finset CoordIdx → Prop) (J : Finset CoordIdx) : Set X :=
  {y | ∀ (g : Ren) (I' : Finset CoordIdx), Q g I' → Renaming g.1 I' → Disjoint I' J → g • y = y}

theorem monotone_absRen (Q : Ren → Finset CoordIdx → Prop) : Monotone (absRenFinset X Q) :=
  fun _ _ tendstoAtTop _ hy g I' hQ hg hd => hy g I' hQ hg (hd.mono_right tendstoAtTop)

def RenI''Finset (Q : Ren → Finset CoordIdx → Prop) (A : Finset CoordIdx) : Prop :=
  ∀ (σ g : Ren) (S I' I'' : Finset CoordIdx), Renaming σ.1 S → Disjoint A S →
    (∀ B ⊆ A, Disjoint B I' → Disjoint B I'') → Q g I' → Q (σ⁻¹ * g * σ) I''

theorem smul_eq_smul16 {σ g : Ren} {y : X} (h : (σ⁻¹ * g * σ) • y = y) : g • σ • y = σ • y := by
  rw [← mul_smul, ← mul_inv_cancel_left σ (g * σ), mul_smul, ← mul_assoc, h]

theorem smul_mem_absRen {Q : Ren → Finset CoordIdx → Prop} {A J J' : Finset CoordIdx} (hQ : RenI''Finset Q A) {σ : Ren}
    (hσ : ExistsImpPerm σ J J') (hA : Disjoint A (J ∪ J')) {y : X} (hy : y ∈ absRenFinset X Q J) : σ • y ∈ absRenFinset X Q J' := by
  intro g I' q hg hd
  obtain ⟨I'', hg', tendstoAtTop, hB⟩ := disjoint_i'' hσ hg
  exact smul_eq_smul16 (hy _ I'' (hQ σ g _ I' I'' hσ.renaming.1 hA (fun B hBA => hB B (hA.mono_left hBA)) q)
    hg' (tendstoAtTop hd))

variable [MetricSpace X] [Convexity X] [IsIsometricSMul Ren X]

theorem isClosedConvex_absRen {o : X} (ho : ∀ g : Ren, g • o = o) (Q : Ren → Finset CoordIdx → Prop) (J : Finset CoordIdx) :
    IsClosedConvex (absRenFinset X Q J) := by
  refine ⟨?_, fun x hx y hy t ht g I' q hg hd => ?_, o, fun g _ _ _ _ => ho g⟩
  · simp only [absRenFinset, Set.ofPred_forall]
    refine isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq (isometry_smul X g).continuous continuous_id
  · rw [smul_geodPt_eq_geodPt_smul g x y ht, hx g I' q hg hd, hy g I' q hg hd]

theorem proj_absRen_eq_proj {o : X} (ho : ∀ g : Ren, g • o = o) {Q : Ren → Finset CoordIdx → Prop} {A : Finset CoordIdx}
    (hQ : RenI''Finset Q A) {u : X}
    (hu : ∀ (g : Ren) (I' : Finset CoordIdx), Renaming g.1 I' → Disjoint A I' → g • u = u)
    {J : Finset CoordIdx} (tendstoAtTop : Disjoint J A) : proj (absRenFinset X Q J) u = proj (absRenFinset X Q ∅) u := by
  have cc := isClosedConvex_absRen ho Q
  let D : Set X := ⋃ J : Finset CoordIdx, absRenFinset X Q (J \ A)
  have hD : IsClosedConvex (closure D) :=
    (closure_tendsto_eq_gt_proj (fun J => cc (J \ A))
      (fun _ _ h => monotone_absRen Q (Finset.sdiff_subset_sdiff h le_rfl)) u).1
  have sub : ∀ J, Disjoint J A → absRenFinset X Q J ⊆ D := fun J tendstoAtTop =>
    Set.subset_iUnion_of_subset J (by rw [Finset.sdiff_eq_self_of_disjoint tendstoAtTop])
  have fixed : proj (closure D) u ∈ absRenFinset X Q ∅ := fun g I' q hg _ => by
    refine proj_closure_mem (L := {y | g • y = y}) hD
      (isClosed_eq (isometry_smul X g).continuous continuous_id) u fun y hy => ?_
    obtain ⟨J, hy⟩ := Set.mem_iUnion.1 hy
    obtain ⟨σ, J', aux55, hσ⟩ := disjoint_union_and_existsImp (J \ A) (A ∪ I')
    simp only [Finset.disjoint_union_right] at aux55
    have hA : Disjoint A (J \ A ∪ J') := Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, aux55.2.1.symm⟩
    have mem := smul_mem_absRen hQ hσ hA hy
    refine ⟨σ • y, sub J' aux55.2.1 mem, mem g I' q hg aux55.2.2.symm, le_of_eq ?_⟩
    rw [← dist_smul σ u y, hu σ _ hσ.renaming.1 hA]
  have statement_eq : ∀ J, Disjoint J A → proj (absRenFinset X Q J) u = proj (closure D) u := fun J tendstoAtTop =>
    proj_eq_proj (cc J) hD ((sub J tendstoAtTop).trans subset_closure) (monotone_absRen Q (Finset.empty_subset J) fixed)
  rw [statement_eq J tendstoAtTop, statement_eq ∅ (Finset.disjoint_empty_left A)]

end CoreLib.ModP.NSOneAndImp
