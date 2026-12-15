import Arithmetic.ExplicitBounds.NSEqGtImp.GlobalSystemDegreeFnFinsetPrimes
import Arithmetic.CoreLib.FieldSystem.FieldSystem
import Arithmetic.CoreLib.FinSystem.Closed2EqGtAbs
import Arithmetic.CoreLib.NSDisjointAndMove.DisjointAndRenamingOne
import Arithmetic.CoreLib.RFiltration.AverageEqZero
import Arithmetic.CoreLib.NeZeroImp.ToOrderIsoMoveSymm

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSEqGtImp
open CoreLib CoreLib.NSAbsFinEq MetricCone

section FieldSystem
variable {K : Type} [Field K]

private def StructAbsExistsIsTameTheoremMono (A : FieldSystem K) (I : Finset CoordIdx) {ι : Type} [Fintype ι]
    (S : A.M.Sub ι) : Prop :=
  LatticeSystem.Struct70 (absExistsAnd VarPath.IsTame A.F I) ι S

private theorem StructAbsExistsIsTameTheoremMono.mono {A : FieldSystem K} {I J : Finset CoordIdx} {ι : Type} [Fintype ι]
    {S : A.M.Sub ι} (h : StructAbsExistsIsTameTheoremMono A I S) (le : I ⊆ J) : StructAbsExistsIsTameTheoremMono A J S :=
  LatticeSystem.Struct70.mono (𝒰 := absExistsAnd VarPath.IsTame A.F I) (𝒱 := absExistsAnd VarPath.IsTame A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.tame2 le, e⟩) h

private theorem Struct70.structAbs {A : FieldSystem K} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : A.Struct70 S) : ∃ I, StructAbsExistsIsTameTheoremMono A I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, StructAbsExistsIsTameTheoremMono A I S) →
      (∃ I, StructAbsExistsIsTameTheoremMono A I T) → ∃ I, StructAbsExistsIsTameTheoremMono A I S ∧ StructAbsExistsIsTameTheoremMono A I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
    ⟨I ∪ J, a.mono Finset.subset_union_left, b.mono Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a

private theorem subset_and_disjoint_and (A : FieldSystem K) (prod : FinsetDisjointImp VarPath.IsTame A.F) {y : A.M.F}
    (fin : (Set.range y.step).Finite) (fn129 : ∀ a, A.Struct70 (y.step a)) (mean : y.average = 0)
    (N : Finset CoordIdx) :
    ∃ (g : RenamingGroup CoordIdx) (I I' : Finset CoordIdx), N ⊆ I ∧ Disjoint I I' ∧ (ofCoords I).move g.1 = ofCoords I' ∧
      dist y (A.eqEq9 g y) ^ 2 = 2 * nrm y ^ 2 := by
  choose! J tendstoAtTop using fun (S : A.M.Sub Unit) (hS : A.Struct70 S) => Struct70.structAbs hS
  set I := fin.toFinset.biUnion J ∪ N
  obtain ⟨I', g, hd, -, x2, x3⟩ := NSDisjointAndMove.disjoint_and_renaming_one I
  have on : ∀ a, StructAbsExistsIsTameTheoremMono A I (y.step a) := fun a =>
    (tendstoAtTop _ (fn129 a)).mono ((Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩)).trans
      Finset.subset_union_left)
  have field137 : ∀ a, StructAbsExistsIsTameTheoremMono A I' ((A.eqEq9 g y).step a) := fun a =>
    (A.act.hom g).fn212 (𝒰 := absExistsAnd VarPath.IsTame A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move x2 x3, e ▸ A.aux68 g x b hx⟩) (on a)
  have zero : ∀ I a, StructAbsExistsIsTameTheoremMono A I ((0 : A.M.F).step a) := fun I a => by
    rw [RFiltration.zero_rFiltration_step_zero]
    split_ifs
    exacts [LatticeSystem.Struct70.top _, LatticeSystem.Struct70.bot _]
  have field35 := FinSystem.Indep.dist_pow_eq_dist_pow_add_dist (prod.aux451 hd) (LatticeSystem.closed2_eq_gt_abs _) (LatticeSystem.closed2_eq_gt_abs _) A.mass
    on (zero _) (zero _) field137 (mean.trans RFiltration.zero_average_eq_zero.symm)
  rw [zero_eq, zero_eq10, dist_comm 0, ← MetricCone.nrm, ← MetricCone.nrm, ← inner__eq_nrm_pow2 (A.eqEq9 g y), A.inner__eqEq_eq_inner_,
    inner__eq_nrm_pow2] at field35
  exact ⟨g, I, I', Finset.subset_union_right, hd, x2, field35.trans (two_mul _).symm⟩

end FieldSystem

private theorem dependsOn_permute_set_coordIdx {Γ : Type} {g : RenamingGroup} {I I' N : Finset CoordIdx} (hN : N ⊆ I)
    (mv : (ofCoords I).move g.1 = ofCoords I') (E : Omega → Γ) (hE : DependsOn E (N : Set CoordIdx)) :
    DependsOn (permute g E) (I' : Set CoordIdx) := by
  intro ω ω' e
  have h : (ofCoords I') ω ω' := NeZeroImp.ofCoords_iff_mem_eq.2 fun n hn => e n hn
  rw [← mv] at h
  exact hE fun n hn => NeZeroImp.ofCoords_iff_mem_eq.1 (NeZeroImp.move_iff_symm.1 h) n (hN hn)

theorem globalSystem46 : GlobalSystemRangeStepImp := by
  intro A y hy N
  have hm : CoreLib.totalOf (A.M.Sub Unit) = 1 := A.mass
  have fin : (Set.range y.average2.step).Finite :=
    hy.1.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - -y.average, rfl⟩)
  obtain ⟨g, I, I', hN, hd, mv, field35⟩ := subset_and_disjoint_and A.toFieldSystem A.prod fin
    (fun a => hy.2 (a - -y.average)) (RFiltration.average_eq_zero5 hm y) N
  refine ⟨g, I', hd.mono_left hN, ?_, dependsOn_permute_set_coordIdx hN mv⟩
  have eqEq_average_eq_eqEq_average : (A.eqEq9 g y).average2 = A.eqEq9 g y.average2 := by
    change (A.eqEq9 g y).aux30 (-(A.eqEq9 g y).average) = A.eqEq9 g (y.aux30 (-y.average))
    rw [A.toFieldSystem.eqEq_average_eq_average, A.toFieldSystem.eqEq_aux_eq_eqEq_aux]
  change dist y (A.eqEq9 g y) ^ 2 = 2 * nrm y.average2 ^ 2
  rw [RFiltration.dist_pow_eq_dist_average_pow_add hm, eqEq_average_eq_eqEq_average, A.toFieldSystem.eqEq_average_eq_average, sub_self, zero_pow two_ne_zero,
    add_zero]
  exact field35

end ExplicitBounds2.NSEqGtImp
