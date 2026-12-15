module

public import Arithmetic.CoreLib.ConvexityImports
public import Arithmetic.CoreLib.CarrierEqAbsRenamingMulMem
import Arithmetic.CoreLib.NSEq.MemOfCoordsAndMem

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity NSEq31
set_option warn.classDefReducibility false
universe u

variable {X : Type} [MetricSpace X] [Convexity X] [MulAction (RenamingGroup CoordIdx) X] [IsIsometricSMul (RenamingGroup CoordIdx) X]

abbrev fixedPointsOmitMetricSpace (X : Type) [MulAction (RenamingGroup CoordIdx) X] (Z : VarT CoordIdx) : Set X := MulAction.fixedPoints (fn26 Z) X

omit [MetricSpace X] [Convexity X] [IsIsometricSMul (RenamingGroup CoordIdx) X] in
private theorem mem_fixedPoints_iff_mem {H : Subgroup (RenamingGroup CoordIdx)} {p : X} :
    p ∈ MulAction.fixedPoints H X ↔ ∀ g ∈ H, g • p = p := ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.1 g.2⟩

omit [MetricSpace X] [Convexity X] [IsIsometricSMul (RenamingGroup CoordIdx) X] in
private theorem fixedPoints_subset_fixedPoints {H H' : Subgroup (RenamingGroup CoordIdx)} (h : H ≤ H') :
    MulAction.fixedPoints H' X ⊆ MulAction.fixedPoints H X :=
  fun _ hp => mem_fixedPoints_iff_mem.2 fun g hg => mem_fixedPoints_iff_mem.1 hp g (h hg)

private theorem isClosedConvex3 (h : (MulAction.fixedPoints (RenamingGroup CoordIdx) X).Nonempty) (H : Subgroup (RenamingGroup CoordIdx)) :
    IsClosedConvex (MulAction.fixedPoints H X) :=
  have : IsIsometricSMul H X := ⟨fun g => isometry_smul X g.1⟩
  isClosedConvex4 (h.imp fun _ hp g => hp g.1)

private theorem proj_smul_eq_smul {K K' : Set X} (hK : IsClosedConvex K) (g : RenamingGroup CoordIdx) (e : ∀ y, g • y ∈ K' ↔ y ∈ K)
    (p : X) : proj K' (g • p) = g • proj K p := by
  have image : (g • ·) '' K = K' := by
    ext y
    exact ⟨fun ⟨z, hz, hy⟩ => hy ▸ (e z).2 hz, fun hy => ⟨g⁻¹ • y, (e _).1 (by simpa using hy), by simp⟩⟩
  rw [← image]
  exact (proj_eq_proj3 (isometry_smul X g) hK p).symm

private theorem smul_proj_fixedPoints_eq (h : (MulAction.fixedPoints (RenamingGroup CoordIdx) X).Nonempty) {H : Subgroup (RenamingGroup CoordIdx)}
    {s : RenamingGroup CoordIdx} (comm : ∀ g ∈ H, s * g = g * s) {p : X} (hp : s • p = p) :
    s • proj (MulAction.fixedPoints H X) p = proj (MulAction.fixedPoints H X) p := by
  rw [← proj_smul_eq_smul (K' := MulAction.fixedPoints H X) (isClosedConvex3 h H) s, hp]
  intro y
  refine mem_fixedPoints_iff_mem.trans (.trans (forall₂_congr fun g hg => ?_) mem_fixedPoints_iff_mem.symm)
  rw [← mul_smul, ← comm g hg, mul_smul, smul_left_cancel_iff]

omit [Convexity X] in
private theorem dist_smul_le_mul {g s : RenamingGroup CoordIdx} {q q'' : X} (hq : (s * g * s⁻¹) • q = q) (hs : s • q'' = q'') :
    dist (g • q) q ≤ 4 * dist q'' q := by
  have imp2 : dist (s • q) q ≤ 2 * dist q'' q := by
    have fn103 := dist_triangle (s • q) (s • q'') q
    rw [_root_.dist_smul, dist_comm q q'', hs] at fn103
    linarith
  have first : dist (s • g • q) q = dist (s • q) q :=
    calc dist (s • g • q) q = dist ((s * g * s⁻¹) • s • q) ((s * g * s⁻¹) • q) := by
          rw [hq]; simp [mul_smul]
      _ = dist (s • q) q := _root_.dist_smul _ _ _
  have fn103 := dist_triangle (s • g • q) q (s • q)
  rw [_root_.dist_smul, first, dist_comm q] at fn103
  linarith

private theorem proj_fixedPoints_mem_fixedPoints (h : (MulAction.fixedPoints (RenamingGroup CoordIdx) X).Nonempty) {I I' : Finset CoordIdx} {p : X}
    (hp : p ∈ fixedPointsOmitMetricSpace X (ofCoords I')) :
    proj (⋂ S, MulAction.fixedPoints (fn79 I I' S) X) p ∈ fixedPointsOmitMetricSpace X (ofCoords (I ∩ I')) := by
  have ne : (⋂ S, MulAction.fixedPoints (fn79 I I' S) X).Nonempty :=
    h.imp fun _ hy => Set.mem_iInter.2 fun _ g => hy g.1
  have cc := fun S => isClosedConvex3 h (fn79 I I' S)
  have lim := tendsto_eq_gt_proj_atTop_proj cc (fun _ _ le => fixedPoints_subset_fixedPoints (monotone23 le)) ne p
  have mem := Set.mem_iInter.1 (proj_mem (IsClosedConvex.aux289 cc ne) p)
  refine mem_fixedPoints_iff_mem.2 fun g hg => dist_le_zero.1 ?_
  have zero := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul 4
  rw [mul_zero] at zero
  refine ge_of_tendsto' zero fun S => ?_
  obtain ⟨s, pred5, comm, S', conj⟩ := mem_ofCoords_and_mem S hg
  exact dist_smul_le_mul (mem_fixedPoints_iff_mem.1 (mem S') _ conj) (smul_proj_fixedPoints_eq h comm (mem_fixedPoints_iff_mem.1 hp s pred5))

theorem proj_fixedPoints_ofCoords_eq (h : (MulAction.fixedPoints (RenamingGroup CoordIdx) X).Nonempty)
    (I I' : Finset CoordIdx) (p : X) (hp : p ∈ MulAction.fixedPoints (fn26 (ofCoords I')) X) :
    proj (MulAction.fixedPoints (fn26 (ofCoords I)) X) p =
      proj (MulAction.fixedPoints (fn26 (ofCoords (I ∩ I'))) X) p := by
  have small : fixedPointsOmitMetricSpace X (ofCoords (I ∩ I')) ⊆ fixedPointsOmitMetricSpace X (ofCoords I) :=
    fixedPoints_subset_fixedPoints (le259 (ofCoords_le_ofCoords2 Finset.inter_subset_left))
  have field167 : fixedPointsOmitMetricSpace X (ofCoords I) ⊆ ⋂ S, MulAction.fixedPoints (fn79 I I' S) X :=
    Set.subset_iInter fun S => fixedPoints_subset_fixedPoints (le_ofCoords S)
  have cc := IsClosedConvex.aux289 (fun S => isClosedConvex3 h (fn79 I I' S)) ((isClosedConvex3 h _).ne.mono field167)
  have mem := proj_fixedPoints_mem_fixedPoints (I := I) h hp
  rw [proj_eq_proj (isClosedConvex3 h _) cc field167 (small mem),
    proj_eq_proj (isClosedConvex3 h _) cc (small.trans field167) mem]
theorem isClosedConvex_fixedPoints2 (h : (MulAction.fixedPoints (RenamingGroup CoordIdx) X).Nonempty) (Z : VarT CoordIdx) : IsClosedConvex (fixedPointsOmitMetricSpace X Z) :=
  isClosedConvex3 h _
omit [MetricSpace X] [Convexity X] [IsIsometricSMul (RenamingGroup CoordIdx) X] in
theorem fixedPoints_subset_fixedPoints2 {Z Z' : VarT CoordIdx} (h : Z ≤ Z') : fixedPointsOmitMetricSpace X Z' ⊆ fixedPointsOmitMetricSpace X Z := fixedPoints_subset_fixedPoints (le259 h)
omit [MetricSpace X] [Convexity X] [IsIsometricSMul (RenamingGroup CoordIdx) X] in
theorem fixedPoints_ofCoords_empty_eq : fixedPointsOmitMetricSpace X (ofCoords ∅) = MulAction.fixedPoints (RenamingGroup CoordIdx) X :=
  Set.ext fun _ => ⟨fun H g => H ⟨g, fun _ => funext fun n => absurd n.2 (Finset.notMem_empty _)⟩, fun H g => H g.1⟩
theorem fixedPoints_ofCoords_inter_fixedPoints (h : (MulAction.fixedPoints (RenamingGroup CoordIdx) X).Nonempty) (I I' : Finset CoordIdx) :
    fixedPointsOmitMetricSpace X (ofCoords I) ∩ fixedPointsOmitMetricSpace X (ofCoords I') = fixedPointsOmitMetricSpace X (ofCoords (I ∩ I')) := by
  refine Set.Subset.antisymm (fun p hp => ?_) (Set.subset_inter
    (fixedPoints_subset_fixedPoints2 (ofCoords_le_ofCoords2 Finset.inter_subset_left)) (fixedPoints_subset_fixedPoints2 (ofCoords_le_ofCoords2 Finset.inter_subset_right)))
  rw [← proj_eq3 (isClosedConvex_fixedPoints2 h _) hp.1, proj_fixedPoints_ofCoords_eq h I I' p hp.2]
  exact proj_mem (isClosedConvex_fixedPoints2 h _) p
theorem dist_proj_fixedPoints_ofCoords_inter_pow_le (h : (MulAction.fixedPoints (RenamingGroup CoordIdx) X).Nonempty) (I I' : Finset CoordIdx) (p : X) :
    dist p (proj (fixedPointsOmitMetricSpace X (ofCoords (I ∩ I'))) p) ^ 2 ≤
      dist p (proj (fixedPointsOmitMetricSpace X (ofCoords I)) p) ^ 2 + dist p (proj (fixedPointsOmitMetricSpace X (ofCoords I')) p) ^ 2 :=
  dist_proj_inter_pow (K := fun I => fixedPointsOmitMetricSpace X (ofCoords I))
    ⟨fun _ => isClosedConvex_fixedPoints2 h _, fixedPoints_ofCoords_inter_fixedPoints h,
      fun S T y hy => (proj_fixedPoints_ofCoords_eq h S T y hy).symm ▸ proj_mem (isClosedConvex_fixedPoints2 h _) y⟩ p I I'
theorem dist_proj_fixedPoints_le (h : (MulAction.fixedPoints (RenamingGroup CoordIdx) X).Nonempty) (Z : VarT CoordIdx) (p : X) (r : ℝ)
    (hr : ∀ g ∈ fn26 Z, dist (g • p) p ≤ r) : dist p (proj (fixedPointsOmitMetricSpace X Z) p) ≤ r := by
  have : IsIsometricSMul (fn26 Z) X := ⟨fun g => isometry_smul X g.1⟩
  obtain ⟨y, hy, hd⟩ := smul_eq_and_dist_le2 (G := fn26 Z) p r fun g => hr g.1 g.2
  exact (dist_proj_le_dist (isClosedConvex_fixedPoints2 h Z) p hy).trans (dist_comm y p ▸ hd)

end CoreLib
