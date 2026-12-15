module

public import Arithmetic.CoreLib.TendstoAtTopAndFilter
public import Arithmetic.CoreLib.Convexity.IsClosedConvex

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

structure BddExistsFilter {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) where
  val : ∀ i, X i
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (val i) (o i) ≤ C
namespace BddExistsFilter
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}
def eqGtAbsMulDist (x y : BddExistsFilter 𝒰 X o s) : ℝ := fn139 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
private theorem tendsto_eq_gt_abs (x y : BddExistsFilter 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (eqGtAbsMulDist x y)) := by
  obtain ⟨C, hC⟩ := x.bdd
  obtain ⟨D, hD⟩ := y.bdd
  refine tendsto5 𝒰 (C := C + D) ((hC.and hD).mono fun i hi => ?_)
  rw [abs_of_nonneg (by positivity)]
  calc |s i| * dist (x.val i) (y.val i) ≤ |s i| * (dist (x.val i) (o i) + dist (y.val i) (o i)) := by
        gcongr; exact dist_triangle_right _ _ _
    _ ≤ C + D := by rw [mul_add]; exact add_le_add hi.1 hi.2
theorem eqGt_eq_zero4 (x : BddExistsFilter 𝒰 X o s) : eqGtAbsMulDist x x = 0 := by simp [eqGtAbsMulDist]
theorem eqGt_eq_eqGt9 (x y : BddExistsFilter 𝒰 X o s) : eqGtAbsMulDist x y = eqGtAbsMulDist y x := by simp only [eqGtAbsMulDist, dist_comm]
theorem eqGt_le_eqGt_add (x y z : BddExistsFilter 𝒰 X o s) : eqGtAbsMulDist x z ≤ eqGtAbsMulDist x y + eqGtAbsMulDist y z := by
  refine le_of_tendsto_of_tendsto' (tendsto_eq_gt_abs x z) ((tendsto_eq_gt_abs x y).add (tendsto_eq_gt_abs y z)) fun i => ?_
  rw [← mul_add]
  gcongr
  exact dist_triangle _ _ _
end BddExistsFilter
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) : PseudoMetricSpace (BddExistsFilter 𝒰 X o s) where
  dist x y := fn139 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
  dist_self := BddExistsFilter.eqGt_eq_zero4
  dist_comm := BddExistsFilter.eqGt_eq_eqGt9
  dist_triangle := BddExistsFilter.eqGt_le_eqGt_add
abbrev separationQuotientBddExistsNamespace {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) := SeparationQuotient (BddExistsFilter 𝒰 X o s)
namespace separationQuotientBddExistsNamespace
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)]
  {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
abbrev mk (x : BddExistsFilter 𝒰 X o s) : separationQuotientBddExistsNamespace 𝒰 X o s := SeparationQuotient.mk x
theorem dist_eq_dist3 (x y : BddExistsFilter 𝒰 X o s) :
    dist (mk x) (mk y) = fn139 𝒰 fun i => |s i| * dist (x.val i) (y.val i) := SeparationQuotient.dist_mk x y
end separationQuotientBddExistsNamespace

end CoreLib
