module

public import Arithmetic.CoreLib.BddExistsFilter.SeparationQuotientBddExistsNamespace
public import Arithmetic.CoreLib.Convexity.ProjMem
import Arithmetic.CoreLib.NSAbsMulDist.ConvexitySeparationQuotient

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] [∀ i, Convexity (X i)]
    (o : ∀ i, X i) (s : I → ℝ) : Convexity (separationQuotientBddExistsNamespace 𝒰 X o s) := NSAbsMulDist.convexity_separationQuotient
namespace separationQuotientBddExistsNamespace
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)]
  {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
theorem eq491 (f : ∀ i, X i → Y i) (K : ℝ≥0) (hf : ∀ i, LipschitzWith K (f i))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : separationQuotientBddExistsNamespace 𝒰 X o s → separationQuotientBddExistsNamespace 𝒰 Y o' s, LipschitzWith K F ∧
      ∀ (x : BddExistsFilter 𝒰 X o s) (y : BddExistsFilter 𝒰 Y o' s), (∀ i, y.val i = f i (x.val i)) → F (mk x) = mk y := by
  obtain ⟨F, hF, -, h6⟩ := NSAbsMulDist.eq_of_exists_separationQuotient (s := s) (s' := s) f K (.of_forall fun i a b => by
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left ((hf i).dist_le_mul a b) (abs_nonneg _)) ho
  exact ⟨F, hF, fun x y hy => h6 x y (.of_forall hy)⟩
theorem geodPt_eq [∀ i, Convexity (X i)] (x y z : BddExistsFilter 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = Convexity.geodPt (x.val i) (y.val i) t) : Convexity.geodPt (mk x) (mk y) t = mk z :=
  (NSAbsMulDist.eq_geodPt ht (NSAbsMulDist.dist_pow_le_one_sub_mul_dist x y z ht h)).symm
theorem surjective_bddExists_imp_separationQuotient : Function.Surjective (mk : BddExistsFilter 𝒰 X o s → separationQuotientBddExistsNamespace 𝒰 X o s) :=
  SeparationQuotient.surjective_mk
theorem tendsto_eq_gt_dist2 (x y : BddExistsFilter 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (dist (mk x) (mk y))) := NSAbsMulDist.tendsto_eq_gt_dist2 x y
theorem eq_iff_tendsto_eq_gt_abs_mul {x y : BddExistsFilter 𝒰 X o s} :
    mk x = mk y ↔ Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 0) := NSAbsMulDist.eq_iff_tendsto_eq_gt_abs_mul
theorem eq136 {x y : BddExistsFilter 𝒰 X o s} (h : ∀ᶠ i in (𝒰 : Filter I), x.val i = y.val i) : mk x = mk y :=
  NSAbsMulDist.eq136 h
theorem eq_of_exists_separationQuotient {s' : I → ℝ} (f : ∀ i, X i → Y i) (K : ℝ≥0)
    (hf : ∀ᶠ i in (𝒰 : Filter I), ∀ a b, |s' i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s' i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : separationQuotientBddExistsNamespace 𝒰 X o s → separationQuotientBddExistsNamespace 𝒰 Y o' s', LipschitzWith K F ∧
      (∀ x : BddExistsFilter 𝒰 X o s, ∃ y : BddExistsFilter 𝒰 Y o' s', ∀ i, y.val i = f i (x.val i)) ∧
      ∀ (x : BddExistsFilter 𝒰 X o s) (y : BddExistsFilter 𝒰 Y o' s'), (∀ᶠ i in (𝒰 : Filter I), y.val i = f i (x.val i)) →
        F (mk x) = mk y := NSAbsMulDist.eq_of_exists_separationQuotient f K hf ho
theorem aux329 [∀ i, Convexity (X i)] (x y : BddExistsFilter 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : BddExistsFilter 𝒰 X o s, ∀ i, z.val i = Convexity.geodPt (x.val i) (y.val i) t := NSAbsMulDist.aux329 x y ht
end separationQuotientBddExistsNamespace

end CoreLib
