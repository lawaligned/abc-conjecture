module

public import Arithmetic.CoreLib.NSAbsMulDist.CompleteSpaceSeparationQuotient
public import Arithmetic.CoreLib.NSAbsMulDist.EqGeodPt
public import Arithmetic.CoreLib.Convexity.ProjMem

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.NSAbsMulDist
open separationQuotientBddExistsNamespace Convexity
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}
variable [∀ i, Convexity (X i)]

omit [∀ i, Convexity (X i)] in
theorem tendsto_eq_gt_pow_mul_dist_pow (x y : BddExistsFilter 𝒰 X o s) :
    Tendsto (fun i => s i ^ 2 * dist (x.val i) (y.val i) ^ 2) 𝒰 (𝓝 (dist (mk x) (mk y) ^ 2)) := by
  simpa only [mul_pow, sq_abs] using (tendsto_eq_gt_dist2 x y).pow 2

theorem aux329 (x y : BddExistsFilter 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : BddExistsFilter 𝒰 X o s, ∀ i, z.val i = geodPt (x.val i) (y.val i) t := by
  refine ⟨⟨fun i => geodPt (x.val i) (y.val i) t,
    abs_mul_dist_le x ((abs_mul_dist_le_dist_add_one x y).mono fun i hi => le_trans ?_ hi)⟩, fun _ => rfl⟩
  rw [dist_comm, dist_geodPt_eq_mul_dist _ _ ht]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left dist_nonneg ht.2) (abs_nonneg _)

theorem dist_pow_le_one_sub_mul_dist (x y z : BddExistsFilter 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = geodPt (x.val i) (y.val i) t) (p : separationQuotientBddExistsNamespace 𝒰 X o s) : dist p (mk z) ^ 2 ≤
      (1 - t) * dist p (mk x) ^ 2 + t * dist p (mk y) ^ 2 - t * (1 - t) * dist (mk x) (mk y) ^ 2 := by
  obtain ⟨w, rfl⟩ := SeparationQuotient.surjective_mk p
  refine le_of_tendsto_of_tendsto' (tendsto_eq_gt_pow_mul_dist_pow w z) ((((tendsto_eq_gt_pow_mul_dist_pow w x).const_mul (1 - t)).add
    ((tendsto_eq_gt_pow_mul_dist_pow w y).const_mul t)).sub ((tendsto_eq_gt_pow_mul_dist_pow x y).const_mul (t * (1 - t)))) fun i => ?_
  rw [h i]
  exact (mul_le_mul_of_nonneg_left (dist_geodPt_pow_le_one_sub_mul (x.val i) (y.val i) (w.val i) ht) (sq_nonneg (s i))).trans_eq (by ring)

theorem convexity_separationQuotient : Convexity (separationQuotientBddExistsNamespace 𝒰 X o s) where
  toCompleteSpace := completeSpace_separationQuotient
  exists3 p q := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk p
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
    have ht : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨z, hz⟩ := aux329 x y ht
    exact ⟨mk z, fun w => (dist_pow_le_one_sub_mul_dist x y z ht hz w).trans_eq (by ring)⟩

end CoreLib.NSAbsMulDist
