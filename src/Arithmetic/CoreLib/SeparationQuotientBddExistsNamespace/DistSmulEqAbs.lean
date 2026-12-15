module

public import Arithmetic.CoreLib.SeparationQuotientBddExistsNamespace.SurjectiveBddExistsImpSeparationQuotient
public import Arithmetic.CoreLib.MetricCone.InnerSubInnerLeNrmMulDist

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace separationQuotientBddExistsNamespace
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricCone (X i)] {s : I → ℝ}
theorem abs_mul_dist_smul (a : ℝ≥0) (x : BddExistsFilter 𝒰 X (fun _ => 0) s) :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (a • x.val i) 0 ≤ C := by
  obtain ⟨C, hC⟩ := x.bdd
  refine ⟨a * C, hC.mono fun i hi => ?_⟩
  have h : dist (a • x.val i) 0 = a * dist (x.val i) 0 := MetricCone.nrm_smul_eq_mul_nrm a (x.val i)
  rw [h, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi a.2
def eqGtSmul (a : ℝ≥0) (x : BddExistsFilter 𝒰 X (fun _ => 0) s) : BddExistsFilter 𝒰 X (fun _ => 0) s :=
  ⟨fun i => a • x.val i, abs_mul_dist_smul a x⟩
private theorem dist_eqGt_eq_mul (a : ℝ≥0) (x y : BddExistsFilter 𝒰 X (fun _ => 0) s) :
    dist (mk (eqGtSmul a x)) (mk (eqGtSmul a y)) = a * dist (mk x) (mk y) :=
  tendsto_nhds_unique (tendsto_eq_gt_dist2 _ _) (((tendsto_eq_gt_dist2 x y).const_mul (a : ℝ)).congr fun i => by
    simp only [eqGtSmul, MetricCone.dist_smul_eq_mul_dist]; ring)
theorem eqGt_eq_eqGt (a : ℝ≥0) (x y : BddExistsFilter 𝒰 X (fun _ => 0) s) (h : Inseparable x y) :
    mk (eqGtSmul a x) = mk (eqGtSmul a y) := by
  have hxy : mk x = mk y := SeparationQuotient.mk_eq_mk.2 h
  exact eq_of_dist_eq_zero (by rw [dist_eqGt_eq_mul, hxy, dist_self, mul_zero])
def smul (a : ℝ≥0) : separationQuotientBddExistsNamespace 𝒰 X (fun _ => 0) s → separationQuotientBddExistsNamespace 𝒰 X (fun _ => 0) s :=
  SeparationQuotient.lift (fun x => mk (eqGtSmul a x)) (eqGt_eq_eqGt a)
def trivObj : separationQuotientBddExistsNamespace 𝒰 X (fun _ => 0) s := mk ⟨fun _ => 0, 0, by simp⟩
theorem smul_one_eq (x : separationQuotientBddExistsNamespace 𝒰 X (fun _ => 0) s) : smul 1 x = x := by
  obtain ⟨x, rfl⟩ := surjective_bddExists_imp_separationQuotient x
  exact eq136 (.of_forall fun i => one_smul ℝ≥0 (x.val i))
theorem smul_mul_eq_smul2 (a b : ℝ≥0) (x : separationQuotientBddExistsNamespace 𝒰 X (fun _ => 0) s) : smul (a * b) x = smul a (smul b x) := by
  obtain ⟨x, rfl⟩ := surjective_bddExists_imp_separationQuotient x
  exact eq136 (.of_forall fun i => mul_smul a b (x.val i))
theorem zero_smul' (x : separationQuotientBddExistsNamespace 𝒰 X (fun _ => 0) s) : smul 0 x = trivObj := by
  obtain ⟨x, rfl⟩ := surjective_bddExists_imp_separationQuotient x
  exact eq136 (.of_forall fun i => MetricCone.zero_ge_zero_smul (x.val i))
theorem distSmulEq (a : ℝ≥0) (x y : separationQuotientBddExistsNamespace 𝒰 X (fun _ => 0) s) : dist (smul a x) (smul a y) = a * dist x y := by
  obtain ⟨x, rfl⟩ := surjective_bddExists_imp_separationQuotient x
  obtain ⟨y, rfl⟩ := surjective_bddExists_imp_separationQuotient y
  exact dist_eqGt_eq_mul a x y
theorem dist_smul_eq_abs2 (a b : ℝ≥0) (x : separationQuotientBddExistsNamespace 𝒰 X (fun _ => 0) s) :
    dist (smul a x) (smul b x) = |(a:ℝ) - b| * dist x trivObj := by
  obtain ⟨x, rfl⟩ := surjective_bddExists_imp_separationQuotient x
  exact tendsto_nhds_unique (tendsto_eq_gt_dist2 (eqGtSmul a x) (eqGtSmul b x))
    (((tendsto_eq_gt_dist2 x _).const_mul |(a:ℝ) - b|).congr fun i => by simp only [eqGtSmul, MetricCone.geZeroDist]; ring)
end separationQuotientBddExistsNamespace
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] [∀ i, MetricCone (X i)]
    (s : I → ℝ) : MetricCone (separationQuotientBddExistsNamespace 𝒰 X (fun _ => 0) s) where
  zero := separationQuotientBddExistsNamespace.trivObj
  smul := separationQuotientBddExistsNamespace.smul
  one_smul := separationQuotientBddExistsNamespace.smul_one_eq
  mul_smul := separationQuotientBddExistsNamespace.smul_mul_eq_smul2
  zero_smul' := separationQuotientBddExistsNamespace.zero_smul'
  distSmulEq := separationQuotientBddExistsNamespace.distSmulEq
  geZeroDist := separationQuotientBddExistsNamespace.dist_smul_eq_abs2
namespace separationQuotientBddExistsNamespace
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricCone (X i)] {s : I → ℝ}
open MetricCone
theorem smul_eq9 (a : ℝ≥0) (x : BddExistsFilter 𝒰 X (fun _ => 0) s) : a • mk x = mk (eqGtSmul a x) := rfl
theorem zero_eq_zero15 : (0 : separationQuotientBddExistsNamespace 𝒰 X (fun _ => 0) s) = mk ⟨fun _ => 0, 0, by simp⟩ := rfl
theorem tendsto_eq_gt_nrm2 (x : BddExistsFilter 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => |s i| * nrm (x.val i)) 𝒰 (𝓝 (nrm (mk x))) := tendsto_eq_gt_dist2 x ⟨fun _ => 0, 0, by simp⟩
theorem tendsto_eq_gt_inner__inner_ (x y : BddExistsFilter 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => s i ^ 2 * inner_ (x.val i) (y.val i)) 𝒰 (𝓝 (inner_ (mk x) (mk y))) := by
  refine (((((tendsto_eq_gt_nrm2 x).pow 2).add ((tendsto_eq_gt_nrm2 y).pow 2)).sub ((tendsto_eq_gt_dist2 x y).pow 2)).div_const 2).congr
    fun i => ?_
  simp only [inner_, mul_pow, sq_abs]
  ring
theorem eq_and_eq7 [∀ i, Convexity (X i)] (x y : BddExistsFilter 𝒰 X (fun _ => 0) s) :
    ∃ z : BddExistsFilter 𝒰 X (fun _ => 0) s, (∀ i, z.val i = x.val i ⊞₂ y.val i) ∧ mk x ⊞₂ mk y = mk z := by
  obtain ⟨m, hm⟩ := aux329 x y (t := 1 / 2) (by norm_num)
  refine ⟨eqGtSmul 2 m, fun i => congrArg ((2 : ℝ≥0) • ·) (hm i), ?_⟩
  rw [box, Convexity.mid, geodPt_eq x y m (by norm_num) hm, smul_eq9]
end separationQuotientBddExistsNamespace

end CoreLib
