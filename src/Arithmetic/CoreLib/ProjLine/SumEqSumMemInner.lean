module

public import Arithmetic.CoreLib.ProjLine.InnerLeInnerAnd
public import Arithmetic.CoreLib.ProjLine.Lemmas4Imports
import Arithmetic.CoreLib.ProjLine.SumLeInnerProjLine

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] [Infinite K] {Λ : Struct34 K} {M : FinSystem.{0} K}

namespace DefEqEq
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : DefEqEq Λ M}
theorem integralStep_le_integralStep_add (ξ η : DefEqEq Λ M) : integralStepDef (ξ ⊞₂ η) ≤ ξ.integralStepDef + η.integralStepDef := by
  by_cases h : ξ.integralStepDef + η.integralStepDef = ∞
  · exact h ▸ le_top
  obtain ⟨hξ, hη⟩ := ENNReal.add_ne_top.1 h
  obtain ⟨fin, le⟩ := NSInjInjectiveMem.sum_add_sum_le_sum ∅ (fun _ => 0) hξ hη
  simp only [sum3, fn179, Finset.sum_empty, zero_sub] at le
  rw [← ENNReal.toReal_le_toReal fin h, ENNReal.toReal_add hξ hη]
  linarith
theorem NeDefDefEq.box (h : ξ.NeDefDefEq) (h' : η.NeDefDefEq) : NeDefDefEq (ξ ⊞₂ η) :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (integralStep_le_integralStep_add ξ η)
theorem NeDefDefEq.smul (h : ξ.NeDefDefEq) (a : ℝ≥0) : NeDefDefEq (a • ξ) :=
  (integralStep_smul_eq_mul_integralStep ξ a).trans_ne (ENNReal.mul_ne_top ENNReal.coe_ne_top h)
theorem sum_add_sum_le_sum (h : ξ.NeDefDefEq) (h' : η.NeDefDefEq) : sum3 N z ξ + sum3 N z η ≤ sum3 N z (ξ ⊞₂ η) :=
  (NSInjInjectiveMem.sum_add_sum_le_sum N z h h').2
theorem sum_smul_eq_mul (a : ℝ≥0) (ξ : DefEqEq Λ M) : sum3 N z (a • ξ) = a * sum3 N z ξ := by
  simp only [sum3, fn179, eqEq_smul_eq_mul_eqEq, integralStep_smul_eq_mul_integralStep, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_sub, Finset.mul_sum]
theorem sum_eq_sum_mem_inner_ (y : M.F) : sum3 N z (fn274 Λ y) = ∑ v ∈ N, inner_ (z v) y := by
  simp only [sum3, fn179, eqEq_eq_inner_, integralStep_eq_zero, ENNReal.toReal_zero, sub_zero]
theorem neDef_and_sum_le_sum_eq_gt {M' : FinSystem.{0} K} (d : FinSystem.FintypeSubImp M M') (h : ξ.NeDefDefEq) :
    (ξ.eq54 d).NeDefDefEq ∧ sum3 N z ξ ≤ sum3 N (fun v => d.unit2 (z v)) (ξ.eq54 d) := NSInjInjectiveMem.neDef_and_sum_le_sum_eq_gt N z d h
structure LeInner_ (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (h : DefEqEq Λ M) : Prop where
  fin : h.NeDefDefEq
  le : ∀ ξ : DefEqEq Λ M, ξ.NeDefDefEq → sum3 N z ξ ≤ inner_ ξ h
  eq : sum3 N z h = nrm h ^ 2
variable {N z} {h h' : DefEqEq Λ M}
theorem LeInner_.fn296 (H : LeInner_ N z h) (hξ : ξ.NeDefDefEq) : 2 * sum3 N z ξ - nrm ξ ^ 2 ≤ nrm h ^ 2 - dist ξ h ^ 2 := by
  linarith [H.le ξ hξ, dist_pow_eq_pow_add ξ h]
theorem LeInner_.eq135 (H : LeInner_ N z h) (hξ : ξ.NeDefDefEq) (h₁ : nrm h ^ 2 ≤ 2 * sum3 N z ξ - nrm ξ ^ 2) : ξ = h :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [H.fn296 hξ]) (sq_nonneg _)))
theorem LeInner_.sum_mem_eqEq_sub (H : LeInner_ N z h) {x : Pred36 Λ M} (hx : x.fn179 ≠ ∞) :
    ∑ v ∈ N, Pred36.eqEq3 v (z v) x - x.fn179.toReal ≤ inner_ (RFiltration.indic x) h :=
  (NSInjInjectiveMem.sum_indic_eq_sumMem N z hx).ge.trans (H.le _ (NSInjInjectiveMem.struct_indic hx).neDef)
private theorem sum_sub_sum_sub (N : Finset (OnePoint K)) (z z' : OnePoint K → M.F) (ξ η : DefEqEq Λ M) :
    (sum3 N z ξ - sum3 N z' ξ) - (sum3 N z η - sum3 N z' η) ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist ξ η := by
  have := Finset.sum_le_sum fun v (_ : v ∈ N) => eqEq_sub_eqEq_sub_eqEq_sub_eqEq ξ η v (z v) (z' v)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at this
  simp only [sum3]
  linarith
theorem LeInner_.dist_le4 {z' : OnePoint K → M.F} (H : LeInner_ N z h) (H' : LeInner_ N z' h') :
    dist h h' ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  have sq : dist h h' * dist h h' ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist h h' := by
    linarith [sum_sub_sum_sub N z z' h h', H.eq, H'.eq, H.le h' H'.fin, H'.le h H.fin, dist_pow_eq_pow_add h h', inner__eq_inner_ h h']
  rcases (dist_nonneg (x := h) (y := h')).eq_or_lt with e | pos
  · exact e ▸ Finset.sum_nonneg fun _ _ => dist_nonneg
  · exact le_of_mul_le_mul_right sq pos
theorem LeInner_.pow_sub_pow_sub2 {z' : OnePoint K → M.F} (H : LeInner_ N z h) (H' : LeInner_ N z' h') :
    0 ≤ nrm h' ^ 2 - nrm h ^ 2 - 2 * (sum3 N z' h - sum3 N z h) ∧
      nrm h' ^ 2 - nrm h ^ 2 - 2 * (sum3 N z' h - sum3 N z h) ≤ 2 * (∑ v ∈ N, dist (z v) (z' v)) ^ 2 := by
  refine ⟨by linarith [H'.fn296 H.fin, H.eq, sq_nonneg (dist h h')], ?_⟩
  linarith [sum_sub_sum_sub N z z' h h', H.eq, H'.eq, H.le h' H'.fin, dist_pow_eq_pow_add h h', inner__eq_inner_ h h',
    sq_nonneg (∑ v ∈ N, dist (z v) (z' v) - dist h h'), sq_nonneg (∑ v ∈ N, dist (z v) (z' v))]
end DefEqEq
theorem Data2.leInner_zero {k : ℕ} (D : Data2 M k) (Λ : Struct34 K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.mulSum v (pointOf (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) : DefEqEq.LeInner_ N z (D.eqGtTheoremPred.projLineCoreLib Λ 0) := by
  have enum : NSInjInjectiveMem.InjInjectiveMem N nd := ⟨NSInjInjectiveMem.injective3 D hg, hN⟩
  have fin : (D.eqGtTheoremPred.projLineCoreLib Λ 0).NeDefDefEq := (D.eqGtTheoremPred.projLine_neDef_and_projLine 0).1
  exact ⟨fin, fun _ => NSInjInjectiveMem.sum_le_inner__projLine D Λ hg enum hz,
    ((NSInjInjectiveMem.sum_le_inner__projLine D Λ hg enum hz fin).trans_eq (inner__eq_nrm_pow2 _)).antisymm (NSInjInjectiveMem.nrm_projLine_zero_pow D Λ hg enum hz)⟩
end ProjLine
end CoreLib
