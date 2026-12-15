module

public import Arithmetic.CoreLib.RFiltration.Opposite
import Arithmetic.CoreLib.RFiltration.DistRescaleByOneDiv
import Arithmetic.CoreLib.RFiltration.LeMulSqrtReal
import Arithmetic.CoreLib.RFiltration.SpreadStepLt

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace RFiltration
variable {L : Type*} [ValLattice L]
open MetricCone
theorem eq_aux (x y : RFiltration L) : x ⊞₂ y = aux16 x y := by
  have left : dist x (rescaleBy (1 / 2) (aux16 x y)) ≤ 1 / 2 * dist x y := (NSAuxAverageEq.dist_rescaleBy_one_div x y).le
  have right : dist (rescaleBy (1 / 2) (aux16 x y)) y ≤ (1 - 1 / 2) * dist x y := by
    rw [dist_comm, aux_eq_aux2, NSAuxAverageEq.dist_rescaleBy_one_div, dist_comm]; linarith
  rw [box, Convexity.mid, ← Convexity.eq_geodPt2 (by norm_num) left right, ← smul_eq11, ← mul_smul]
  norm_num
theorem step_eq_step7 (x y : RFiltration L) (c : ℝ) : (x ⊞₂ y).step c =
    ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by rw [eq_aux, eq277]
theorem inner__eq (x y : RFiltration L) : inner_ x y = ∫ p, p.1 * p.2 ∂joint x y := by
  rw [inner_, nrm, nrm, zero_eq_zero15, NSAuxAverageEq.dist_const_zero_pow, NSAuxAverageEq.dist_const_zero_pow, NSAuxAverageEq.dist_pow_eq_integralOne, ← integralOneMulJointTheorem]
  ring
theorem lawOn_eq_joint_map (x y : RFiltration L) : (x ⊞₂ y).lawOn = (joint x y).map fun p => p.1 + p.2 := by
  rw [eq_aux, aux_lawOn_eq_joint_map_eq_gt]
theorem integralIoi_add_integralIoi_le (deg : L → ℝ) (h0 : deg ⊥ = 0) (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    {x y : RFiltration L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    integralIoiZeroStepAdd deg x + integralIoiZeroStepAdd deg y ≤ integralIoiZeroStepAdd deg (x ⊞₂ y) := by
  rw [eq_aux]
  exact integralIoi_add_integralIoi_le_integralIoi_aux deg ⊤ h0 (fun a _ b _ => sup a b) hx hy (fun _ => trivial) fun _ => trivial
theorem lipschitzWith_one_aux (A : ℝ≥0) : LipschitzWith 1 (aux11 A : RFiltration L → RFiltration L) := NSAuxAverageEq.lipschitzWith_one_aux A
theorem dist_aux_pow_eq_integral_max_abs (A : ℝ≥0) (x : RFiltration L) : dist x (x.aux11 A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.lawOn :=
  NSAuxAverageEq.dist_aux_pow_eq_integral_max_abs A x
theorem dist_aux_le_mul_sqrt_totalOf {δ θ : ℝ} (hδ : 0 < δ) (x : RFiltration L) : dist x (x.aux26 δ θ hδ) ≤ δ * √(totalOf L) :=
  NSAuxAverageEq.dist_aux_le_mul_sqrt_totalOf hδ x
theorem integralIoi_add_integralIoi_le_integralIoi_and (deg : L → ℝ) (P : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ P, ∀ b ∈ P, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : RFiltration L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hx' : ∀ a, x.step a ∈ P)
    (hy' : ∀ a, y.step a ∈ P) :
    integralIoiZeroStepAdd deg x + integralIoiZeroStepAdd deg y ≤ integralIoiZeroStepAdd deg (x ⊞₂ y) ∧ ∀ a, (x ⊞₂ y).step a ∈ P := by
  rw [eq_aux]
  exact ⟨integralIoi_add_integralIoi_le_integralIoi_aux deg P h0 sup hx hy hx' hy', aux_step_mem hx hx' hy'⟩
theorem le250 {x x' y y' : RFiltration L} (h : x ≤ x') (h' : y ≤ y') : x ⊞₂ y ≤ x' ⊞₂ y' := by
  rw [eq_aux, eq_aux]; exact NSAuxAverageEq.aux_le_aux3 h h'
theorem joint_eq_joint_joint_map_eq (x y : RFiltration L) : joint x (x ⊞₂ y) = (joint x y).map fun p => (p.1, p.1 + p.2) := by
  rw [eq_aux, joint_aux_eq_joint_eq_gt]
theorem const_eq_aux (x : RFiltration L) (c : ℝ) : x ⊞₂ const c = x.aux30 c := by rw [eq_aux, NSAuxAverageEq.aux_const_eq_aux]
theorem aux_eq_aux6 (x y : RFiltration L) (c : ℝ) : x.aux30 c ⊞₂ y = (x ⊞₂ y).aux30 c := by
  rw [eq_aux, eq_aux, NSAuxAverageEq.aux_eq_aux5]
theorem comp_eq_comp_add (φ ψ : ℝ → ℝ) (hφ : Struct34 φ) (hψ : Struct34 ψ) (h : Struct34 (φ + ψ)) (x : RFiltration L) :
    comp φ hφ x ⊞₂ comp ψ hψ x = comp (φ + ψ) h x := by rw [eq_aux, NSAuxAverageEq.aux_comp_eq_comp]
theorem comp_eq_comp_add2 (φ ψ : ℝ → ℝ) (hφ : Struct34 φ) (hψ : Struct34 ψ) (h : Struct34 (φ + ψ)) (V x : RFiltration L) :
    comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ x) = comp (φ + ψ) h V ⊞₂ x := by
  rw [eq_aux, eq_aux, eq_aux, NSAuxAverageEq.aux_comp_aux_comp]
theorem comp_eq3 (h : Struct34 id) (x : RFiltration L) : comp id h x = x := NSAuxAverageEq.comp_eq3 h x
theorem smul_eq_comp (t : ℝ≥0) (h : Struct34 fun a => t * a) (x : RFiltration L) : t • x = comp _ h x := NSAuxAverageEq.rescaleBy_eq_comp t h x
theorem aux_eq_comp2 (A : ℝ≥0) (h : Struct34 fun a => max (-A) (min A a)) (x : RFiltration L) : aux11 A x = comp _ h x :=
  NSAuxAverageEq.aux_eq_comp2 A h x
theorem dist_comp_pow_eq_integral_sub_pow (φ ψ : ℝ → ℝ) (hφ : Struct34 φ) (hψ : Struct34 ψ) (x : RFiltration L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.lawOn := NSAuxAverageEq.dist_comp_pow_eq_integral_sub_pow φ ψ hφ hψ x
theorem lipschitzWith_comp_rFiltration_imp_rFiltration {φ : ℝ → ℝ} (h : Struct34 φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : RFiltration L → RFiltration L) := NSAuxAverageEq.lipschitzWith_comp_rFiltration_imp_rFiltration h hK
theorem tendsto_eq_gt_aux_atTop (x : RFiltration L) : Tendsto (fun A : ℝ≥0 => aux11 A x) atTop (𝓝 x) := NSAuxAverageEq.tendsto_eq_gt_aux_atTop x
theorem dist_le_mul_sqrt_totalOf {x y : RFiltration L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.aux30 δ) (h₂ : y ≤ x.aux30 δ) :
    dist x y ≤ δ * √(totalOf L) := NSAuxAverageEq.dist_le_mul_sqrt_totalOf hδ h₁ h₂
theorem isClosed_abs_one_le : IsClosed {p : RFiltration L × RFiltration L | p.1 ≤ p.2} := NSAuxAverageEq.isClosed_abs_one_le
theorem isClosed_rFiltration_abs_step_mem {S : Set L} (hS : ModularVal.absExistsZero S ⊆ S) : IsClosed {x : RFiltration L | ∀ a, x.step a ∈ S} :=
  NSAuxAverageEq.isClosed_rFiltration_abs_step_mem hS
end RFiltration

end CoreLib
