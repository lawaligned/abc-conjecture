module

public import Arithmetic.CoreLib.Closed2VarPathImp.NonemptyClosedVar
import Arithmetic.CoreLib.IntegrableEqGtGaussianReal
import Arithmetic.CoreLib.Closed.TendstoEqGt

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open Convexity

variable {N : Type} [Alphabet N] [DecidableEq N] {Q : VarPath N → Prop} {f : ImpImpImpStructure N}

theorem Closed2.eq_rel_one_powerOf (T : Closed2) (F G : T.X) (r : ℝ) :
    PosPath.fn87 F G r = (T.rel F.pt.1 (T.powerOf (-r) G.pt.1)).toReal := by
  rw [Closed2.rel_toReal_eq_rel F.pt.2 (Closed2.powerOf_mem _ G.pt.2), PosPath.fn87, ModularVal.rel_eq_sub, T.fintypePowerOfOne, neg_neg]
  rfl

namespace Closed2VarPathImp
variable (R : Closed2VarPathImp Q f) (hQ : PlusImpIsTame Q) (hf : Struct52 Q f) (hp : FinsetVarPathImpTameAndImp Q f) {x x' : VarPath N} {I : Finset N}
include hf hp

theorem rel_powerOf_sub_toReal (hx : Q x) (hx' : Q x') (h : VarPath.TameAndTame I x x') (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.powerOf (-ϑ) (R.U x'))).toReal = integralMaxMul (VarPath.distOn I x x') ϑ := by
  rw [R.rel_eq_eq hx hx' hf]
  exact sub_eq_iff_eq_add'.2 (hp I x x' ϑ hx hx' h)

private theorem dist_eq_dist10 (hx : Q x) (hx' : Q x') (h : VarPath.TameAndTame I x x') {n n' : R.T.X} (e : n.pt.1 = R.U x)
    (e' : n'.pt.1 = R.U x') :
    dist n n' = VarPath.distOn I x x' * √(4 * ∫ r in Set.Ioi (0 : ℝ), integralMaxMul 1 r) := by
  have comm : VarPath.distOn I x' x = VarPath.distOn I x x' := by simp only [VarPath.distOn, sub_sq_comm]
  have hd : 0 ≤ VarPath.distOn I x x' := Real.sqrt_nonneg _
  simp only [PosPath.dist_eq_sqrt_mul_integral_ioi_zero, Closed2.eq_rel_one_powerOf, e, e', R.rel_powerOf_sub_toReal hf hp hx hx' h, R.rel_powerOf_sub_toReal hf hp hx' hx h.symm,
    comm, ← two_mul, integral_const_mul, integral_ioi_zero_integralMax hd]
  rw [← Real.sqrt_sq hd, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd]
  congr 1
  ring

include hQ
theorem rel_powerOf_toReal_eq (hx : Q x) (c φ : ℝ) :
    (R.T.rel (R.T.powerOf c (R.U x)) (R.T.powerOf φ R.T.o)).toReal = integralMaxMul x.norm (c - φ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have ho := R.mem _ hQ.zero
  rw [← hI.distOn_trivObj_eq_norm, ← R.rel_powerOf_sub_toReal hf hp hx hQ.zero hI.tameAnd_trivObj,
    ← Closed2.rel_powerOf_eq c (R.mem x hx) (R.T.fintypeMemPowerOf _ _ ho), ← Closed2.powerOf_add_powerOf _ _ ho, R.U_zero, neg_sub, add_sub_cancel]

private theorem eq_geodPt_div (hx : Q x) {ξ field47 : ℝ} (h₀ : 0 < field47) (le : field47 ≤ ξ) {n n' : R.T.X}
    (e : n.pt.1 = R.U (x.rescaleBy ξ)) (e' : n'.pt.1 = R.U (x.rescaleBy field47)) : n' = geodPt PosPath.o n (field47 / ξ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hξ := h₀.trans_le le
  have h6 : (PosPath.o : R.T.X).pt.1 = R.U VarPath.trivObj := (LatticeSystem.Sub.pow_unit_eq2 _).trans R.U_zero.symm
  have base : ∀ {η : ℝ} (_ : 0 < η) {m : R.T.X} (_ : m.pt.1 = R.U (x.rescaleBy η)),
      dist PosPath.o m = η * x.norm * √(4 * ∫ r in Set.Ioi (0 : ℝ), integralMaxMul 1 r) := fun hη _ em => by
    rw [dist_comm, R.dist_eq_dist10 hf hp (hQ.scale hx hη) hQ.zero (hI.rescaleBy hη).tameAnd_trivObj em h6,
      (hI.rescaleBy hη).distOn_trivObj_eq_norm, (hQ.plus hx).rescaleBy_norm_eq_mul hη]
  refine eq_geodPt2 ⟨by positivity, (div_le_one hξ).2 le⟩ (le_of_eq ?_) (le_of_eq ?_)
  · rw [base h₀ e', base hξ e]
    field_simp
  · rw [R.dist_eq_dist10 hf hp (hQ.scale hx h₀) (hQ.scale hx hξ) (hI.tameAnd_rescaleBy_field h₀ hξ) e' e, hI.distOn_rescaleBy_field_eq h₀ hξ,
      base hξ e, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 le)]
    field_simp

theorem powerOf_mul_rescaleBy_le (hx : Q x) {ξ field47 : ℝ} (h₀ : 0 < field47) (le : field47 ≤ ξ) (β : ℝ) :
    R.T.o ⊓ R.T.powerOf (ξ * β) (R.U (x.rescaleBy ξ)) ≤ R.T.powerOf (field47 * β) (R.U (x.rescaleBy field47)) := by
  have hξ := h₀.trans_le le
  have pt := fun {η} (hη : 0 < η) => R.one_eq_and_eq hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) (hQ.scale hx hη)
  obtain ⟨n, e, -⟩ := pt hξ
  obtain ⟨n', e', -⟩ := pt h₀
  have term := (PosPath.isLUB_range_eq_gt2 PosPath.o n (τ := field47 / ξ) ⟨by positivity, (div_le_one hξ).2 le⟩).1 ⟨ξ * β, rfl⟩
  rw [← R.eq_geodPt_div hQ hf hp hx h₀ le e e'] at term
  have fn128 := (ShiftLattice.shift (-(field47 * β))).monotone term
  rw [OrderIso.map_inf, ← ShiftLattice.shift_add, ← ShiftLattice.shift_add,
    show -(field47 * β) + field47 / ξ * (ξ * β) = 0 by field_simp; ring,
    show -(field47 * β) + -(1 - field47 / ξ) * (ξ * β) = -(ξ * β) by field_simp; ring, ShiftLattice.shift_zero_eq] at fn128
  rw [← e, ← e', R.T.fintypePowerOfOne, R.T.fintypePowerOfOne, ← LatticeSystem.Sub.pow_unit_eq2 R.T.o]
  exact fn128

theorem powerOf_eq_integralMax_norm (hx : Q x) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.fn87 (R.T.o ⊓ R.T.powerOf c (R.U x)) φ = integralMaxMul x.norm (c - φ) - integralMaxMul x.norm c := by
  have e := Closed2.pow_eq_rel_powerOf (R.T.fintypeMemPowerOf c _ (R.mem x hx)) hφ
  have e₀ := R.rel_powerOf_toReal_eq hQ hf hp hx c 0
  rw [Closed2.powerOf_zero_eq2 (R.U_zero ▸ R.mem _ hQ.zero), sub_zero] at e₀
  rwa [LatticeSystem.Sub.pow_unit_eq2, R.rel_powerOf_toReal_eq hQ hf hp hx, e₀] at e
end Closed2VarPathImp

end CoreLib
