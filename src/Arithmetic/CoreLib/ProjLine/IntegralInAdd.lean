module

public import Arithmetic.CoreLib.DegreeFn.SubSumTrivEq
public import Arithmetic.CoreLib.RFiltration.DistAuxEqAbs

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity

namespace ProjLine.IntegralIn
variable {K : Type} [Field K] {M : FinSystem.{0} K} {z : M.F} {r r' : ℕ}

theorem aux241 (h : IntegralIn z r) : z.Eq5 r where
  low a ha := top_le_iff.1 (h.2.1.ge.trans (z.anti ha))
  high a ha := by
    refine le_bot_iff.1 ((h.1 a).le.trans ((z.anti ?_).trans h.2.2.le))
    exact_mod_cast Int.lt_ceil.2 (show ((r : ℤ) : ℝ) < a by exact_mod_cast ha)

theorem aux406 (h : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) (hW : z.Eq5 r) : IntegralIn z r :=
  ⟨h, hW.low _ le_rfl, hW.high _ (lt_add_one _)⟩

theorem aux217 (h : IntegralIn z r) (le : r ≤ r') : IntegralIn z r' := aux406 h.1 (h.aux241.mono (Nat.cast_le.2 le))

theorem integral_eq (h : IntegralIn z r) (χ : M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ a, χ (z.step a) = ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (z.step i) := by
  simpa using (stepEq_one_iff_integralIn.2 h).integral_eq one_pos χ h₀ h₁ (r := r) (by simp)

theorem integralIn_add {y : M.F} (hy : IntegralIn y r) (hz : IntegralIn z r') : IntegralIn (y ⊞₂ z) (r + r') :=
  stepEq_one_iff_integralIn.1 (Nat.cast_add (R := ℝ) r r' ▸ (stepEq_one_iff_integralIn.2 hy).box one_pos (stepEq_one_iff_integralIn.2 hz))
end ProjLine.IntegralIn

namespace GlobalSystem.Mul2
variable {A : GlobalSystem} {lam : ℕ → ℕ} {c c' : ℕ} {y z : ℕ → A.M.F}

theorem aux217 (h : A.Mul2 lam c y) (le : c ≤ c') : A.Mul2 lam c' y :=
  fun J => ⟨(h J).1, (h J).2.aux217 (Nat.mul_le_mul_right _ le)⟩

theorem box (hy : A.Mul2 lam c y) (hz : A.Mul2 lam c' z) : A.Mul2 lam (c + c') fun J => y J ⊞₂ z J :=
  fun J => ⟨(hy J).1.box (hz J).1, add_mul c c' (lam J) ▸ (hy J).2.integralIn_add (hz J).2⟩

theorem eqEq9 (hy : A.Mul2 lam c y) (g : ℕ → RenamingGroup CoordIdx) : A.Mul2 lam c fun J => A.toFieldSystem.eqEq9 (g J) (y J) :=
  fun J => ⟨(hy J).1.eqEq9 _, fun a => congrArg ((A.act.hom (g J)).app Unit) ((hy J).2.1 a),
    (congrArg _ (hy J).2.2.1).trans (LatticeSystem.Hom.app_top_eq_top _), (congrArg _ (hy J).2.2.2).trans (LatticeSystem.Hom.appBotEqBot _)⟩

theorem const (A : GlobalSystem) (lam : ℕ → ℕ) : A.Mul2 lam 1 fun J => RFiltration.const (lam J) := fun J => by
  refine ⟨by simpa only [RFiltration.zero_rFiltration_aux_eq] using RangeStepFinite.trivObj.aux30 (lam J), .aux406 (fun a => ?_) ⟨?_, ?_⟩⟩
  · have : a ≤ lam J ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ lam J := by
      rw [← Int.cast_natCast, Int.cast_le, Int.ceil_le]
    simp only [RFiltration.const_rFiltration_step_eq_le_top_bot, this]
  · exact fun a ha => RFiltration.const_rFiltration_step_eq_top (ha.trans ((neg_nonpos.2 (by positivity)).trans (by positivity)))
  · exact fun a ha => RFiltration.const_rFiltration_step_eq (by simpa using ha)

theorem aux241 (h : A.Mul2 lam c y) (J : ℕ) : ((lam J : ℝ≥0)⁻¹ • y J).Eq5 c := by
  refine ((h J).2.aux241.smul _).mono ?_
  push_cast
  rw [mul_comm, mul_assoc]
  exact mul_le_of_le_one_right c.cast_nonneg mul_inv_le_one
end GlobalSystem.Mul2

theorem RFiltration.ge_zero_inv_smul {L : Type*} [ValLattice L] {n : ℕ} (hn : n ≠ 0) (y : RFiltration L) (b : ℝ) :
    ((n : ℝ≥0)⁻¹ • y).step b = y.step (b * n) := by
  rw [RFiltration.smul_step_step (by simpa using hn)]
  simp

end CoreLib
