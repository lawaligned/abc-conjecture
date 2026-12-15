module

public import Arithmetic.CoreLib.NSAbsFinEq.Dense
import Arithmetic.CoreLib.NSAbsFinEq.ContinuousEqGt

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq

open MetricCone
namespace ImpImp5
variable {R : UltrafilterFilterLeAtTopImp} (S : ImpImp5 R)

private theorem lam_pow_le_mul {u : ℕ → ℕ} (h : (fn3.inf u).IsValid R) :
    ∃ c : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ c * Real.log (u i) := by
  have pos : 0 < R.fn65 fun i => Real.log (u i) := h.2.2 u rfl
  refine ⟨2 / R.fn65 fun i => Real.log (u i), ?_⟩
  filter_upwards [S.lam_pow_le_pow, (UltrafilterFilterLeAtTopImp.Exists2.tendsto_eq_gt_log_eq h.2.1).1.eventually_const_lt (half_lt_self pos),
    UltrafilterFilterLeAtTopImp.tendsto_filter_atTop.eventually_gt_atTop 0] with i hi h6 tendstoAtTop
  refine (hi.1.trans hi.2).trans ?_
  rw [lt_div_iff₀ tendstoAtTop] at h6
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  simp only [fn3.u] at h6
  linarith

theorem struct_and_impGe (u : ℕ → ℕ) : ∃ v : S.MetricSpaceConvexityMulAction, (fn3.inf u).IsValid R → v.Struct52 ∧ ImpGeZeroStructOne u v := by
  by_cases h : (fn3.inf u).IsValid R
  · obtain ⟨P⟩ := S.d.nonempty_valLattice R.U R.hU u S.lam (S.tendstoLamAtTop.mono_left R.hU) (S.lam_pow_le_mul h)
    obtain ⟨ι, hι, average2, val⟩ := eq_cls P
    exact ⟨eqGtOneFieldEq P ι, fun _ => ⟨eqGt_struct hι average2 val, impGe_eqGt hι val⟩⟩
  · let : Convexity PUnit := { exists3 := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul ProjectiveVarieties PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, field5 := fun _ _ => 0 }, fun h' => absurd h' h⟩
end ImpImp5

end CoreLib.NSAbsFinEq
