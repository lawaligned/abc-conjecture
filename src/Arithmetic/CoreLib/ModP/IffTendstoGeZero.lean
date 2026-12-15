module

public import Arithmetic.CoreLib.ModP.IInfGeZero

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace CoreLib.ModP
open MetricCone
variable {K : Type} [Field K] {M : FinSystem.{0} K} {Ξ x y z : M.F}

theorem Eq7.aux37 (Ξ x : M.F) : Eq7 Ξ x x := aux449 (t := 0) rfl
theorem Eq7.symm (h : Eq7 Ξ x y) : Eq7 Ξ y x := (iInf_eq_iInf9 Ξ y x).trans h
theorem Eq7.trans (h : Eq7 Ξ x y) (h' : Eq7 Ξ y z) : Eq7 Ξ x z :=
  le_antisymm ((iInf_le_iInf_add_iInf Ξ x y z).trans (by rw [h, h', add_zero])) (zero_le_iInf Ξ x z)
theorem Eq7.smul (h : Eq7 Ξ x y) (c : ℝ≥0) : Eq7 Ξ (c • x) (c • y) := by rw [Eq7, iInf_smul_eq_mul, h, mul_zero]
theorem iff_tendsto_ge_zero :
    Eq7 Ξ x y ↔ Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 0) :=
  ⟨fun h => h ▸ tendsto_ge_zero_eq2 Ξ x y, tendsto_nhds_unique (tendsto_ge_zero_eq2 Ξ x y)⟩
theorem Eq7.iInf_eq_iInf6 (h : Eq7 Ξ x y) (z : M.F) : iInfGeZero Ξ x z = iInfGeZero Ξ y z :=
  le_antisymm ((iInf_le_iInf_add_iInf Ξ x y z).trans (by rw [h, zero_add]))
    ((iInf_le_iInf_add_iInf Ξ y x z).trans (by rw [h.symm, zero_add]))

end CoreLib.ModP
