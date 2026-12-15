module

public import Arithmetic.CoreLib.ModP.CombUnitEqGt
public import Arithmetic.CoreLib.ModP.Isometry

@[expose] public section

noncomputable section
namespace CoreLib.ModP
variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem ne_zero_and_ne (p : ℕ) [Fact p.Prime] : ∃ α : AlgebraicClosure (ZMod p), α ≠ 0 ∧ α ≠ 1 := by
  classical
  obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosure (ZMod p)))
  exact ⟨α, by simpa using hα⟩

end CoreLib.ModP
