module

public import Arithmetic.CoreLib.LatticeSystem.BotSubMapEndEq

@[expose] public section

noncomputable section
namespace CoreLib
universe u

namespace FinSystem
variable {R : Type} [CommRing R] {M : FinSystem.{u} R}

theorem isCompl_step_sub2 {x x' : M.F} (h : RFiltration.Opposite x x') {a : ℝ} (ha : x.lawOn {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := by
  obtain ⟨e, he, h₁, h₂⟩ := mul_eq_and_eq h a ha
  rw [← h₁, ← h₂]
  exact LatticeSystem.Sub.isCompl_top_sub_mapEnd he

end FinSystem
end CoreLib
