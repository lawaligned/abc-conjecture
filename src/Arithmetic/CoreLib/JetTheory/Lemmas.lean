module
public import Arithmetic.CoreLib.ModP.LiftOneSmulWindowIndAndEq
import Arithmetic.CoreLib.JetTheory.Lemmas7
import Arithmetic.CoreLib.JetTheory.ToNNRealLeUpperEnd

@[expose] public section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace CoreLib.JetTheory
open MetricCone ModP
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W} {η l η' l' : ℝ} [W.IsDense]

theorem add_le_add6 (h : ModP.Struct39 p η l) (h' : ModP.Struct39 p η' l') (sub : window η' l' ⊆ window η l) (L : Zero4 D η l)
    (L' : Zero4 D η' l') (j : ℕ) : Le (L'.G j) (L.G j) := by
  induction j with
  | zero =>
    rw [L.zero, L'.zero]
    exact fun _ _ _ => rfl
  | succ j ih => exact NSAux3.aux327 h h' (L.good j) (L'.good j) ih sub (L.good (j + 1)) (L.step j) (L'.step j)

end CoreLib.JetTheory
