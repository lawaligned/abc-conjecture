module

public import Arithmetic.CoreLib.GlobalSystem.AbsNilFintype
import Arithmetic.CoreLib.NSActOnCast.EqElimInr
import Arithmetic.CoreLib.NSActOnCast.FromBlocksOneZero

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace GlobalSystem
variable {A : GlobalSystem} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem AbsNilFintype.add_sumPrimes_eqInl_add {S : A.M.Sub (ι ⊕ κ)} {a : ι → ℝ} {a' : κ → ℝ} {c : ι → ℕ} {c' : κ → ℕ} {X X' y y'}
    (h' : A.AbsNilFintype κ (flat S) a' c' X' y') (h : A.AbsNilFintype ι (aux50 S) a c X y) :
    ∃ X'', X' + A.sumPrimesOfReal (eqInlOne ι κ) S + X ≤ X'' ∧
      A.AbsNilFintype (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') := NSActOnCast.add_sumPrimes_eqInl_add h' S rfl h

theorem AbsNilFintype.mul_dimOf (S : A.M.Sub ι) (α : ℝ) : ∃ X, A.AbsNilFintype ι S (fun _ => α) 0 X (α * FinSystem.dimOf S) :=
  NSActOnCast.mul_dimOf α _ ι rfl S

theorem AbsNilFintype.sub_sumLog {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {S' : A.M.Sub μ}
    {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.AbsNilFintype (κ ⊕ μ) (aux51 (aux23 g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.sumPrimesOfReal g S ≤ X' ∧ y - sumLogOne g ≤ y' ∧
      A.AbsNilFintype ((ι ⊕ κ) ⊕ μ) (aux51 (aux51 S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := NSActOnCast.sub_sumLog hg hab h

end GlobalSystem
end CoreLib
