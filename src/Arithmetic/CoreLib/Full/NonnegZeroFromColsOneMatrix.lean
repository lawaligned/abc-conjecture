module

public import Arithmetic.CoreLib.Full.NonemptyLocal
public import Arithmetic.CoreLib.ProjLine.Lemmas4Imports
import Arithmetic.CoreLib.NSZeroEqOne.SumFinRel

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

theorem Full.nonnegZero_fromCols_one_matrix (Z : Full) (D : ∀ ℓ : Nat.Primes, Z.Local2 ℓ) {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ)
    (U : ρ → Z.M.Sub Unit) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ)
    (hU : ∀ j, U j ∈ Z.eqMassEq.fn143) (h0 : S 0 = ProjLine.boxProd U)
    (hS : ∀ i : Fin n, S (i + 1) = S i ⊔ LatticeSystem.Sub.along (fun j => (v j i : ℚ)) ⊤) (hn : S n = ⊤) :
    ∃ w, NonnegZeroLe2 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => FinSystem.dimOf (U j)) fun i : Fin n => FinSystem.dimOf (S (i + 1)) - FinSystem.dimOf (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n, (D ℓ).R.T.rel ((D ℓ).inclOf2.inclOf (S (i + 1)))
        ((D ℓ).inclOf2.inclOf (S i) ⊔ LatticeSystem.Sub.along (fun j => v j i) (D ℓ).R.T.o) ≤
      ENNReal.ofReal (sumMulLog (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) := by
  choose x b hx e using hU
  obtain rfl : U = fun j => (Z.F (x j)).step (b j) := funext e
  have h : NSZeroEqOne.ZeroEqOne (fun j => Z.F (x j)) b v S := ⟨h0.trans (NSZeroEqOne.boxProd_eq_one_matrix _), hS, hn⟩
  obtain ⟨w, hw, le⟩ := NSZeroEqOne.nonnegZero_and (A := Finset Nat.Primes × Set.Ioi (0 : ℝ))
    (h.sum_eq_gt Z.rep.mass).le
    (fun a => ∑ ℓ ∈ a.1, ENNReal.ofReal (Real.log ℓ) * NSZeroEqOne.sumFinRel (D ℓ) v S a.2)
    fun a ε hε => NSZeroEqOne.sum_mem_ofReal_log hx h a.2.2 D a.1 hε
  refine ⟨w, hw, ?_⟩
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun P => le_of_tendsto (tendsto_finsetSum P fun ℓ _ =>
    ENNReal.Tendsto.const_mul (NSZeroEqOne.tendsto_sumFin_atTop_sum (D ℓ)) (.inr ENNReal.ofReal_ne_top)) ?_
  filter_upwards [eventually_gt_atTop 0] with ϑ x2 using le (P, ⟨ϑ, x2⟩)

end CoreLib
