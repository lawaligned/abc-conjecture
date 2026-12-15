import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa30EqGt
import Arithmetic.ExplicitBounds.SubspaceTheorem.SumMemRangeAddOnePowLe
import Arithmetic.ExplicitBounds.SubspaceTheorem.OfRealExpSub
import Arithmetic.ExplicitBounds.SubspaceTheorem.TransEqGt
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrime7
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrime4

namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open NSLeCoeffEq _root_.NumberField Module

theorem leImp26 : LeImpSingleBound2Eq :=
  leImp37 (leImp13 (leImp7 leImp2))
      (factPrime125 factPrime47)

theorem exists_hyperplane_of_singleBound2 (r R n : ℕ) (K : Type) [Field K] [NumberField K]
    (L : Fin R → Fin r → K) (T : Finset (FinitePlace K)) (f3 : InfinitePlace K → Fin r → Fin R)
    (h6 : FinitePlace K → Fin r → Fin R) (hr : 2 ≤ r) (hF : Frames2 L T f3 h6) (x : Fin r → K)
    (hx : x ≠ 0)
    (hle : lhs L T f3 h6 x ≤ Real.exp (-(r + 1 / ((n : ℝ) + 1)) * finrank ℚ K * affineHeight2 x))
    (hlt : singleBound2 r R (finrank ℚ K) n * (1 + listHeight2 L + Real.log |(discr K : ℝ)| +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < affineHeight2 x) :
    ∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight2 y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight2 L) := by
  have hd : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  obtain ⟨y, hy0, hy, hh⟩ := leImp26 r R _ n hr K rfl L T f3 h6 hF x hx
    (by
      rw [Real.rpow_def_of_pos (fieldNumber30.2.2.1 K r x hx).1]
      refine hle.trans (le_of_eq (congrArg Real.exp ?_))
      rw [affineHeight2]
      field_simp)
    (by
      rw [oneAddListHeight2AddLog, prodMemAbsNorm, Real.log_prod fun v _ => Nat.cast_ne_zero.2
        (Ideal.absNorm_eq_zero_iff.not.2 v.maximalIdeal.ne_bot)]
      exact hlt)
  exact ⟨y, hy0, hy, by simpa using hh⟩

end ExplicitBounds2.SubspaceTheorem2
