module

public import Arithmetic.CoreLib.ProjLine.MapEndLeAndAdd
import Arithmetic.CoreLib.ProjLine.StepLeBoxProdFin
import Arithmetic.CoreLib.ProjLine.NrmSubZeroAveragePow
import Arithmetic.CoreLib.ProjLine.EqIInfEqGt

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} {k : ℕ}

theorem limUnder_div_le_eqEq_inv_smul_subZero (D : Data2 M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.Pred49 (subZeroOne g)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (c : Struct21 M) :
    D.eqGtTheoremPred.limUnderCofiniteEq c / ξ ≤ c.eqEq3 g (ξ⁻¹ • D.eqGtTheoremPred.eq20 (subZeroOne g)) := ExistsFinFintypeEq.limUnder_div_le_eqEq_inv_smul_subZero hg D hk hoff hξ h0 c
theorem fn82 (hM : M.totalOf = 1) (D : Data2 M k) (hk : 2 ≤ k) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0)
    (hoff : D.Pred49 (-g 0 1, g 0 0)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (z' : M.F) (R' : ℕ)
    (hz : IntegralIn z' R') : let x := (D.eq20 (-g 0 1, g 0 0)).average2
    nrm x ^ 2 / ξ - dist z'.average2 (ξ⁻¹ • x) * nrm x ≤
      (D.h hM).sub3 g z' R' - z'.average * ∑ v, (D.z v).average := by
  have := ExistsFinFintypeEq.nrm_subZero_average_pow hg D hk hoff hξ h0 hM z'
  rw [D.eqGtTheoremPred.eqEq_eq_sub2 hg hz, subZeroOne, D.average_eq_sum_average hoff.1, D.eq502 hoff] at this
  exact le_sub_iff_add_le.2 this
theorem eq_ge_zero_smul_one (Λ : Struct34 K) (D D' : Data2 M k) (hg : ∀ v a, D.g v 0 a = Λ.φ (D'.g v 0 a))
    (hz : ∀ v, D'.z v = (Λ.q : ℝ≥0) • D.z v) (p : K × K) (hp : p ≠ 0) :
    D'.eqGtTheoremPred.eq20 p = (Λ.q : ℝ≥0) • D.eqGtTheoremPred.eq20 (Λ.φ p.1, Λ.φ p.2) := by
  rw [Λ.eqPow, Λ.eqPow]
  exact ExistsFinFintypeEq.eq_ge_zero_smul_one_pow (ExistsFinFintypeEq.zeroLt14 Λ) D D' (fun v a => (hg v a).trans (Λ.eqPow _)) hz hp
theorem frobIter (P i : ℕ) [Fact P.Prime] [CharP K P] [PerfectRing K P] (D D' : Data2 M k) (p : K × K) (hp : p ≠ 0)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ P ^ i) (hz : ∀ v, D'.z v = ((P : ℝ≥0) ^ i) • D.z v) :
    D'.eqGtTheoremPred.eq20 p = ((P : ℝ≥0) ^ i) • D.eqGtTheoremPred.eq20 (p.1 ^ P ^ i, p.2 ^ P ^ i) := by
  simpa only [Nat.cast_pow] using ExistsFinFintypeEq.eq_ge_zero_smul_one_pow (ExistsFinFintypeEq.zeroLt_pow P i) D D' hg (by simpa only [Nat.cast_pow] using hz) hp
end ProjLine
end CoreLib
