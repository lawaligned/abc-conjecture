module

public import Arithmetic.CoreLib.ModP.TendstoEqGtAtTop
import Arithmetic.CoreLib.ModP.LawOnLe

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity ProjLine Matrix
variable {K : Type} [Field K] {M : FinSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem NeImpOpposite.zeroOne_of_exists_finSystem (hM : M.totalOf = 1) {L : OnePoint K → bool2 M} (hL : NeImpOpposite p L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M' : FinSystem.{0} K) (φ : M.toLatticeSystem.Hom M'.toLatticeSystem)
      (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := M') (φ.app Unit A) = FinSystem.dimOf A) (L' : OnePoint K → bool2 M'),
      NeImpOpposite p L' ∧ PtEmbLawOnEq p L' ∧ (∀ s, dist (L' (ptEmb p s)) (FinSystem.fn101 φ hφ (L (ptEmb p s))) ≤ ε) ∧
      ∀ y, ZeroOneAnd L y → ZeroOneAnd L' (FinSystem.fn101 φ hφ y) := by
  have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨i₀, hi⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ one_lt)
  have small : ∀ n, NSPred6.zeroAdd p i₀ 0 - NSPred6.zeroAdd p i₀ n ≤ (⟨ε, hε.le⟩ : ℝ≥0) := fun n => by
    have : NSPred6.zeroAdd p i₀ 0 < ε := by simpa [NSPred6.zeroAdd] using hi
    exact (sub_le_self _ (NSPred6.zero_lt_zeroAdd i₀ n).le).trans this.le
  obtain ⟨M', φ, hφ, L', neImp, basisVec_zero_lawOn_eq, imp2, aux25⟩ := NSPred6.aux292 (𝒰 := hyperfilter ℕ)
    (fun n => (NSPred6.nonempty_struct_zeroAdd_zero hM hL i₀ n).some) small (fun n => ⟨_, mul_pos two_pos (NSPred6.zero_lt_zeroAdd i₀ n),
      Nat.hyperfilter_le_atTop <| (eventually_ge_atTop n).mono fun _ =>
        NSPred6.pred_absZero_mul_inv_pow (fun j => (NSPred6.zero_lt_zeroAdd i₀ j).le) (NSPred6.mul_zeroAdd_add_one i₀)⟩) hM
  exact ⟨M', φ, hφ, L', neImp, basisVec_zero_lawOn_eq, fun s => imp2 _, aux25⟩
end CoreLib.ModP
