module

public import Arithmetic.CoreLib.ModP.NeImpOpposite
public import Arithmetic.CoreLib.ModP.MulAddModP
import Arithmetic.CoreLib.ModP.FrobLimitZeroOnePointOne
import Arithmetic.CoreLib.ModP.MapEndLeSub

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity ProjLine Matrix
variable {K : Type} [Field K] {M : FinSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem NeImpOpposite.mulAdd_sub_one {L : OnePoint K → bool2 M} (hL : NeImpOpposite p L) (ha : PtEmbLawOnEq p L) (j : ℕ) (G : ImpIdemMulEqNe M)
    (hG : ∀ i : ℤ, G.iSupGeDef i = (L (0 : K)).step (i / p ^ j) ∧ G.ltLt i = (L OnePoint.infty).step (-(i / p ^ j)))
    (n : ℕ) (β : ℝ) :
    ((L (1 : K)).step β).mapEnd (G.aux43 (mulAddModP K (-1) (-1) n)) ≤ (L (1 : K)).step (β - n / p ^ j) := by
  have opposite2 : RFiltration.Opposite (L (0 : K)) (L OnePoint.infty) :=
    NSMapEndLe.ptEmb_eq_zero_zMod_eq_zero (K := K) p ▸ hL.opposite2 (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have ha₀ : ∀ a, (L (0 : K)).lawOn {a} = 0 := NSMapEndLe.ptEmb_eq_zero_zMod_eq_zero (K := K) p ▸ ha (0 : ZMod p)
  let S : NSMapEndLe.Struct47 M := ⟨L (0 : K), L OnePoint.infty, L (1 : K), G, 1 / p ^ j,
    fun a => FinSystem.isCompl_step_sub2 opposite2 (ha₀ a), fun i => by rw [(hG i).1, mul_one_div],
    fun i => by rw [(hG i).2, mul_one_div]⟩
  rw [← mul_one_div]
  exact S.mulAdd_sub_one p rfl ha₀ (v := (1, 1)) (by simp) (NSMapEndLe.dist2 p hL) n β
omit [IsAlgClosed K] [Algebra (ZMod p) K] [CharP K p] in
theorem mapEnd_aux_mulAdd_sub_one_zero_le (G : ImpIdemMulEqNe M) (P : ℤ → M.Sub Unit) (anti : Antitone P)
    (h : ∀ (n : ℕ) j, (P j).mapEnd (G.aux43 (mulAddModP K (-1) (-1) n)) ≤ P (j - n)) :
    (∀ (n : ℕ) j, (P j).mapEnd (G.aux43 (mulAddModP K (-1) 0 n)) ≤ P (j - n)) ∧
      ∀ (n : ℕ) j, (P j).mapEnd (G.aux43 (mulAddModP K 1 1 n)) ≤ P (j - n) :=
  ⟨NSMapEndLe.mapEnd_aux_mulAdd_sub_one_zero G anti h, NSMapEndLe.mapEnd_aux_mulAdd_one G h⟩
end CoreLib.ModP
