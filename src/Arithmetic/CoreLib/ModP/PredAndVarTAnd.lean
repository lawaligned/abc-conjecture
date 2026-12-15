module

public import Arithmetic.CoreLib.ModP.UnitTheoremAtZeroOneEqGtZeroGe
public import Arithmetic.CoreLib.ModP.DistZeroMulPowField
public import Arithmetic.CoreLib.ModP.PredLmapDomainSuccSuccAndOfPredDefZero
import Arithmetic.CoreLib.ModP.Lemmas13
import Arithmetic.CoreLib.ModP.InnerLeInnerUnit
import Arithmetic.CoreLib.ModP.InnerUnitEqInner

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N}
open VecImpCovec NSInvEqAnd NSAnd3 NSStruct10
variable [IsAlgClosed K]
theorem pred_and_def_and (hM : M.totalOf = 1) {ι : Type} [Fintype ι] (𝒢 : ι → VecImpCovec a)
    (h : ∀ i k, ZeroAndZero (𝒢 i) (𝒢 k)) (i₀ : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : Imp2 (𝒢 i₀) ε) (Ψ : Imp2 (𝒢 i₀).aux44 ε), Φ.Pred ε ∧ (∀ i, Φ.Def4 (𝒢 i) ε) ∧
      inner_ Ψ.sig Ψ.zero5 - ε ≤ inner_ Φ.sig (a.unit2 (theoremAtSwapTheorem p 0 1) Ψ.zero5) := by
  set X := 𝒢 i₀
  have hc : ∀ i, ZeroAndZero X (𝒢 i) := h i₀
  obtain ⟨η, hη, zero_le_eq_gt⟩ := aux399 hM hc h hε Finset.univ hε
  obtain ⟨j₁, x2, fibre⟩ := eq_eqGt_and_pred hM X hη
  obtain ⟨j₂, x3, x4⟩ := eq_eqGt_and_pred hM X.aux44 hε
  set B := nrm X.aux44.fieldEqGt + ε + (p + 1) / 2 * nrm (X.aux44.f 0)
  have hB : 0 < B := add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (zero_le_nrm _) hε)
    (mul_nonneg (by positivity) (zero_le_nrm _))
  obtain ⟨ϱ, x7, j, hj, j', hj', θ', x5, imp2⟩ := dist_zero_mulPow_field (p := p) hM (mapPtEmbDef p K) (invFunPtEmbVariable p X.fn203) (oppositeAnd_zero_one X)
    (opposite9 X 1).symm (aux310 fun s => by rw [invFun_ptEmb_eq]; exact (X.zeroAnd13.pred_and_pred_absInfty s).1)
    (div_pos hε hB) (max j₁ j₂) (max x2 x3)
  obtain ⟨Φ₀, H₀, pos, -, predPred⟩ := fibre j' (le_of_max_le_left hj') ϱ (le_of_max_le_left x7) 0 ⟨le_rfl, one_pos⟩
  obtain ⟨Ψ, x6, pos', -, -⟩ := x4 j (le_of_max_le_right hj) ϱ (le_of_max_le_right x7) θ' x5
  rw [← mapPt_eq_zero_mapPt, ← eqGt_zero_ge_zero hM, ← unit_theoremAt_zero_one_eqGt_zero_ge hM, ← H₀, ← x6, ← Imp2.sig, ← Imp2.sig] at imp2
  obtain ⟨Φ, D, cut, small⟩ := zero_le_eq_gt Φ₀
  refine ⟨Φ, Ψ, pred40 (cut.predPred 0 predPred) hε.le, fun i n hn => ?_, ?_⟩
  · have V := (cut.mul_sub_mul fun k => predDef_zero_and_predDef_zero (h i k)).trans (sub_le_zero5 pos (hc i))
    have two := (cut.mul_sub_mul fun k => predDef_zero_and_predDef (h i k) 2).trans (sub_le_zero4 pos (hc i))
    have zero := small i (Finset.mem_univ i)
    interval_cases n
    · exact zero
    · linarith [sub_one_le_sub (𝒢 i) Φ.H₀]
    · exact two.trans hε.le
  · set u := a.unit2 (theoremAtSwapTheorem p 0 1) Ψ.zero5
    have aux25 : ∀ i, (𝒢 i).PredDefEqv 0 u := fun i => predDef_zero_unit_theoremAt pos' (hc i)
    have sumMemTheorem := inner__le_inner__unit2 _ (pred_mulPow (p := p) X.opposite2 j' 0 ϱ (aux25 i₀)) (a.unit2 (theoremAtSwapTheorem p 0 1) Ψ.sig)
    have subLe := inner__sub_inner__le_nrm_mul_dist u ((mulPowDefOppositePairSub p X.opposite2 j' 0 ϱ).eq54.unit2 (a.unit2 (theoremAtSwapTheorem p 0 1) Ψ.sig)) Φ₀.sig
    have err : nrm u * dist ((mulPowDefOppositePairSub p X.opposite2 j' 0 ϱ).eq54.unit2 (a.unit2 (theoremAtSwapTheorem p 0 1) Ψ.sig)) Φ₀.sig ≤ ε := by
      rw [dist_comm, nrm_unit_eq_nrm]
      exact (mul_le_mul (nrm_zero_le_nrm_fieldEq_add_one Ψ) imp2 dist_nonneg hB.le).trans_eq (mul_div_cancel₀ ε hB.ne')
    rw [inner__eq_inner_ u, inner__eq_inner_ u] at subLe
    rw [cut.sig hc (sub_le_zero5 pos X.zeroAnd13), ← inner__unit_eq_inner_6 a (theoremAtSwapTheorem p 0 1)]
    linarith [cut.inner__inner__le aux25 Φ₀.sig]
theorem pred_and_varT_and (hM : M.totalOf = 1) (d : FintypeSubApp a b) {X : VecImpCovec a} {X' : VecImpCovec b} (hX : d.Pred10 X X')
    (z : N.F) (hz : RFiltration.Pred64 X'.V X'.V' z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : Imp2 X ε) (Ψ : Imp2 X.aux44 ε), (∀ Z, Φ.Pred63 ε Z) ∧ (∀ Y, Φ.VarT ε Y) ∧ (∀ Z, Ψ.Pred63 ε Z) ∧
      (∀ Y, Ψ.VarT ε Y) ∧ inner_ (d.unit2 (a.unit2 (theoremAtSwapTheorem p 0 1) Ψ.sig)) z - ε ≤ inner_ (d.unit2 Φ.sig) z := by
  obtain ⟨hV, hV'⟩ := unit_eq_and_unit_eq hX
  obtain ⟨x7, Sec112⟩ := inner__unit_mulPow_sub hM (oppositeAnd_zero_one X) (opposite9 X 1).symm (mapPtEmbEq X.fn203) (pred_mapPt X) (0 : K)
    d.toFintypeSubImp (hV ▸ hV' ▸ X'.opposite7 :) z (hV ▸ hV' ▸ hz :) hε
  obtain ⟨j₁, x2, fibre⟩ := eq_eqGt_and_pred hM X hε
  obtain ⟨j₂, x3, x4⟩ := eq_eqGt_and_pred hM X.aux44 hε
  obtain ⟨θ, hθ, θ', x5, le⟩ := Sec112 (max x7 (max x2 x3)) (le_max_left _ _) (max j₁ j₂)
  obtain ⟨Φ, x8, pos, var, -⟩ := fibre _ (le_max_left j₁ j₂) _ (le_max_of_le_right (le_max_left x2 x3)) θ hθ
  obtain ⟨Ψ, x6, pos', var', -⟩ := x4 _ (le_max_right j₁ j₂) _ (le_max_of_le_right (le_max_right x2 x3)) θ' x5
  rw [← eqGt_zero_ge_zero hM, ← unit_theoremAt_zero_one_eqGt_zero_ge hM, ← x8, ← x6] at le
  exact ⟨Φ, Ψ, fun Z => pred38 (pos Z) hε.le, var, fun Z => pred38 (pos' Z) hε.le, var', le⟩

end CoreLib.ModP
