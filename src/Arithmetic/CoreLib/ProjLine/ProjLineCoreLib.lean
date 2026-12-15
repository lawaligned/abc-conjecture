module

public import Arithmetic.CoreLib.ProjLine.GenEqGenOne

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] [Infinite K] {Λ : Struct34 K} {M : FinSystem.{0} K}

abbrev DefEqEq (Λ : Struct34 K) (M : FinSystem.{0} K) := RFiltration (Pred36 Λ M)

namespace DefEqEq
def eq20 (ξ : DefEqEq Λ M) (s : OnePoint K) : M.F := RFiltration.pushforward (Pred36.ev s) (Pred36.eq66 s) (Pred36.top_pred_one_eq s) ξ
theorem eq482 (S : M.Sub Unit) : val (Pred36.fn274 Λ S) = val S := rfl
def fn274 (Λ : Struct34 K) (z : M.F) : DefEqEq Λ M :=
  RFiltration.pushforward (⟨Pred36.fn274 Λ, OrderHomClass.mono (Pred36.eqMap_sup'Eq Λ M)⟩ : M.Sub Unit →o Pred36 Λ M) eq482 Pred36.top_sub_unit_eq z
def eqEq3 (s : OnePoint K) (z : M.F) (ξ : DefEqEq Λ M) : ℝ := RFiltration.integralIoiZeroStepAdd (Pred36.eqEq3 s z) ξ
def integralStepDef (ξ : DefEqEq Λ M) : ℝ≥0∞ := ∫⁻ a, Pred36.fn179 (ξ.step a)
def NeDefDefEq (ξ : DefEqEq Λ M) : Prop := ξ.integralStepDef ≠ ∞
def fn179 (ξ : DefEqEq Λ M) : ℝ := ξ.integralStepDef.toReal
def sum3 (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (ξ : DefEqEq Λ M) : ℝ := ∑ v ∈ N, eqEq3 v (z v) ξ - ξ.fn179
def hom {N : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
    (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A) (ξ : DefEqEq Λ M) : DefEqEq Λ N :=
  RFiltration.pushforward (Pred36.hom φ hφ) (Pred36.eq400 φ hφ) (Pred36.top_pred_eq_top φ hφ) ξ
def fn217 [DecidableEq K] (γ : GL (Fin 2) K) (ξ : DefEqEq Λ M) : DefEqEq Λ M :=
  RFiltration.pushforward (Pred36.fn217 γ).toOrderEmbedding.toOrderHom (Pred36.eq514 γ) (Pred36.fn217 γ).map_top ξ
def frobIter (ξ : DefEqEq Λ M) : DefEqEq Λ M := RFiltration.pushforward Pred36.frobIter.toOrderEmbedding.toOrderHom Pred36.frobIter_eq Pred36.frobIter.map_top ξ
def eq54 {N : FinSystem.{0} K} (d : FinSystem.FintypeSubImp M N) (ξ : DefEqEq Λ M) : DefEqEq Λ N :=
  RFiltration.pushforward (Pred36.eq54 d) (Pred36.eq493 d) (Pred36.top_pred_eq_top3 d) ξ
end DefEqEq
theorem Struct21.antiAntitone_eq_gt_gen (c : Struct21 M) (Λ : Struct34 K) (f : ℕ) : AntiAntitoneStep fun a => Pred36.gen Λ f (c.step a) (c.deg a) := by
  have const : ∀ a S, c.step a = SatIsSaturatedNamespace.const S → Pred36.gen Λ f (c.step a) (c.deg a) = Pred36.fn274 Λ S := fun a S h =>
    Pred36.ext fun s => (congrArg (fun 𝔟 => SatIsSaturatedNamespace.at 𝔟 Λ f s) h).trans (SatIsSaturatedNamespace.const_eq S _)
  refine AntiAntitoneStep.aux166 (fun a b h s => SatIsSaturatedNamespace.le244 (c.anti h) _) (fun a => ?_)
    (c.low.imp fun a h => (const a _ h).trans Pred36.top_sub_unit_eq) (c.high.imp fun a h => (const a _ h).trans Pred36.bot_sub_unit_eq)
  obtain ⟨ε, hε, h⟩ := c.left a
  exact ⟨ε, hε, fun b hb => Pred36.ext fun s => congrArg (fun 𝔟 => SatIsSaturatedNamespace.at 𝔟 Λ f s) (h b hb)⟩
def Struct21.projLineCoreLib (c : Struct21 M) (Λ : Struct34 K) (f : ℕ) : DefEqEq Λ M := (c.antiAntitone_eq_gt_gen Λ f).unit2

end ProjLine
end CoreLib
