module

public import Arithmetic.CoreLib.Networks.ElimPosElimEqGt
import Arithmetic.CoreLib.Networks.MulIndicMem
import Arithmetic.CoreLib.Networks.DropOmitFintype
import Arithmetic.CoreLib.Networks.PredAbsEqGtUnivNeZeroAnd

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v, Fintype (X₀ v)]

theorem defSum_sumImp_node_elim (F : Flat) [Nonempty V] {D : FintypeDecidableEqFintypeDecidableEqFintype B} {ε γ₀ G Φ : ℝ} (hD : D.And3 ε γ₀) (T : fn2 B Z W V X)
    (T₀ : fn2 B Z₀ W₀ V X₀) (h0 : T₀ ≠ 0) (y : V → Plane) (hG : Flat.halfPerimeter (D.elimPosElimEqGt y) ≤ G) (t : Imp5 D Z W)
    (hact : t.impEqNoneSum T ≠ 0)
    (hΦ : FintypeImpFinsetImpMemAnd F.toImpZeroImp (T.tensorProd T₀) y D.node D.pos Φ fun b => mul6 (D.absEqNodePos b))
    (hs : ∀ i, G * Real.log (Fintype.card Z₀) ≤ t.fn227 i) :
    F.val (defSumLogStruct (T₀.sumImpSum D.node) (Sum.elim y D.pos)) + F.val (defSumLogStruct (t.impEqNoneSum T) (D.elimPosElimEqGt y)) ≤
      Φ + ∑ b, t.aux32 b + (∑ b, mul6 (D.absEqNodePos b)) * Real.log (Fintype.card W₀) +
        (1 + Fintype.card B) * ε * Real.log (Fintype.card Z₀) + Fintype.card D.C * (G * Real.log 2) := by
  classical
  have steps : ∀ (H : Finset D.C) (s : B → Finset Z₀), NSAux2.predAbsInlPred t T T₀ s H ≠ 0 →
      F.val (defSumLogStruct (NSAux2.predAbsInlPred t T T₀ s H) (D.elimPosElimEqGt y)) ≤
        Φ + (∑ b, mul6 (D.absEqNodePos b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.aux32 b +
          ∑ i ∈ H, (mul6 (D.pos '' {a | D.impOption a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2) := by
    intro H
    induction H using Finset.induction_on with
    | empty => exact fun s h => by simpa using NSAux2.field102 t T T₀ s hD F y hΦ h
    | insert i H hi ih =>
      intro s h
      have : Nonempty Z₀ := ⟨(Function.ne_iff.1 h0).choose (D.imp3 i)⟩
      have := NSAux2.aux450 t T T₀ s hD hi F y ih hG (hs i) h
      rw [sum_insert hi]
      linarith
  obtain ⟨hN, eqOptionFin⟩ := NSAux2.predAbs_eq_gt_univ_ne_zero_and t T T₀ hD F y h0 hact
  have h6 := steps _ _ hN
  rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul] at h6
  linarith [mul_le_mul_of_nonneg_right hD.small (Real.log_natCast_nonneg (Fintype.card Z₀))]

end CoreLib.Networks
