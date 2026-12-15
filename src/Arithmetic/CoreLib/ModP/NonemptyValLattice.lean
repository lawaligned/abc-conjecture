module

public import Arithmetic.CoreLib.ModP.StepSubEq
import Arithmetic.CoreLib.ProjLine.SumEqSumMemInner
import Arithmetic.CoreLib.RFiltration.InnerConstEqMul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone ProjLine

variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K}

private theorem add_sum_mem_ofReal (x y : Pred36 (Struct34.one_one K) M) (T : Finset K) :
    Pred36.fn179 (x ⊔ y) + Pred36.fn179 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal
      (val (Pred36.ev (s : OnePoint K) x ⊓ Pred36.ev (s : OnePoint K) y) - val (x ⊓ y)) ≤ Pred36.fn179 x + Pred36.fn179 y := by
  have h := Pred36.drop x y (T.map ⟨_, OnePoint.coe_injective⟩)
  rwa [Finset.sum_map] at h

private def push (φ : M.toLatticeSystem.Hom M.toLatticeSystem) (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := M) (φ.app Unit A) = FinSystem.dimOf A) :
    BoundedLatticeHom (Pred36 (Struct34.one_one K) M) (Pred36 (Struct34.one_one K) M) where
  toFun := Pred36.hom φ hφ
  map_sup' := Pred36.eq426 φ hφ
  map_inf' := Pred36.eq329 φ hφ
  map_top' := Pred36.top_pred_eq_top φ hφ
  map_bot' := ValLattice.eq_bot6 (by rw [Pred36.eq400, ValLattice.val_bot])

private theorem onePoint_projLine_oneOne_zero (c : Struct21 M) (s : K) (a : ℝ) :
    Pred36.ev (s : OnePoint K) ((c.projLineCoreLib (Struct34.one_one K) 0).step a) = (c.eq20 (s, 1)).step a := rfl

private theorem integral_projLine_oneOne_zero (c : Struct21 M) :
    ∫⁻ a, Pred36.fn179 ((c.projLineCoreLib (Struct34.one_one K) 0).step a) ≤ ENNReal.ofReal c.fn179 := by
  obtain ⟨fin, le⟩ := c.projLine_neDef_and_projLine (Λ := Struct34.one_one K) 0
  rw [Struct34.oneOne_eq_one, NNReal.coe_one, div_one] at le
  exact (ENNReal.ofReal_toReal fin).ge.trans (ENNReal.ofReal_le_ofReal le)

private theorem eqEq_indic_eq (s : OnePoint K) (U : M.Sub Unit) (x : Pred36 (Struct34.one_one K) M) :
    Pred36.eqEq3 s (RFiltration.indic U) x = val (U ⊓ Pred36.ev s x) := by
  rw [Pred36.eqEq_eq_inner__indic2 s (a := 0) (RFiltration.indic_step_eq_top U le_rfl)
    (fun b hb => RFiltration.indic_step_eq_bot U (by simpa using hb)), RFiltration.inner__indic_eq, inf_comm]
  rfl

private theorem sum_onePoint_sub_toReal {k : ℕ} (D : Data2 M k) (U : Fin k → M.Sub Unit) (c : Fin k → K)
    (hz : ∀ v, D.z v = RFiltration.indic (U v)) (hg : ∀ v, D.g v = ptMatrix (c v : OnePoint K)) {x : Pred36 (Struct34.one_one K) M}
    (hx : Pred36.fn179 x ≠ ∞) : ∑ v, val (U v ⊓ Pred36.ev (c v : OnePoint K) x) - (Pred36.fn179 x).toReal ≤
      inner_ (RFiltration.indic x) (D.eqGtTheoremPred.projLineCoreLib (Struct34.one_one K) 0) := by
  classical
  let nd : Fin k → OnePoint K := fun v => c v
  have inj : Function.Injective nd := fun v w e => by
    by_contra ne
    exact D.field16 ne (by rw [hg, hg, show (c v : OnePoint K) = c w from e, mul_comm])
  have zero : ∀ v, D.mulSum v (pointOf (nd v)) = 0 := fun v => by simp [Data2.mulSum, hg, nd, ptMatrix, pointOf]
  have H := D.leInner_zero (Struct34.one_one K) (Finset.univ.map ⟨nd, inj⟩) (Function.extend nd D.z fun _ => 0) nd
    (fun v => by simp) zero (fun v => (inj.extend_apply _ _ v).symm)
  have h := H.sum_mem_eqEq_sub hx
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, inj.extend_apply, hz, eqEq_indic_eq] at h
  exact h

theorem nonempty_valLattice2 {K : Type} [Field K] [Infinite K] (M : FinSystem.{0} K) (hM : M.totalOf = 1) :
    Nonempty (ValLatticeTotalOfEq M hM) :=
  ⟨{ S := Pred36 (Struct34.one_one K) M
     totalOfEqOne := Pred36.totalOf_eq.trans hM
     ev := fun s => Pred36.ev (s : OnePoint K)
     eq66 := fun s => Pred36.eq66 (s : OnePoint K)
     topEqTop := fun s => Pred36.top_pred_one_eq (s : OnePoint K)
     fn274 := Pred36.eqMap_sup'Eq _ M
     eq75 := fun _ _ => rfl
     dg := Pred36.fn179
     eqZero2 := Pred36.eqZero2
     aux66 := Pred36.aux66
     drop := add_sum_mem_ofReal
     push := fun φ hφ =>
       ⟨push φ (hφ Unit), Pred36.eq400 φ (hφ Unit), fun _ _ => rfl, Pred36.le251 φ (hφ Unit)⟩
     hn := fun D => ⟨D.eqGtTheoremPred.projLineCoreLib (Struct34.one_one K) 0, onePoint_projLine_oneOne_zero D.eqGtTheoremPred, integral_projLine_oneOne_zero D.eqGtTheoremPred,
       fun U c hz hg _ hx => sum_onePoint_sub_toReal D U c hz hg hx⟩ }⟩

end CoreLib.ModP
