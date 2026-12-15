module

public import Arithmetic.CoreLib.ModP.UnitEqGtEqEqGtOfExistsFinSystem
public import Arithmetic.CoreLib.ModP.InnerEqGtEqSumMemInner
import Arithmetic.CoreLib.ModP.CurveReduction

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone
variable {p : ℕ} [Fact p.Prime]

theorem nrm_eqGt_le_nrm {M : FinSystem.{0} (Fbar p)} {Ξ f3 : M.F} (o1 : RFiltration.Opposite Ξ f3) (C : Finset (OnePoint (ZMod p)))
    {x y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ C, RFiltration.Pred64 Ξ f3 (y v)) (h : ∀ v ∈ C, Eq7 Ξ (x v) (y v)) (s) :
    nrm (eqGtEq5 p C x s) ≤ nrm (eqGtEq5 p C y s) ∧
      (nrm (eqGtEq5 p C y s) ≤ nrm (eqGtEq5 p C x s) → 3 ≤ C.card → s ∉ C → Eq7 Ξ (eqGtEq5 p C x s) (eqGtEq5 p C y s)) := by
  obtain ⟨N, d, V', eq53, bot⟩ := unit_eqGt_eq_eqGt_of_exists_finSystem Ξ
  have statement_eq : eqGtEq5 p C (fun v => d.unit2 (x v)) s = d.unit2 (eqGtEq5 p C y s) := by
    rw [bot C y s (inner__eqGt_eq_sum_mem_inner_ o1 hy s).le]
    exact eqGt_eq_eqGt8 (fun v fn94 => dist_eq_zero.1 ((iInf_eq_iInf6 eq53 _ _).symm.trans (h v fn94))) s
  have nrm_eq_nrm4 : nrm (eqGtEq5 p C (fun v => d.unit2 (x v)) s) = nrm (eqGtEq5 p C y s) := by
    rw [statement_eq]
    exact (RFiltration.inner__le_inner__pushforward_and_nrm (d.eq53 Unit) (d.dimOfEqDimOf Unit) (d.top_eq Unit) (eqGtEq5 p C y s) 0).2
  let x' : OnePoint (Fbar p) → M.F := fun v => x (Function.invFun (ptEmb p) v)
  refine ⟨(nrm_frobLimit_le_nrm_frobLimit_eq_gt p (C.map (ptEmb p)) x' (ptEmb p s) d (ptEmb p s)).trans nrm_eq_nrm4.le, fun le h3 hs => ?_⟩
  rw [Eq7, iInf_eq_iInf6 eq53, ← statement_eq, dist_eq_zero]
  exact unit_frobLimit_eq_frobLimit p (C.map (ptEmb p)) x' d (s := ptEmb p s) (by simpa using h3) (by simpa using hs) (nrm_eq_nrm4.trans_le le)

end CoreLib.ModP
