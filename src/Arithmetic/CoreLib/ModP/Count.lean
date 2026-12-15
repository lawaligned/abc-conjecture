module

public import Arithmetic.CoreLib.ModP.Lemmas2
public import Arithmetic.CoreLib.ModP.DimOfAddOneLe
public import Arithmetic.CoreLib.ProjLine.LawOnEqLawOn
public import Arithmetic.CoreLib.ModP.CurveReduction
import Arithmetic.CoreLib.ModP.SumEqInftyAdd
import Arithmetic.CoreLib.ModP.LhsFrobIterInvSmul

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity ProjLine
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem Plane2.average_eq_average_add_sum_average (P : Plane2 p M) : P.fn151.average = P.c.z.average + ∑ j, ∑ a, (P.z j a).average :=
  NSAddEq.average_eq_average_add_sum_average P P.integralIn_add_one_mul
theorem Plane2.sum_mapPt_average_add_sum_mapPt_average (P : Plane2 p M) : ∑ j, (P.mapPtInvFunInfty j).average + ∑ a, ∑ b, (P.mapPtInvFunInftyDefOnePoint a b).average =
    (p + 1) * (P.c.z.average + ∑ j, ∑ a, (P.z j a).average) := NSAddEq.sum_mapPt_average_add_sum_mapPt_average P
theorem Plane2.count2 (P : Plane2 p M) : ∑ j, nrm (P.mapPtInvFunInfty j) ^ 2 + ∑ a, ∑ b, nrm (P.mapPtInvFunInftyDefOnePoint a b) ^ 2 -
    p * (nrm P.c.z ^ 2 + ∑ j, ∑ a, nrm (P.z j a) ^ 2) ≤ nrm P.fn151 ^ 2 := by
  obtain ⟨n, h₁, h₂⟩ := (P.one19.and P.aux33).exists
  have h := h₁.trans h₂
  have hc : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
    have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
    rw [this, Fintype.card_option, ZMod.card]; push_cast; ring
  have hT := P.average_eq_average_add_sum_average
  have hP := P.sum_mapPt_average_add_sum_mapPt_average
  simp only [mulTotalOfSub, nrmPowSub, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hc, hT] at h
  have e : ∑ a, ∑ b, (P.mapPtInvFunInftyDefOnePoint a b).average =
      (p + 1) * (P.c.z.average + ∑ j, ∑ a, (P.z j a).average) - ∑ j, (P.mapPtInvFunInfty j).average := by linarith
  rw [e] at h
  nlinarith [h]
variable [CharP K p] [PerfectRing K p]
theorem aux38 (f : ℕ) (c : OppositePair M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    let z₀ : M.F := ((Struct34.frobIter K p).Q f)⁻¹ • c.z
    let f3 : M.F := ((Struct34.frobIter K p).Q f)⁻¹ • c.z'
    ∑ j, nrm (zero7 p (mapPtEmbDef p K) (invFunEqGt z₀ z j)) ^ 2 + ∑ a, ∑ b, nrm (zero7 p (mapPtEmbDef p K) (invFunEqGtElimInfty z a b)) ^ 2 -
        p * (nrm z₀ ^ 2 + ∑ j, ∑ a, nrm (z j a) ^ 2) ≤
      nrm (frobLimit p (mapPtEmbDef p K) (invFunPtEmbVariable p fun j => (zero7 p (mapPtEmbDef p K) (invFunEqGt z₀ z j)).fn275 f OnePoint.infty c) s ⊞₂
        (p : ℝ≥0) • f3) ^ 2 := NSAddEq.lhs_frobIter_inv_smul Plane2.count2 Plane2.integralIn_add_one_mul f c z s
end CoreLib.ModP
