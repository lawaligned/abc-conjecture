module

public import Arithmetic.CoreLib.ModP.MapPtEmbDef
import Arithmetic.CoreLib.RFiltration.DistAuxEqDist

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
namespace NSAddEq
open MetricCone ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem invFun_ptEmb_eq (y : OnePoint (ZMod p) → M.F) (t : OnePoint (ZMod p)) : invFunPtEmbVariable p y (ptEmb p t) = y t :=
  congrArg y (Function.leftInverse_invFun (ptEmb p).injective t)

theorem sum_mem_mapPt_eq_sum_ptEmb (g : OnePoint K → ℝ) : ∑ v ∈ mapPtEmbDef p K, g v = ∑ t, g (ptEmb p t) := Finset.sum_map ..

theorem sum_eq_infty_add (g : OnePoint (ZMod p) → ℝ) : ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a :=
  Fintype.sum_option g

theorem sum_onePoint_zMod_eq (c : ℝ) : ∑ _ : OnePoint (ZMod p), c = (p + 1) * c := by
  rw [sum_eq_infty_add, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

theorem sum4 (g : OnePoint (ZMod p) → ZMod p → ℝ) :
    ∑ a, ∑ b, (g OnePoint.infty b + ∑ s : ZMod p, g s (a + s * b)) = p * ∑ j, ∑ a, g j a := by
  have shift : ∀ s b : ZMod p, ∑ a, g s (a + s * b) = ∑ a, g s a := fun s b =>
    Equiv.sum_comp (Equiv.addRight (s * b)) (g s)
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_comm (f := fun a (s : ZMod p) => g s (a + s * _)), shift,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, sum_eq_infty_add, mul_add]

variable [Infinite K]

theorem eqPt_mapPt_invFun_average {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IntegralIn (y t) R) (s : OnePoint K) :
    (eqPtPointOfDef (mapPtEmbDef p K) (invFunPtEmbVariable p y) R s).average = ∑ t, (y t).average := by
  have fn225 : ∀ v, (eqPtMatrixSymm (mapPtEmbDef p K) (invFunPtEmbVariable p y) R).z v = invFunPtEmbVariable p y ((mapPtEmbDef p K).equivFin.symm v).1 := fun v =>
    (hy _).fn54
  rw [eqPtPointOfDef, Data2.average_eq_sum_average _ (ne_zero34 s)]
  simp only [fn225]
  rw [(mapPtEmbDef p K).equivFin.symm.sum_comp fun v => (invFunPtEmbVariable p y v.1).average,
    Finset.sum_coe_sort _ fun v => (invFunPtEmbVariable p y v).average, sum_mem_mapPt_eq_sum_ptEmb]
  simp only [invFun_ptEmb_eq]

omit [Infinite K] in
theorem average_eq_pointOf_average (b : Struct21 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : OppositePair M) (s : OnePoint K) :
    (b.fn275 g hg c).average = (b.eq20 (pointOf s)).average := by
  simp only [RFiltration.average_eq_integral_step, Struct21.fn275, Struct21.eq20, AntiAntitoneStep.step_eq_step13, FinSystem.eq_dimOf, SatIsSaturatedNamespace.dimOf_eq4 hg,
    SatIsSaturatedNamespace.dimOf_eq3 _ (ne_zero34 s)]

variable (P : Plane2 p M)

theorem mapPt_average_eq_average (j : OnePoint (ZMod p)) : (P.mapPtInvFunInfty j).average = P.c.z.average + ∑ a, (P.z j a).average :=
  (eqPt_mapPt_invFun_average (fun t => by cases t; exacts [P.c.int, P.int j _]) _).trans (sum_eq_infty_add _)

theorem mapPt_average_eq_infty (a b : ZMod p) :
    (P.mapPtInvFunInftyDefOnePoint a b).average = (P.z OnePoint.infty b).average + ∑ s : ZMod p, (P.z s (a + s * b)).average :=
  (eqPt_mapPt_invFun_average (fun t => by cases t <;> exact P.int _ _) _).trans (sum_eq_infty_add _)

theorem average_eq (j : OnePoint (ZMod p)) : (P.H j).average = P.c.z.average + ∑ a, (P.z j a).average :=
  (average_eq_pointOf_average _ _ _ OnePoint.infty).trans (mapPt_average_eq_average P j)

theorem average_eq_average_add_sum_average (hH : ∀ j, IntegralIn (P.H j) ((p + 1) * P.c.R)) :
    P.fn151.average = P.c.z.average + ∑ j, ∑ a, (P.z j a).average := by
  rw [Plane2.fn151, RFiltration.average_eq_average_add_average, eqPt_mapPt_invFun_average hH, RFiltration.smul_average_eq_mul]
  simp only [average_eq, Finset.sum_add_distrib, sum_onePoint_zMod_eq, NNReal.coe_natCast]
  linear_combination p * P.c.opposite2.average_add_average_eq_zero

theorem sum_mapPt_average_add_sum_mapPt_average : ∑ j, (P.mapPtInvFunInfty j).average + ∑ a, ∑ b, (P.mapPtInvFunInftyDefOnePoint a b).average =
    (p + 1) * (P.c.z.average + ∑ j, ∑ a, (P.z j a).average) := by
  simp only [mapPt_average_eq_average, mapPt_average_eq_infty]
  rw [sum4 fun j a => (P.z j a).average, Finset.sum_add_distrib, sum_onePoint_zMod_eq]
  ring

end NSAddEq
end CoreLib.ModP
