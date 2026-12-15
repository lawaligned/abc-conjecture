module

public import Arithmetic.CoreLib.ModP.PredLmapDomainSuccSuccAndOfPredDefZero
public import Arithmetic.CoreLib.ModP.UnitTheoremAtZeroOneEqGtZeroGe
import Arithmetic.CoreLib.ModP.OneZeroEqAbsInfty
import Arithmetic.CoreLib.ModP.SumOnePointZModEqAddOneMul
import Arithmetic.CoreLib.ModP.InnerUnitEqInner

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSStruct10
open MetricCone Convexity
open ProjLine
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N}
open VecImpCovec NSInvEqAnd NSAnd3

section Sec123
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X G : VecImpCovec a}
theorem oppositeAnd_zero_one (X : VecImpCovec a) : OppositeAndModP (X.f 0) (X.h 0) (X.f 1) (X.h 1) :=
  ⟨X.opposite2, opposite9 X 1, predDef_zero3 X 1, predDef_zero2 X 1⟩
theorem predDef_zero_and_predDef (h : ZeroAndZero G X) (i : ℕ) : X.PredDefEqv 0 (G.f i) ∧ X.PredDefEqv 0 (G.h i) := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨h.pred44 (isFinCovec_coordFn 0) (by simp) (ne_zero12 i) (.inl (by simp [hi.symm])), h.predDef3 X hi⟩
theorem predDef_zero_and_predDef_zero (h : ZeroAndZero G X) : X.PredDefEqv 0 G.V ∧ X.PredDefEqv 0 G.V' :=
  ⟨X.opposite2.pred83 h.1 h.2.2.1, X.opposite2.pred83 h.2.1 h.2.2.2⟩
theorem sub_one_le_sub (G : VecImpCovec a) (y : M.F) :
    sub5 (G.f 1) (G.h 1) y ≤ sub5 (G.f 0) (G.h 0) y + sub5 G.V G.V' y := by
  rw [one_eq_zero8, one_eq_zero7, sub5, sub5, sub5]
  linarith [inner__add_inner__inner_ y (G.h 0) G.V, inner__add_inner__inner_ y (G.f 0) G.V']
theorem unit_eq_and_unit_eq {d : FintypeSubApp a b} {X' : VecImpCovec b} (h : d.Pred10 X X') :
    d.unit2 X.V = X'.V ∧ d.unit2 X.V' = X'.V' := by
  have f (i) : d.toFintypeSubImp.unit2 (X.f i) = X'.f i := (h.F (ne_zero12 i)).symm
  have g (i) : d.toFintypeSubImp.unit2 (X.h i) = X'.h i := (h.H (isFinCovec_coordFn i)).symm
  constructor
  · rw [V, V, FintypeSubApp.unit2, unit_eq_unit14 _ (by rw [f, f, X.inner_ZeroOneEqZero, X'.inner_ZeroOneEqZero]), f, f]
  · rw [V', V', FintypeSubApp.unit2, unit_eq_unit14 _ (by rw [g, g, X.inner_CoordFnZeroCoordFnOne, X'.inner_CoordFnZeroCoordFnOne]), g, g]
end Sec123

theorem pred_mapPt (X : VecImpCovec a) (t : OnePoint K) : RFiltration.Pred64 X.V X.V' ((mapPtEmbEq X.fn203).eq20 t) := by
  rw [mapPt_eq_zero_mapPt, zero_eq_frobLimit]
  exact pred_frobLimit2 p _ _ t X.opposite7 (aux310 fun s => by
    rw [invFun_ptEmb_eq]; exact (X.zeroAnd13.pred_and_pred_absInfty s).1)

variable {X G : VecImpCovec a} {ε : ℝ} {Φ : Imp2 X ε}
theorem pred38 {η η' : ℝ} {Z : M.F} (h : Φ.Pred63 η Z) (le : η ≤ η') : Φ.Pred63 η' Z := fun eqGt5 =>
  (sub_le_sub_left (mul_le_mul_of_nonneg_right le (zero_le_nrm Z)) _).trans (h eqGt5)
theorem pred40 {η η' : ℝ} (h : Φ.Pred η) (le : η ≤ η') : Φ.Pred η' := fun N φ hφ n n' hn hk =>
  (sub_le_sub_left (mul_le_mul_of_nonneg_right le (zero_le_nrm n)) _).trans (h N φ hφ n n' hn hk)
theorem nrm_le_nrm_fieldEq (Φ : Imp2 X ε) : nrm Φ.H₀ ≤ nrm X.fieldEqGt + ε := by linarith [(abs_le.1 Φ.norm).2]
theorem nrm_le_nrm (Φ : Imp2 X ε) : nrm Φ.b ≤ nrm Φ.H₀ := Φ.aux65.nrm_le_nrm_zero
theorem nrm_zero_le_nrm_fieldEq_add_one (Φ : Imp2 X ε) : nrm Φ.zero5 ≤ nrm X.fieldEqGt + ε + (p + 1) / 2 * nrm (X.f 0) := by
  have h := dist_dist2 Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0) 0 0
  rw [zero_eq, ← nrm, ← nrm, ← nrm, nrm_smul_eq_mul_nrm, X.opposite2.nrm_eq_nrm] at h
  push_cast at h
  rw [Imp2.zero5]
  linarith [nrm_le_nrm Φ, nrm_le_nrm_fieldEq Φ]

section Pos
variable (hΦ : ∀ Z, Φ.Pred63 0 Z)
include hΦ
theorem sub_le_zero {n n' : M.F} (hn : RFiltration.Opposite n n') (h : X.PredDefEqv 0 n ∧ X.PredDefEqv 0 n')
    (star : ∀ s, RFiltration.Pred64 n n' (X.F (absInftyEqGtOne s))) : sub5 n n' Φ.H₀ ≤ 0 := by
  have sum : ∑ s, inner_ (X.F (absInftyEqGtOne s)) n + ∑ s, inner_ (X.F (absInftyEqGtOne s)) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => (hn.eq_pred_iff _).1 (star s)
  rw [sub5]
  linarith [hΦ n h.1, hΦ n' h.2]
theorem sub_le_zero4 (hc : ZeroAndZero X G) : sub5 (G.f 2) (G.h 2) Φ.H₀ ≤ 0 :=
  sub_le_zero hΦ (opposite9 G 2) (predDef_zero_and_predDef hc.symm 2) fun s =>
    hc.pred44 (isFinCovec_coordFn 2) (by simp) (absInfty_ne_zero2 s) (.inl (by cases s <;> simp [absInftyEqGtOne]))
theorem sub_le_zero5 (hc : ZeroAndZero X G) : sub5 G.V G.V' Φ.H₀ ≤ 0 :=
  sub_le_zero hΦ G.opposite7 (predDef_zero_and_predDef_zero hc.symm) fun s => (hc.pred_and_pred_absInfty s).2.1
end Pos

theorem predDef_zero_unit_theoremAt {Ψ : Imp2 X.aux44 ε} (hΨ : ∀ Z, Ψ.Pred63 0 Z) (hc : ZeroAndZero X G) :
    G.PredDefEqv 0 (a.unit2 (theoremAtSwapTheorem p 0 1) Ψ.zero5) := by
  have h := pred_unit3 a (theoremAtSwapTheorem p 0 1) (Ψ.predDef_add_one_and hc.aux44 (sub_le_zero4 hΨ hc.aux44) 0).2
  rw [eq487, eq478, unit_theoremAt_eq2, unit_theoremAt_eq, zero_add, Equiv.swap_apply_right] at h
  exact h.symm

end CoreLib.ModP.NSStruct10
