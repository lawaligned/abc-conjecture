module

public import Arithmetic.CoreLib.ModP.PredLmapDomainSuccSuccAndOfPredDefZero
import Arithmetic.CoreLib.ModP.InnerUnitEqInner

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSEqEq
open MetricCone Convexity

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {a₂ : SysAction (GLfin p) N}
open VecImpCovec NSAnd3

theorem coordFn_theoremG_succSucc_theoremAt {n : ℕ} (hn : n ≠ 1) (s : OnePoint (ZMod p)) :
    coordFn p 2 ((theoremGLfinOne p succSucc_injectiveTheorem (theoremAtSwapTheorem p 0 n)).1 (absInftyEqGtOne s)) = 0 := by
  have h₀ : (theoremGLfinOne p succSucc_injectiveTheorem (theoremAtSwapTheorem p 0 n)).1 (e p 0) = e p 0 := theoremG_one_eq succSucc_injectiveTheorem _ zero_not_mem_range_succSucc
  have h₁ : (theoremGLfinOne p succSucc_injectiveTheorem (theoremAtSwapTheorem p 0 n)).1 (e p 1) = e p (n + 1) := by
    have := theoremG_one_lmapDomain_eq succSucc_injectiveTheorem (theoremAtSwapTheorem p 0 n) (e p 0)
    simpa using this
  have h₂ : coordFn p 2 (e p (n + 1)) = 0 := by
    rw [coordFn_eq_one_zero, ite_eq_right (by omega)]
  induction s using OnePoint.rec with
  | infty => exact (congrArg _ h₁).trans h₂
  | coe s => simp [absInftyEqGtOne, h₀, h₁, h₂]

theorem coordFn_eq_zero_and {v : Vec p} (fn94 : v ≠ 0) (h : coordFn p 2 v = 0) :
    ∃ j, coordFn p 2 (e p j) = 0 ∧ linearCombinationZModTheorem v (e p j) ≠ 0 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 fn94
  refine ⟨j, ?_, ?_⟩
  · rw [coordFn_eq_one_zero, ite_eq_right]
    rintro rfl
    exact hj h
  · rwa [linearCombination_eq_linearCombination, linearCombination_eq_coordFn]

theorem inner__indic_eq_zero (X : VecImpCovec a) {A : M.Sub Unit}
    (hA : ∀ v ψ, coordFn p 2 v = 0 → IsFinCovec p ψ → ψ v ≠ 0 → RFiltration.Pred37 (X.F v) (X.H ψ) A) {v : Vec p}
    (fn94 : v ≠ 0) (h : coordFn p 2 v = 0) : inner_ (RFiltration.indic A) (X.F v) = 0 ∧ inner_ (RFiltration.indic A) (X.H (linearCombinationZModTheorem v)) = 0 := by
  obtain ⟨ψ, hψ, h₁⟩ := eq88 fn94
  obtain ⟨j, hj, h₂⟩ := coordFn_eq_zero_and fn94 h
  exact ⟨(X.inner__indic_eq_zero_and_inner__indic (.inr (isFinCovec_coordFn 2)) hA h hψ (h₁ ▸ one_ne_zero)).1,
    (X.inner__indic_eq_zero_and_inner__indic (.inr (isFinCovec_coordFn 2)) hA hj (isFinCovec_linearCombination fn94) h₂).2⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : VecImpCovec a₂} (Φ : Imp2 X 0)
variable {i : HomTov747052DimOf a a₂} (hΦ : Φ.And3 i) {z : M.F} (h₀ : inner_ (i.unit2 z) (X.h 0) = 0)
  (hz : ∀ v ≠ 0, coordFn p 2 v = 0 → inner_ (i.unit2 z) (X.F v) = 0)
include hΦ h₀ hz
theorem zero_le_inner__unit3 {n : ℕ} (hn : n ≠ 1) : 0 ≤ inner_ (i.unit2 z) (Φ.H (e p n)) := by
  set g := theoremGLfinOne p succSucc_injectiveTheorem (theoremAtSwapTheorem p 0 n) with hg
  have back : a₂.unit2 g (i.unit2 (a.unit2 g⁻¹ z)) = i.unit2 z := by
    rw [← i.unit_eq_unit16, ← SysAction.unit_mul_eq_unit, mul_inv_cancel, SysAction.unit_one_eq]
  have move : ∀ x, inner_ x (i.unit2 (a.unit2 g⁻¹ z)) = inner_ (i.unit2 z) (a₂.unit2 g x) := fun x => by
    rw [← inner__unit_eq_inner_6 a₂ g, back, inner__eq_inner_]
  have h := hΦ.1 (a.unit2 g⁻¹ z) (((opposite9 X 0).eq_pred_iff _).2 ?_)
  · rw [move, Φ.gLfinImpUnit _ _ (ne_zero12 0), theoremAt_one_eq_swap, Equiv.swap_apply_left, Finset.sum_eq_zero] at h
    · simpa using h
    · intro s _
      rw [move, X.gLfinNeZeroImpUnit _ _ (absInfty_ne_zero2 s)]
      exact hz _ (by simpa using absInfty_ne_zero2 s) (coordFn_theoremG_succSucc_theoremAt hn s)
  · rw [inner__eq_inner_, move, inner__eq_inner_ _ (X.h 0), move, unit_theoremG_succSucc_zero4, unit_theoremG_succSucc_zero3, h₀, hz _ (ne_zero12 0) (by simp), add_zero]
theorem zero_le_inner__unit : 0 ≤ inner_ (i.unit2 z) Φ.zero5 := by
  have hb : 0 ≤ inner_ Φ.b (i.unit2 z) := Φ.aux65.le_inner_4 <| by
    filter_upwards [eventually_ne_atTop 1] with n hn
    exact (zero_le_inner__unit3 Φ hΦ h₀ hz hn).trans_eq (inner__eq_inner_ _ _)
  refine le_trans ?_ (inner__add_inner__inner_ _ _ _)
  rwa [inner__smul_eq_mul_inner_2, h₀, mul_zero, add_zero, inner__eq_inner_]

end CoreLib.ModP.NSEqEq
