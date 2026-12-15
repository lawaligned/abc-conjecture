module

public import Arithmetic.CoreLib.ModP.Eqv2
import Arithmetic.CoreLib.ModP.InnerUnitEqInner
import Arithmetic.CoreLib.RFiltration.InnerIndicStepEqInnerIndicStep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSEqEq
open MetricCone Convexity

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N}
open VecImpCovec NSAnd3

theorem zero_le_inner_3 {L : Type*} [ValLattice L] {x y : RFiltration L} (hx : x.average = 0)
    (h : ∀ t, 0 ≤ inner_ (RFiltration.indic (y.step t)) x) : 0 ≤ inner_ y x := by
  rw [RFiltration.inner__eq_inner__indic_step_sub]
  exact integral_nonneg fun t => by simpa only [hx, ite_self, sub_zero, Pi.zero_apply] using h t

theorem eq_unit4 (Q : Zero2 a) (i : HomTov747052DimOf a b) : ∃ Q' : Zero2 b, ∀ v, Q'.F v = i.unit2 (Q.F v) :=
  ⟨{ F v := i.unit2 (Q.F v)
     gLfinNeZeroImpUnit g d hd := by rw [← i.unit_eq_unit16, Q.gLfinNeZeroImpUnit g d hd]
     zModNeZeroImpSmul c d hc := by rw [Q.zModNeZeroImpSmul c d hc]
     mean := (average_eq_average4 _ _ _).trans Q.mean
     inner_ZeroOneEqZero := (inner__eq_inner_15 _ _ _ _).trans Q.inner_ZeroOneEqZero
     zeroAddOneEqZero := by simp only [HomTov747052DimOf.unit2, ← eq551, Q.zeroAddOneEqZero] }, fun _ => rfl⟩

theorem one_zero_eq_and3 {v : Vec p} {ψ : Covec p} (fn94 : coordFn p 1 v = 0) (hψ : IsFinCovec p ψ) (h : ψ v = 1) :
    ∃ g : GLfin p, g.1 (e p 0) = v ∧ aux49 g (coordFn p 0) = ψ ∧ aux49 g (coordFn p 1) = coordFn p 1 := by
  obtain ⟨g, hg⟩ := GLfin.eq339 ![v, e p 1 - ψ (e p 1) • v] ![ψ, coordFn p 1]
    (by simp [Fin.forall_fin_two, hψ, isFinCovec_coordFn]) (by simp [Fin.forall_fin_two, h, fn94])
  exact ⟨g, (hg 0).1, (hg 0).2, (hg 1).2⟩

theorem pred65 (X : VecImpCovec a) {z : M.F} (hz : ∀ g, aux49 g (coordFn p 1) = coordFn p 1 → a.unit2 g z = z)
    (h : X.PredDefEqv 0 z) {v ψ} (fn94 : coordFn p 1 v = 0) (hψ : IsFinCovec p ψ) (h' : ψ v ≠ 0) :
    RFiltration.Pred64 (X.F v) (X.H ψ) z := by
  obtain ⟨g, h₀, h₁, h₂⟩ := one_zero_eq_and3 (v := (ψ v)⁻¹ • v) (by simp [fn94]) hψ (by simp [h'])
  have := pred_unit3 a g h
  rwa [hz g h₂, X.gLfinNeZeroImpUnit g _ (ne_zero12 0), X.gLfinImpUnit g _ (isFinCovec_coordFn 0), h₀, X.zModNeZeroImpSmul _ _ (inv_ne_zero h'),
    show coordFn p 0 ∘ₗ _ = ψ from h₁] at this

theorem comp_unit_one_eq (Q : Zero2 a) (g : GLfin p) (hg : aux49 g (coordFn p 1) = coordFn p 1) :
    (a.comp (fn119 p)).unit2 g (Q.F (e p 1)) = Q.F (e p 1) := by
  rw [SysAction.comp_unit_eq_unit, Q.gLfinNeZeroImpUnit _ _ (ne_zero12 1), ← theoremCovec_coordFn_eq, one_theoremCovec_eq_theoremCovec g (isFinCovec_coordFn 1), hg]

end CoreLib.ModP.NSEqEq
