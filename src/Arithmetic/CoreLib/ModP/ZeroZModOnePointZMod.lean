module

public import Arithmetic.CoreLib.ModP.NrmEqNrm
public import Arithmetic.CoreLib.MetricCone.Lemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSNeImpNe
open MetricCone Convexity VecImpCovec
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} K} {a : SysAction (GLfin p) M} {X Y Z : VecImpCovec a}

theorem zero_zMod_onePoint_zMod : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
theorem zero_ne_one' : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ (1 : ZMod p) := OnePoint.coe_injective.ne zero_ne_one
theorem infty_ne_one_zMod : OnePoint.infty ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := OnePoint.infty_ne_coe _
theorem absInfty_zero_zMod_onePoint_zMod_eq_zero : absInftyEqGtOne ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by
  change e p 0 + (0 : ZMod p) • e p 1 = _
  rw [_root_.zero_smul, add_zero]
theorem absInfty_one_zMod_onePoint : absInftyEqGtOne ((1 : ZMod p) : OnePoint (ZMod p)) = e p 0 + e p 1 := by
  change e p 0 + (1 : ZMod p) • e p 1 = _
  rw [_root_.one_smul]
theorem absInfty_one_zMod_onePoint_zMod_eq_coordFn : absInftyEqGtCoordFn ((1 : ZMod p) : OnePoint (ZMod p)) = coordFn p 0 - coordFn p 1 := by
  change (1 : ZMod p) • coordFn p 0 - coordFn p 1 = _
  rw [_root_.one_smul]
theorem absInfty_zero_zMod_onePoint (X : VecImpCovec a) : X.H (absInftyEqGtCoordFn ((0 : ZMod p) : OnePoint (ZMod p))) = X.h 1 := by
  change X.H ((0 : ZMod p) • coordFn p 0 - coordFn p 1) = _
  rw [_root_.zero_smul, zero_sub, ← neg_one_smul (ZMod p), X.zModNeZeroImpSmul2 _ _ (neg_ne_zero.2 one_ne_zero)]

theorem unit_eq_and_unit_eq_and_unit {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') : ∃ g : GLfin p, ∀ X : VecImpCovec a,
      a.unit2 g (X.fn203 s) = X.fn203 s' ∧ a.unit2 g (X.fn203 t) = X.fn203 t' ∧ a.unit2 g (X.fn203 u) = X.fn203 u' := by
  obtain ⟨g, -, π, hs, ht, hu, -, -, h⟩ := GLfin.eq_and_eq_and_eq_and_eq h₁ h₂ h₃ h₁' h₂' h₃'
  have move : ∀ (X : VecImpCovec a) c, a.unit2 g (X.fn203 c) = X.fn203 (π c) := fun X c => by
    obtain ⟨⟨r, hr, e⟩, r', hr', e'⟩ := h c
    rw [unit_eq_one_div, e, e', X.zModNeZeroImpSmul r _ hr, X.zModNeZeroImpSmul2 r' _ hr', fn203]
  exact ⟨g, fun X => by simp only [move, hs, ht, hu, and_self]⟩
theorem unit_eq_unit8 (g : GLfin p) (x y : M.F) : a.unit2 g (x ⊞₂ y) = a.unit2 g x ⊞₂ a.unit2 g y := eq551 _ _ x y
theorem inner__unit_eq_inner_3 (g : GLfin p) (x y : M.F) : inner_ (a.unit2 g x) (a.unit2 g y) = inner_ x y := inner__eq_inner_15 _ _ x y

theorem inner__eq_sub_div (h : ZeroAndZero X Y) {s t} (hst : s ≠ t) : inner_ (X.fn203 s) (Y.fn203 t) = -eq63 X Y / 2 := by
  classical
  rw [h.inner__eq_div_sub, ite_eq_right hst]
theorem struct58 (h : ZeroAndZero X Y) {s t} (hst : s ≠ t) : Struct39 (Y.fn203 s) (Y.fn203 t) (X.fn203 s) :=
  (Y.opposite13 hst).pred_iff_struct.1 (h.pred_pred hst).1
theorem struct60 (h : ZeroAndZero X Y) {s t} (hst : s ≠ t) : Struct39 (Y.fn203 s) (Y.fn203 t) (X.fn203 t) :=
  (Y.opposite13 hst).pred_iff_struct.1 (h.pred_pred hst).2
theorem eq561 (h : ZeroAndZero Z X) {s t} (hst : s ≠ t) : Z.fn203 s ⊞₂ X.fn203 t ⊞₂ X.fn203 s = Z.fn203 s :=
  Struct39.aux340 (X.opposite13 hst.symm) (struct58 h hst).symm
theorem inner__eq_sub_div3 (h : ZeroAndZero Z X) {s t} (hst : s ≠ t) :
    inner_ (Z.fn203 s ⊞₂ X.fn203 t) (X.fn203 s) = (eq63 Z X - eq63 X X) / 2 := by
  rw [inner__eq_inner_, Struct39.inner__add_inner__inner_ (X.opposite13 hst.symm) (struct58 h hst).symm (struct58 X.zeroAnd13 hst).symm,
    inner__eq_sub_div X.zeroAnd13 hst, inner__eq_inner_, h.inner__eq_div2]
  ring

def NeImpNe (Z X : VecImpCovec a) : Prop := ∀ s t u, s ≠ t → s ≠ u → Z.fn203 s ⊞₂ X.fn203 t = Z.fn203 s ⊞₂ X.fn203 u

theorem eq565 (h : ZeroAndZero Z X) {s t u} (hst : s ≠ t) (h6 : s ≠ u)
    (hN : -inner_ (X.fn203 u) (Z.fn203 s ⊞₂ X.fn203 t) ≤ (eq63 Z X - eq63 X X) / 2) :
    Z.fn203 s ⊞₂ X.fn203 t = Z.fn203 s ⊞₂ X.fn203 u := by
  have opposite2 := X.opposite13 h6
  refine opposite2.aux340 ((opposite2.eq_pred_iff _).2 (le_antisymm (opposite2.inner__inner__le _) ?_))
    (opposite2.pred83 (h.pred_pred h6).1 opposite2.pred81) ?_
  · rw [inner__eq_sub_div3 h hst, inner__eq_inner_]
    linarith
  · rw [eq561 h hst, eq561 h h6]

theorem NeImpNe.aux44 (h : NeImpNe Z X) : NeImpNe Z.aux44 X.aux44 := by
  obtain ⟨γ, hγ⟩ := eq_smul6 (K := K) (p := p)
  intro s t u hst h6
  simp only [hγ]
  exact h _ _ _ ((MulAction.injective γ).ne hst) ((MulAction.injective γ).ne h6)

end CoreLib.ModP.NSNeImpNe
