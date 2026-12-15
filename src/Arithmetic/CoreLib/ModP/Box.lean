module

public import Arithmetic.CoreLib.ModP.VecImpCovec
import Arithmetic.CoreLib.ModP.UnitEqUnit
import Arithmetic.CoreLib.RFiltration.InnerEqSubInner
import Arithmetic.CoreLib.RFiltration.AverageEqAverageAddAverage

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity NSAnd

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N P : FinSystem.{0} K}
variable {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N} {c : SysAction (GLfin p) P}
structure GLfinNeZero (a : SysAction (GLfin p) M) (F : Vec p → M.F) (H : Covec p → M.F) : Prop where
  gLfinNeZeroImpUnit : ∀ (g : GLfin p) d, d ≠ 0 → a.unit2 g (F d) = F (g.1 d)
  gLfinImpUnit : ∀ (g : GLfin p) φ, IsFinCovec p φ → a.unit2 g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  zModNeZeroImpSmul : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  zModNeZeroImpSmul2 : ∀ (c : ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean : (F (e p 0)).average = 0
  opposite2 : RFiltration.Opposite (F (e p 0)) (H (coordFn p 0))
  inner_ZeroOneEqZero : inner_ (F (e p 0)) (F (e p 1)) = 0
  inner_ZeroCoordFnOneEq : inner_ (F (e p 0)) (H (coordFn p 1)) = 0
  inner_CoordFnZeroCoordFnOne : inner_ (H (coordFn p 0)) (H (coordFn p 1)) = 0
  zeroAddOneEqZero : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  coordFnZeroAddCoordFnOne : H (coordFn p 0 + coordFn p 1) ⊞₂ H (coordFn p 1) = H (coordFn p 0) ⊞₂ H (coordFn p 1)
def GLfinNeZero.fn279 {F H} (h : GLfinNeZero a F H) : VecImpCovec a := { h with F := F, H := H }
def FintypeSubApp.Pred64 (d : FintypeSubApp a b) (X : VecImpCovec a) : Prop := RFiltration.Opposite (d.unit2 (X.f 0)) (d.unit2 (X.h 0))
def FintypeSubApp.Pred10 (d : FintypeSubApp a b) (X : VecImpCovec a) (Y : VecImpCovec b) : Prop :=
  Y.f 0 = d.unit2 (X.f 0) ∧ Y.h 0 = d.unit2 (X.h 0)
namespace VecImpCovec
variable {X Y Z : VecImpCovec a}
private theorem eq291 (hF : ∀ d, X.F d = Y.F d) (hH : ∀ φ, X.H φ = Y.H φ) : X = Y := by
  cases X
  cases Y
  congr 1
  exacts [funext hF, funext hH]
theorem gLfin_eq_gt_smul (t : ℝ≥0) (X : VecImpCovec a) : GLfinNeZero a (fun d => t • X.F d) fun φ => t • X.H φ where
  gLfinNeZeroImpUnit g d hd := by rw [unit_smul_eq_smul_unit, X.gLfinNeZeroImpUnit g d hd]
  gLfinImpUnit g φ hφ := by rw [unit_smul_eq_smul_unit, X.gLfinImpUnit g φ hφ]
  zModNeZeroImpSmul c d hc := by rw [X.zModNeZeroImpSmul c d hc]
  zModNeZeroImpSmul2 c φ hc := by rw [X.zModNeZeroImpSmul2 c φ hc]
  mean := by rw [RFiltration.smul_average_eq_mul, X.mean, mul_zero]
  opposite2 := X.opposite2.smul t
  inner_ZeroOneEqZero := by rw [inner__smul_eq_inner_, X.inner_ZeroOneEqZero, mul_zero]
  inner_ZeroCoordFnOneEq := by rw [inner__smul_eq_inner_, X.inner_ZeroCoordFnOneEq, mul_zero]
  inner_CoordFnZeroCoordFnOne := by rw [inner__smul_eq_inner_, X.inner_CoordFnZeroCoordFnOne, mul_zero]
  zeroAddOneEqZero := by rw [← smul_eq_smul, ← smul_eq_smul, X.zeroAddOneEqZero]
  coordFnZeroAddCoordFnOne := by rw [← smul_eq_smul, ← smul_eq_smul, X.coordFnZeroAddCoordFnOne]
def smul (t : ℝ≥0) (X : VecImpCovec a) : VecImpCovec a := (gLfin_eq_gt_smul t X).fn279
instance : SMul ℝ≥0 (VecImpCovec a) := ⟨smul⟩
@[simp] theorem smul_eq_smul12 (t : ℝ≥0) (X : VecImpCovec a) (d) : (t • X).F d = t • X.F d := rfl
@[simp] theorem smul_eq_smul19 (t : ℝ≥0) (X : VecImpCovec a) (φ) : (t • X).H φ = t • X.H φ := rfl
theorem gLfin_eq_gt_eq (h : ZeroAndZero X Y) : GLfinNeZero a (fun d => X.F d ⊞₂ Y.F d) fun φ => X.H φ ⊞₂ Y.H φ where
  gLfinNeZeroImpUnit g d hd := by rw [unit_eq_unit8, X.gLfinNeZeroImpUnit g d hd, Y.gLfinNeZeroImpUnit g d hd]
  gLfinImpUnit g φ hφ := by rw [unit_eq_unit8, X.gLfinImpUnit g φ hφ, Y.gLfinImpUnit g φ hφ]
  zModNeZeroImpSmul c d hc := by rw [X.zModNeZeroImpSmul c d hc, Y.zModNeZeroImpSmul c d hc]
  zModNeZeroImpSmul2 c φ hc := by rw [X.zModNeZeroImpSmul2 c φ hc, Y.zModNeZeroImpSmul2 c φ hc]
  mean := by rw [RFiltration.average_eq_average_add_average, X.mean, Y.mean, add_zero]
  opposite2 := Y.opposite2.box X.opposite2 h.1 h.2.1
  inner_ZeroOneEqZero := inner__eq_zero27 X.opposite2 Y.opposite2 h.1 (aux377 X.zeroAnd13 0 1) (aux377 h.symm 0 1) (aux377 h 0 1)
    (aux377 Y.zeroAnd13 0 1) X.inner_ZeroOneEqZero (inner__eq_zero9 h zero_ne_one) (inner__eq_zero9 h.symm zero_ne_one) Y.inner_ZeroOneEqZero
  inner_ZeroCoordFnOneEq := inner__eq_zero27 X.opposite2 Y.opposite2 h.1 (predDef2 X.zeroAnd13 0 1) (predDef2 h.symm 0 1) (predDef2 h 0 1)
    (predDef2 Y.zeroAnd13 0 1) X.inner_ZeroCoordFnOneEq (inner__eq_zero15 h zero_ne_one) (inner__eq_zero15 h.symm zero_ne_one) Y.inner_ZeroCoordFnOneEq
  inner_CoordFnZeroCoordFnOne := inner__eq_zero27 X.opposite2.symm Y.opposite2.symm h.2.1.symm (predDef2 X.zeroAnd13 0 1).symm
    (predDef2 h.symm 0 1).symm (predDef2 h 0 1).symm (predDef2 Y.zeroAnd13 0 1).symm X.inner_CoordFnZeroCoordFnOne
    (inner__eq_zero24 h zero_ne_one) (inner__eq_zero24 h.symm zero_ne_one) Y.inner_CoordFnZeroCoordFnOne
  zeroAddOneEqZero := by
    rw [eq387 h (isFinCovec_coordFn 0) (by simp) (ne_zero12 1) (by simp),
      eq387 h (isFinCovec_coordFn 0) (by simp) (ne_zero12 1) (by simp), X.zeroAddOneEqZero, Y.zeroAddOneEqZero]
  coordFnZeroAddCoordFnOne := by
    rw [eq355 h (u := e p 0) isFinCovec_coordFn_zero_add_coordFn_one (by simp) (isFinCovec_coordFn 1) (by simp),
      eq355 h (u := e p 0) (isFinCovec_coordFn 0) (by simp) (isFinCovec_coordFn 1) (by simp), X.coordFnZeroAddCoordFnOne, Y.coordFnZeroAddCoordFnOne]
def box (X Y : VecImpCovec a) (h : ZeroAndZero X Y) : VecImpCovec a := (gLfin_eq_gt_eq h).fn279
@[simp] theorem box_eq (h : ZeroAndZero X Y) (d) : (X.box Y h).F d = X.F d ⊞₂ Y.F d := rfl
@[simp] theorem box_eq2 (h : ZeroAndZero X Y) (φ) : (X.box Y h).H φ = X.H φ ⊞₂ Y.H φ := rfl
def Eq4 (X Y Z : VecImpCovec a) : Prop := ZeroAndZero X Y ∧ Z.f 0 = X.f 0 ⊞₂ Y.f 0 ∧ Z.h 0 = X.h 0 ⊞₂ Y.h 0
def Le (X Z : VecImpCovec a) : Prop := ∃ Y, Eq4 X Y Z
theorem box3 (h : ZeroAndZero X Y) : Eq4 X Y (X.box Y h) := ⟨h, rfl, rfl⟩
theorem gLfin_comp_eq_gt_linearCombination_eq_gt (X : VecImpCovec a) :
    GLfinNeZero (a.comp (fn119 p)) (fun d => X.H (linearCombinationZModTheorem d))
      fun φ => open Classical in if IsFinCovec p φ then X.F (theoremCovecIsFinCovec φ) else 0 where
  gLfinNeZeroImpUnit g d hd := by rw [SysAction.comp_unit_eq_unit, X.gLfinImpUnit _ _ (isFinCovec_linearCombination hd), ← aux_linearCombination_eq_linearCombination]
  gLfinImpUnit g φ hφ := by
    rw [ite_eq_left hφ, ite_eq_left (hφ.aux49 g), SysAction.comp_unit_eq_unit, X.gLfinNeZeroImpUnit _ _ (theoremCovec_ne_zero hφ), one_theoremCovec_eq_theoremCovec g hφ]
  zModNeZeroImpSmul c d hc := by rw [linearCombination_smul_eq_smul, X.zModNeZeroImpSmul2 c _ hc]
  zModNeZeroImpSmul2 c φ hc := by
    by_cases hφ : IsFinCovec p φ
    · rw [ite_eq_left hφ, ite_eq_left (hφ.smul hc), theoremCovec_smul_eq_smul hc hφ, X.zModNeZeroImpSmul c _ hc]
    · rw [ite_eq_right hφ, ite_eq_right (mt (isFinCovec_smul_iff_isFinCovec hc).1 hφ)]
  mean := by rw [linearCombination_eq_coordFn, X.average_eq (isFinCovec_coordFn 0)]
  opposite2 := by simpa only [linearCombination_eq_coordFn, ite_eq_left (isFinCovec_coordFn _), theoremCovec_coordFn_eq] using X.opposite2.symm
  inner_ZeroOneEqZero := by simpa only [linearCombination_eq_coordFn] using X.inner_CoordFnZeroCoordFnOne
  inner_ZeroCoordFnOneEq := by
    simpa only [linearCombination_eq_coordFn, ite_eq_left (isFinCovec_coordFn _), theoremCovec_coordFn_eq] using inner__eq_zero23 X.zeroAnd13 zero_ne_one
  inner_CoordFnZeroCoordFnOne := by simpa only [ite_eq_left (isFinCovec_coordFn _), theoremCovec_coordFn_eq] using X.inner_ZeroOneEqZero
  zeroAddOneEqZero := by simpa only [linearCombination_zero_add_one, linearCombination_eq_coordFn] using X.coordFnZeroAddCoordFnOne
  coordFnZeroAddCoordFnOne := by
    simpa only [ite_eq_left (isFinCovec_coordFn _), ite_eq_left isFinCovec_coordFn_zero_add_coordFn_one, theoremCovec_coordFn_eq, theoremCovec_coordFn_zero_add] using X.zeroAddOneEqZero
def aux44 (X : VecImpCovec a) : VecImpCovec (a.comp (fn119 p)) := (gLfin_comp_eq_gt_linearCombination_eq_gt X).fn279
theorem eq_linearCombination (X : VecImpCovec a) (d) : X.aux44.F d = X.H (linearCombinationZModTheorem d) := rfl
theorem eq_theoremCovec2 (X : VecImpCovec a) {φ} (h : IsFinCovec p φ) : X.aux44.H φ = X.F (theoremCovecIsFinCovec φ) := ite_eq_left h
@[simp] theorem eq487 (X : VecImpCovec a) (i) : X.aux44.f i = X.h i := by
  rw [f, eq_linearCombination X, linearCombination_eq_coordFn]
@[simp] theorem eq478 (X : VecImpCovec a) (i) : X.aux44.h i = X.f i := by
  rw [h, eq_theoremCovec2 X (isFinCovec_coordFn i), theoremCovec_coordFn_eq]
theorem gLfin_comp_theoremG_eq (X : VecImpCovec a) (ι : ℕ ↪ ℕ) :
    GLfinNeZero (a.comp (theoremGLfinOne p ι)) (fun d => X.F (lmapDomainDefCovec ι d)) fun φ => X.H (fn174 ι φ) := by
  obtain ⟨g, fn94, hφ⟩ := eq550 (p := p) ι
  have f₀ : X.F (lmapDomainDefCovec ι (e p 0)) = a.unit2 g (X.f 0) := by rw [X.gLfinNeZeroImpUnit g _ (ne_zero12 0), fn94 _ (by simp)]
  have f₁ : X.F (lmapDomainDefCovec ι (e p 1)) = a.unit2 g (X.f 1) := by rw [X.gLfinNeZeroImpUnit g _ (ne_zero12 1), fn94 _ (by simp)]
  have f₂ : X.F (lmapDomainDefCovec ι (e p 0 + e p 1)) = a.unit2 g (X.F (e p 0 + e p 1)) := by
    rw [X.gLfinNeZeroImpUnit g _ zero_add_one_ne, fn94 _ (by simp)]
  have h₀ : X.H (fn174 ι (coordFn p 0)) = a.unit2 g (X.h 0) := by rw [X.gLfinImpUnit g _ (isFinCovec_coordFn 0), ← hφ _ (by simp)]
  have h₁ : X.H (fn174 ι (coordFn p 1)) = a.unit2 g (X.h 1) := by rw [X.gLfinImpUnit g _ (isFinCovec_coordFn 1), ← hφ _ (by simp)]
  have h₂ : X.H (fn174 ι (coordFn p 0 + coordFn p 1)) = a.unit2 g (X.H (coordFn p 0 + coordFn p 1)) := by
    rw [X.gLfinImpUnit g _ isFinCovec_coordFn_zero_add_coordFn_one, ← hφ _ (by simp)]
  exact {
    gLfinNeZeroImpUnit g d hd := by
      rw [SysAction.comp_unit_eq_unit, X.gLfinNeZeroImpUnit _ _ ((map_ne_zero_iff _ (injective4 ι)).2 hd), theoremG_one_lmapDomain_eq]
    gLfinImpUnit g φ hφ := by rw [SysAction.comp_unit_eq_unit, X.gLfinImpUnit _ _ (hφ.fn174 ι), ← aux_theoremG_eq_aux]
    zModNeZeroImpSmul c d hc := by rw [LinearMap.map_smul, X.zModNeZeroImpSmul c _ hc]
    zModNeZeroImpSmul2 c φ hc := by rw [smul_eq_smul27, X.zModNeZeroImpSmul2 c _ hc]
    mean := by rw [lmapDomain_eq, X.average_eq_zero_eq (ne_zero12 _)]
    opposite2 := by rw [f₀, h₀]; exact (opposite10 _ _).2 X.opposite2
    inner_ZeroOneEqZero := by rw [f₀, f₁]; exact (inner__eq_inner_15 _ _ _ _).trans X.inner_ZeroOneEqZero
    inner_ZeroCoordFnOneEq := by rw [f₀, h₁]; exact (inner__eq_inner_15 _ _ _ _).trans X.inner_ZeroCoordFnOneEq
    inner_CoordFnZeroCoordFnOne := by rw [h₀, h₁]; exact (inner__eq_inner_15 _ _ _ _).trans X.inner_CoordFnZeroCoordFnOne
    zeroAddOneEqZero := by rw [f₀, f₁, f₂, ← unit_eq_unit8, ← unit_eq_unit8, X.zeroAddOneEqZero]
    coordFnZeroAddCoordFnOne := by rw [h₀, h₁, h₂, ← unit_eq_unit8, ← unit_eq_unit8, X.coordFnZeroAddCoordFnOne] }
def eq52 (X : VecImpCovec a) (ι : ℕ ↪ ℕ) : VecImpCovec (a.comp (theoremGLfinOne p ι)) := (gLfin_comp_theoremG_eq X ι).fn279
@[simp] theorem eq436 (X : VecImpCovec a) (ι i) : (X.eq52 ι).f i = X.f (ι i) := congrArg X.F (lmapDomain_eq ι i)
@[simp] theorem eq459 (X : VecImpCovec a) (ι i) : (X.eq52 ι).h i = X.h (ι i) := congrArg X.H (coordFn_eq_coordFn ι i)
theorem gLfin_eq_gt_unit_eq_gt_unit (d : FintypeSubApp a b) (h : d.Pred64 X) :
    GLfinNeZero b (fun v => d.unit2 (X.F v)) fun φ => d.unit2 (X.H φ) := by
  have kf := aux377 X.zeroAnd13 0 1
  have x2 := predDef2 X.zeroAnd13 0 1
  have s₀ := isFinCovec_coordFn (p := p) 0
  have s₁ := isFinCovec_coordFn (p := p) 1
  have s₂ := isFinCovec_coordFn_zero_add_coordFn_one (p := p)
  exact {
    gLfinNeZeroImpUnit g v fn94 := by rw [← d.unit_eq_unit16, X.gLfinNeZeroImpUnit g v fn94]
    gLfinImpUnit g φ hφ := by rw [← d.unit_eq_unit16, X.gLfinImpUnit g φ hφ]
    zModNeZeroImpSmul c v hc := by rw [X.zModNeZeroImpSmul c v hc]
    zModNeZeroImpSmul2 c φ hc := by rw [X.zModNeZeroImpSmul2 c φ hc]
    mean := (unit_average_eq_average4 _ _).trans X.mean
    opposite2 := h
    inner_ZeroOneEqZero := (inner__eq_inner_ _ _).trans ((pred_unit_and_inner_ _ h kf).2.1.trans ((inner__eq_inner_ _ _).trans X.inner_ZeroOneEqZero))
    inner_ZeroCoordFnOneEq := (inner__eq_inner_ _ _).trans ((pred_unit_and_inner_ _ h x2).2.1.trans ((inner__eq_inner_ _ _).trans X.inner_ZeroCoordFnOneEq))
    inner_CoordFnZeroCoordFnOne := (inner__eq_inner_ _ _).trans ((pred_unit_and_inner_ _ h x2).2.2.trans ((inner__eq_inner_ _ _).trans X.inner_CoordFnZeroCoordFnOne))
    zeroAddOneEqZero := by
      have k : RFiltration.Pred64 (X.F (e p 0 + e p 1)) (X.h 0) (X.f 1) :=
        X.zeroAnd13.pred44 s₀ (by simp) (ne_zero12 1) (.inl (by simp))
      rw [eq70, ← unit_eq_unit15 d h s₀ (by simp) k, eq70, X.zeroAddOneEqZero, eq70,
        unit_eq_unit15 d h s₀ (by simp) kf, eq70]
    coordFnZeroAddCoordFnOne := by
      have k : RFiltration.Pred64 (X.f 0) (X.H (coordFn p 0 + coordFn p 1)) (X.h 1) :=
        X.zeroAnd13.pred35 s₂ (by simp) s₁ (.inl (by simp))
      rw [eq70, ← unit_eq_unit7 d h s₂ (by simp) k, eq70, X.coordFnZeroAddCoordFnOne, eq70,
        unit_eq_unit7 d h s₀ (by simp) x2, eq70] }
def map (X : VecImpCovec a) (d : FintypeSubApp a b) (h : d.Pred64 X) : VecImpCovec b := (gLfin_eq_gt_unit_eq_gt_unit d h).fn279
theorem pred91 (i : HomTov747052DimOf a b) (X : VecImpCovec a) : i.eq54.Pred64 X := (opposite10 _ _).2 X.opposite2
def fn266 (X : VecImpCovec a) (i : HomTov747052DimOf a b) : VecImpCovec b := X.map i.eq54 (pred91 i X)
@[simp] theorem eq_unit6 (X : VecImpCovec a) (i : HomTov747052DimOf a b) (v) : (X.fn266 i).F v = i.unit2 (X.F v) := rfl
@[simp] theorem eq_unit7 (X : VecImpCovec a) (i : HomTov747052DimOf a b) (φ) : (X.fn266 i).H φ = i.unit2 (X.H φ) := rfl
theorem pred_map2 (d : FintypeSubApp a b) (h : d.Pred64 X) : d.Pred10 X (X.map d h) := ⟨rfl, rfl⟩
theorem pred79 (i : HomTov747052DimOf a b) (X : VecImpCovec a) : i.eq54.Pred10 X (X.fn266 i) := ⟨rfl, rfl⟩
theorem smul_eq_smul37 (i : HomTov747052DimOf a b) (t : ℝ≥0) (X : VecImpCovec a) : (t • X).fn266 i = t • X.fn266 i :=
  eq291 (fun _ => smul_eq_smul42 i.hom (i.dimOf Unit) t _) fun _ => smul_eq_smul42 i.hom (i.dimOf Unit) t _
theorem eq_aux2 (i : HomTov747052DimOf a b) (X : VecImpCovec a) : X.aux44.fn266 (i.eq52 (fn119 p)) = (X.fn266 i).aux44 :=
  eq291 (fun _ => rfl) fun φ => by
    classical
    exact (apply_ite i.unit2 (IsFinCovec p φ) _ _).trans (if_congr Iff.rfl rfl (zero_eq_zero29 i.hom (i.dimOf Unit)))
theorem smul_aux_eq_smul (t : ℝ≥0) (X : VecImpCovec a) : (t • X).aux44 = t • X.aux44 :=
  eq291 (fun _ => rfl) fun φ => by
    classical
    exact ((apply_ite (t • · : M.F → M.F) (IsFinCovec p φ) _ _).trans (if_congr Iff.rfl rfl (MetricCone.smul_zero_eq_zero t))).symm
theorem smul_eq_smul32 (t : ℝ≥0) (X : VecImpCovec a) (ι) : (t • X).eq52 ι = t • X.eq52 ι := rfl

theorem ZeroAndZero.smul (h : ZeroAndZero X Y) (s t : ℝ≥0) : ZeroAndZero (s • X) (t • Y) :=
  have k : ∀ {z}, Y.PredDefEqv 0 z → (t • Y).PredDefEqv 0 (s • z) := fun hz => Y.opposite2.pred_smul7 (Y.opposite2.pred_smul6 hz s) t
  ⟨k h.1, k h.2.1, k h.2.2.1, k h.2.2.2⟩
private theorem Eq4.eqv2 (h : Eq4 X Y Z) : Eqv Z (X.box Y h.1) := h.2
private theorem Eq4.eq448 (h : Eq4 X Y Z) (i) : Z.f i = X.f i ⊞₂ Y.f i := h.eqv2.F (ne_zero12 i)
private theorem Eq4.eq406 (h : Eq4 X Y Z) (i) : Z.h i = X.h i ⊞₂ Y.h i := h.eqv2.H (isFinCovec_coordFn i)
private theorem Eq4.eq_and_eq11 (h : Eq4 X Y Z) (i) : Y.f i = Z.f i ⊞₂ X.h i ∧ Y.h i = Z.h i ⊞₂ X.f i := by
  rw [h.eq448, h.eq406, eq70 (X.f i), eq70 (X.h i), (opposite9 X i).eq528 (aux377 h.1.symm i i),
    (opposite9 X i).symm.eq528 (predDef2 h.1.symm i i).symm]
  exact ⟨rfl, rfl⟩
theorem Eq4.zeroAnd11 {W} (h : Eq4 X Y Z) (hX : ZeroAndZero X W) (hY : ZeroAndZero Y W) : ZeroAndZero Z W := by
  rw [ZeroAndZero, h.eq448, h.eq406, h.eq448, h.eq406]
  exact ⟨W.opposite2.pred83 hX.1 hY.1, W.opposite2.pred83 hX.2.1 hY.2.1, W.opposite2.pred83 hX.2.2.1 hY.2.2.1,
    W.opposite2.pred83 hX.2.2.2 hY.2.2.2⟩
theorem Eq4.zeroAnd14 {W} (h : Eq4 X Y Z) (hX : ZeroAndZero X W) (eqGt5 : ZeroAndZero Z W) : ZeroAndZero Y W := by
  rw [ZeroAndZero, (h.eq_and_eq11 0).1, (h.eq_and_eq11 0).2, (h.eq_and_eq11 1).1, (h.eq_and_eq11 1).2]
  exact ⟨W.opposite2.pred83 eqGt5.1 hX.2.1, W.opposite2.pred83 eqGt5.2.1 hX.1, W.opposite2.pred83 eqGt5.2.2.1 hX.2.2.2,
    W.opposite2.pred83 eqGt5.2.2.2 hX.2.2.1⟩
theorem Eq4.symm (h : Eq4 X Y Z) : Eq4 Y X Z :=
  ⟨h.1.symm, h.2.1.trans (eq70 _ _), h.2.2.trans (eq70 _ _)⟩
theorem Eq4.F (h : Eq4 X Y Z) {d} (hd : d ≠ 0) : Z.F d = X.F d ⊞₂ Y.F d := h.eqv2.F hd
theorem Eq4.H (h : Eq4 X Y Z) {φ} (hφ : IsFinCovec p φ) : Z.H φ = X.H φ ⊞₂ Y.H φ := h.eqv2.H hφ
theorem Eq4.fn203 (h : Eq4 X Y Z) (s) : Z.fn203 s = X.fn203 s ⊞₂ Y.fn203 s := by
  rw [VecImpCovec.fn203, h.F (absInfty_ne_zero2 s), h.H (isFinCovec_absInfty s),
    eq394 h.1 (absInfty_ne_zero2 s) (isFinCovec_absInfty s) (absInfty_eq_zero_iff_eq.2 rfl), smul_eq_smul]
  rfl
theorem Eq4.eq63 {W} (h : Eq4 X Y Z) (hX : ZeroAndZero X W) (hY : ZeroAndZero Y W) :
    eq63 Z W = eq63 X W + eq63 Y W := by
  rw [VecImpCovec.eq63, h.2.1, inner__eq_inner_, W.opposite2.inner__eq_inner__add_inner_2 hX.1 hY.1, inner__eq_inner_ (W.f 0), inner__eq_inner_ (W.f 0)]
theorem Eq4.aux251 (h : Eq4 X Y Z) : Y.f 0 = Z.f 0 ⊞₂ X.h 0 ∧ Y.h 0 = Z.h 0 ⊞₂ X.f 0 := h.eq_and_eq11 0
theorem Eq4.smul (h : Eq4 X Y Z) (t : ℝ≥0) : Eq4 (t • X) (t • Y) (t • Z) :=
  ⟨h.1.smul t t, (congrArg (t • ·) h.2.1).trans (smul_eq_smul _ _ _), (congrArg (t • ·) h.2.2).trans (smul_eq_smul _ _ _)⟩
theorem smul_add_smul (X : VecImpCovec a) (s t : ℝ≥0) : Eq4 (s • X) (t • X) ((s + t) • X) :=
  ⟨X.zeroAnd13.smul s t, (smul_eq_add_smul5 _ _ _).symm, (smul_eq_add_smul5 _ _ _).symm⟩
theorem smul_eq_smul29 (t : ℝ≥0) (X : VecImpCovec a) (s) : (t • X).fn203 s = t • X.fn203 s := by
  rw [fn203, fn203, smul_eq_smul12, smul_eq_smul19, ← smul_eq_smul, ← mul_smul, ← mul_smul, mul_comm]
theorem smul_eq_mul_smul (s t : ℝ≥0) (X : VecImpCovec a) : s • t • X = (s * t) • X :=
  eq291 (fun _ => (mul_smul s t _).symm) fun _ => (mul_smul s t _).symm
theorem one_ge_zero_smul (X : VecImpCovec a) : (1 : ℝ≥0) • X = X :=
  eq291 (fun _ => _root_.one_smul ℝ≥0 _) fun _ => _root_.one_smul ℝ≥0 _
theorem Le.zeroAnd11 (h : Le X Y) : ZeroAndZero X Y :=
  have ⟨_, hs⟩ := h
  (hs.zeroAnd11 X.zeroAnd13 hs.1.symm).symm
theorem Le.aux37 (X : VecImpCovec a) : Le X X :=
  ⟨(0 : ℝ≥0) • X, by simpa only [add_zero, one_ge_zero_smul] using smul_add_smul X 1 0⟩
theorem Le.trans (h : Le X Y) (h' : Le Y Z) (hc : ZeroAndZero X Z) : Le X Z := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨E, hE⟩ := h'
  have hXE : ZeroAndZero X E := (hE.zeroAnd14 (Le.zeroAnd11 ⟨D, hD⟩).symm hc.symm).symm
  have hDE : ZeroAndZero D E := hD.zeroAnd14 hXE hE.1
  refine ⟨D.box E hDE, ((box3 hDE).zeroAnd11 hD.1.symm hXE.symm).symm, ?_, ?_⟩
  · rw [hE.2.1, hD.2.1, E.opposite2.eq463 hXE.1 hDE.1]
    rfl
  · rw [hE.2.2, hD.2.2, E.opposite2.symm.eq463 hXE.2.1.symm hDE.2.1.symm]
    rfl
theorem Le.smul (h : Le X Y) (t : ℝ≥0) : Le (t • X) (t • Y) := h.elim fun D hD => ⟨t • D, hD.smul t⟩
theorem Le.congr {X' Y'} (h : Le X Y) (hX : Eqv X X') (hY : Eqv Y Y') : Le X' Y' :=
  h.imp fun _ hD => ⟨hD.1.congr hX ⟨rfl, rfl⟩, by rw [← hY.1, ← hX.1, hD.2.1], by rw [← hY.2, ← hX.2, hD.2.2]⟩
theorem smul12 (X : VecImpCovec a) {s t : ℝ≥0} (h : s ≤ t) : Le (s • X) (t • X) :=
  ⟨(t - s) • X, by simpa only [add_tsub_cancel_of_le h] using smul_add_smul X s (t - s)⟩
theorem ZeroAndZero.aux44 (h : ZeroAndZero X Y) : ZeroAndZero X.aux44 Y.aux44 := by
  simp only [ZeroAndZero, PredDefEqv, eq487, eq478]
  exact ⟨h.2.1.symm, h.1.symm, h.2.2.2.symm, h.2.2.1.symm⟩
theorem ZeroAndZero.eq52 (h : ZeroAndZero X Y) (ι) : ZeroAndZero (X.eq52 ι) (Y.eq52 ι) := by
  simp only [ZeroAndZero, PredDefEqv, eq436, eq459]
  exact ⟨aux377 h _ _, predDef2 h _ _, aux377 h _ _, predDef2 h _ _⟩
theorem Le.aux44 (h : Le X Y) : Le X.aux44 Y.aux44 :=
  h.elim fun D hD => ⟨D.aux44, hD.1.aux44, by simpa only [eq487] using hD.2.2, by simpa only [eq478] using hD.2.1⟩
private theorem zeroAnd_iff_zeroAnd (i : HomTov747052DimOf a b) : ZeroAndZero (X.fn266 i) (Y.fn266 i) ↔ ZeroAndZero X Y :=
  have k : ∀ {z}, (Y.fn266 i).PredDefEqv 0 (i.unit2 z) ↔ Y.PredDefEqv 0 z := pred82 i.hom (i.dimOf Unit)
  and_congr k (and_congr k (and_congr k k))
theorem Le.fn266 (h : Le X Y) (i : HomTov747052DimOf a b) : Le (X.fn266 i) (Y.fn266 i) :=
  h.elim fun D hD => ⟨D.fn266 i, (zeroAnd_iff_zeroAnd i).2 hD.1,
    (congrArg i.unit2 hD.2.1).trans (eq551 i.hom (i.dimOf Unit) _ _),
    (congrArg i.unit2 hD.2.2).trans (eq551 i.hom (i.dimOf Unit) _ _)⟩
theorem zeroAnd_iff_zeroAnd2 (i : HomTov747052DimOf a b) : ZeroAndZero (X.fn266 i) (Y.fn266 i) ↔ ZeroAndZero X Y := zeroAnd_iff_zeroAnd i
theorem eq_unit5 (i : HomTov747052DimOf a b) (X : VecImpCovec a) (s) : (X.fn266 i).fn203 s = i.unit2 (X.fn203 s) :=
  ((smul_eq_smul42 i.hom (i.dimOf Unit) _ _).trans (congrArg _ (eq551 i.hom (i.dimOf Unit) _ _))).symm
theorem eq_smul6 : ∃ (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)),
    ∀ {M : FinSystem.{0} K} {a : SysAction (GLfin p) M} (X : VecImpCovec a) s, X.aux44.fn203 s = X.fn203 (γ • s) := by
  refine ⟨NSAnd.aux27 p, fun X s => ?_⟩
  obtain ⟨⟨c, hc, fieldMulEq⟩, c', hc', ec'⟩ := exists_zMod_ne_zero s
  rw [fn203, fn203, eq_linearCombination, eq_theoremCovec2 X (isFinCovec_absInfty s), fieldMulEq, ec', theoremCovec_linearCombination_eq (smul_ne_zero hc' (absInfty_ne_zero2 _)),
    X.zModNeZeroImpSmul c' _ hc', X.zModNeZeroImpSmul2 c _ hc, eq70]
private theorem gLfin_eq_gt_limUnder (X : ℕ → VecImpCovec a) {x x' : M.F} (hx : Tendsto (fun n => (X n).f 0) atTop (𝓝 x))
    (hx' : Tendsto (fun n => (X n).h 0) atTop (𝓝 x')) :
    GLfinNeZero a (fun v => limUnder atTop fun n => (X n).F v) fun φ => limUnder atTop fun n => (X n).H φ := by
  have h6 : ∀ {v}, v ≠ 0 → Tendsto (fun n => (X n).F v) atTop (𝓝 (limUnder atTop fun n => (X n).F v)) :=
    fun fn94 => tendsto_nhds_limUnder ((eq_of_exists_tendsto hx fn94).imp fun _ h => h.1)
  have mulAddMulMulPowAdd : ∀ {φ}, IsFinCovec p φ → Tendsto (fun n => (X n).H φ) atTop (𝓝 (limUnder atTop fun n => (X n).H φ)) :=
    fun hφ => tendsto_nhds_limUnder ((eq_of_exists_tendsto2 hx' hφ).imp fun _ h => h.1)
  have f₀ := h6 (ne_zero12 0)
  have f₁ := h6 (ne_zero12 1)
  have h₀ := mulAddMulMulPowAdd (isFinCovec_coordFn 0)
  have h₁ := mulAddMulMulPowAdd (isFinCovec_coordFn 1)
  exact {
    gLfinNeZeroImpUnit g v fn94 := by
      have := ((continuous_unit a g).tendsto _).comp (h6 fn94)
      simp only [Function.comp_def, VecImpCovec.gLfinNeZeroImpUnit _ g v fn94] at this
      exact this.limUnder_eq.symm
    gLfinImpUnit g φ hφ := by
      have := ((continuous_unit a g).tendsto _).comp (mulAddMulMulPowAdd hφ)
      simp only [Function.comp_def, VecImpCovec.gLfinImpUnit _ g φ hφ] at this
      exact this.limUnder_eq.symm
    zModNeZeroImpSmul c v hc := by simp only [VecImpCovec.zModNeZeroImpSmul _ c v hc]
    zModNeZeroImpSmul2 c φ hc := by simp only [VecImpCovec.zModNeZeroImpSmul2 _ c φ hc]
    mean := by
      rw [← RFiltration.inner__indic_top_eq_average]
      exact inner__eq_zero tendsto_const_nhds f₀ fun n => (RFiltration.inner__indic_top_eq_average _).trans (X n).mean
    opposite2 := tendsto_nhds_unique (tendsto_eq_gt_atTop6 f₀ h₀) (tendsto_const_nhds.congr fun n => Eq.symm (X n).opposite2)
    inner_ZeroOneEqZero := inner__eq_zero f₀ f₁ fun n => (X n).inner_ZeroOneEqZero
    inner_ZeroCoordFnOneEq := inner__eq_zero f₀ h₁ fun n => (X n).inner_ZeroCoordFnOneEq
    inner_CoordFnZeroCoordFnOne := inner__eq_zero h₀ h₁ fun n => (X n).inner_CoordFnZeroCoordFnOne
    zeroAddOneEqZero := tendsto_nhds_unique (tendsto_eq_gt_atTop6 (h6 zero_add_one_ne) f₁)
      ((tendsto_eq_gt_atTop6 f₀ f₁).congr fun n => (X n).zeroAddOneEqZero.symm)
    coordFnZeroAddCoordFnOne := tendsto_nhds_unique (tendsto_eq_gt_atTop6 (mulAddMulMulPowAdd isFinCovec_coordFn_zero_add_coordFn_one) h₁)
      ((tendsto_eq_gt_atTop6 h₀ h₁).congr fun n => (X n).coordFnZeroAddCoordFnOne.symm) }
theorem aux363 (X : ℕ → VecImpCovec a) (hc : ∀ m n, ZeroAndZero (X m) (X n)) (h : CauchySeq fun n => (X n).f 0) :
    ∃ Y : VecImpCovec a, Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝 (Y.h 0)) ∧
      ∀ W, (∀ n, ZeroAndZero (X n) W) → ZeroAndZero Y W := by
  have h' : CauchySeq fun n => (X n).h 0 := by
    simpa only [Metric.cauchySeq_iff, dist_zero_eq_dist_zero (hc _ _)] using h
  have hf := h.tendsto_limUnder
  have hh := h'.tendsto_limUnder
  exact ⟨(gLfin_eq_gt_limUnder X hf hh).fn279, hf, hh, fun W hW => zeroAnd6 hf hh hW⟩
theorem Le.aux332 {X Y : ℕ → VecImpCovec a} {X' Y' : VecImpCovec a} (h : ∀ n, Le (X n) (Y n))
    (h6 : ∀ m n, ZeroAndZero (X m) (X n)) (hXY : ∀ m n, ZeroAndZero (X m) (Y n)) (h8 : ∀ m n, ZeroAndZero (Y m) (Y n))
    (hX : Tendsto (fun n => (X n).f 0) atTop (𝓝 (X'.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝 (X'.h 0)))
    (hY : Tendsto (fun n => (Y n).f 0) atTop (𝓝 (Y'.f 0)) ∧ Tendsto (fun n => (Y n).h 0) atTop (𝓝 (Y'.h 0))) :
    Le X' Y' := by
  choose D hD using h
  have hDX : ∀ m n, ZeroAndZero (D m) (X n) := fun m n => (hD m).zeroAnd14 (h6 m n) (hXY n m).symm
  have h9 : ∀ m n, ZeroAndZero (D m) (Y n) := fun m n => (hD m).zeroAnd14 (hXY m n) (h8 m n)
  have h10 : ∀ m n, ZeroAndZero (D m) (D n) := fun m n => (hD m).zeroAnd14 (hDX n m).symm (h9 n m).symm
  have conv : Tendsto (fun n => (D n).f 0) atTop (𝓝 (Y'.f 0 ⊞₂ X'.h 0)) :=
    (tendsto_eq_gt_atTop6 hY.1 hX.2).congr fun n => (hD n).aux251.1.symm
  obtain ⟨D', hf, hh, hW⟩ := aux363 D h10 conv.cauchySeq
  exact ⟨D', (hW X' fun n => (zeroAnd6 hX.1 hX.2 fun m => (hDX n m).symm).symm).symm,
    tendsto_nhds_unique hY.1 ((tendsto_eq_gt_atTop6 hX.1 hf).congr fun n => (hD n).2.1.symm),
    tendsto_nhds_unique hY.2 ((tendsto_eq_gt_atTop6 hX.2 hh).congr fun n => (hD n).2.2.symm)⟩
theorem eq_theoremCovec (Q : Zero2 a) (Q' : Zero2 (a.comp (fn119 p))) (h : RFiltration.Opposite (Q.F (e p 0)) (Q'.F (e p 0)))
    (h' : inner_ (Q.F (e p 0)) (Q'.F (e p 1)) = 0) :
    ∃ X : VecImpCovec a, (∀ v, X.F v = Q.F v) ∧ ∀ φ, IsFinCovec p φ → X.H φ = Q'.F (theoremCovecIsFinCovec φ) := by
  classical
  have hm : GLfinNeZero a Q.F fun φ => if IsFinCovec p φ then Q'.F (theoremCovecIsFinCovec φ) else 0 := {
    gLfinNeZeroImpUnit := Q.gLfinNeZeroImpUnit
    gLfinImpUnit g φ hφ := by
      rw [ite_eq_left hφ, ite_eq_left (hφ.aux49 g), ← one_theoremCovec_eq_theoremCovec g hφ, ← Q'.gLfinNeZeroImpUnit _ _ (theoremCovec_ne_zero hφ),
        SysAction.comp_unit_eq_unit, eq557]
    zModNeZeroImpSmul := Q.zModNeZeroImpSmul
    zModNeZeroImpSmul2 c φ hc := by
      by_cases hφ : IsFinCovec p φ
      · rw [ite_eq_left hφ, ite_eq_left (hφ.smul hc), theoremCovec_smul_eq_smul hc hφ, Q'.zModNeZeroImpSmul c _ hc]
      · rw [ite_eq_right hφ, ite_eq_right (mt (isFinCovec_smul_iff_isFinCovec hc).1 hφ)]
    mean := Q.mean
    opposite2 := by simpa only [ite_eq_left (isFinCovec_coordFn _), theoremCovec_coordFn_eq] using h
    inner_ZeroOneEqZero := Q.inner_ZeroOneEqZero
    inner_ZeroCoordFnOneEq := by simpa only [ite_eq_left (isFinCovec_coordFn _), theoremCovec_coordFn_eq] using h'
    inner_CoordFnZeroCoordFnOne := by simpa only [ite_eq_left (isFinCovec_coordFn _), theoremCovec_coordFn_eq] using Q'.inner_ZeroOneEqZero
    zeroAddOneEqZero := Q.zeroAddOneEqZero
    coordFnZeroAddCoordFnOne := by
      simpa only [ite_eq_left (isFinCovec_coordFn _), ite_eq_left isFinCovec_coordFn_zero_add_coordFn_one, theoremCovec_coordFn_eq, theoremCovec_coordFn_zero_add]
        using Q'.zeroAddOneEqZero }
  exact ⟨hm.fn279, fun _ => rfl, fun φ hφ => ite_eq_left hφ⟩
end VecImpCovec
namespace FintypeSubApp.Pred10
open VecImpCovec
variable {d : FintypeSubApp a b} {X Y Z : VecImpCovec a} {X' Y' Z' : VecImpCovec b}
theorem pred5 (h : d.Pred10 X X') : d.Pred64 X := by rw [FintypeSubApp.Pred64, ← h.1, ← h.2]; exact X'.opposite2
theorem F (h : d.Pred10 X X') {v} (fn94 : v ≠ 0) : X'.F v = d.unit2 (X.F v) :=
  Eqv.F (Y := X.map d h.pred5) h fn94
theorem H (h : d.Pred10 X X') {φ} (hφ : IsFinCovec p φ) : X'.H φ = d.unit2 (X.H φ) :=
  Eqv.H (Y := X.map d h.pred5) h hφ
theorem fn203 (h : d.Pred10 X X') (s) : X'.fn203 s = d.unit2 (X.fn203 s) := by
  obtain ⟨i, hi⟩ := coordFn_ne_zero (absInfty_ne_zero2 s)
  have k := X.zeroAnd13.pred35 (isFinCovec_coordFn i) hi (isFinCovec_absInfty s) (.inl (absInfty_eq_zero_iff_eq.2 rfl))
  rw [VecImpCovec.fn203, h.F (absInfty_ne_zero2 s), h.H (isFinCovec_absInfty s), eq70,
    ← unit_eq_unit15 d h.pred5 (isFinCovec_coordFn i) hi k, eq70]
  exact (unit_smul_eq_smul3 d.toFintypeSubImp _ _).symm
theorem trans {d' : FintypeSubApp b c} {X'' : VecImpCovec c} (h : d.Pred10 X X') (h' : d'.Pred10 X' X'') :
    (d.trans d').Pred10 X X'' := ⟨by rw [h'.1, h.1]; rfl, by rw [h'.2, h.2]; rfl⟩
theorem congr (h : d.Pred10 X X') (hX : Eqv X Y) (hY : Eqv X' Y') : d.Pred10 Y Y' :=
  ⟨by rw [← hX.1, ← hY.1, h.1], by rw [← hX.2, ← hY.2, h.2]⟩
theorem zeroAnd11 (h : d.Pred10 X X') (h' : d.Pred10 Y Y') (hc : ZeroAndZero X Y) :
    ZeroAndZero X' Y' ∧ eq63 X' Y' = eq63 X Y := by
  have k : ∀ {z}, Y.PredDefEqv 0 z → _ := fun hz => pred_unit_and_inner_ d.toFintypeSubImp h'.pred5 hz
  have f₁ : X'.f 1 = d.unit2 (X.f 1) := h.F (ne_zero12 1)
  have h₁ : X'.h 1 = d.unit2 (X.h 1) := h.H (isFinCovec_coordFn 1)
  rw [ZeroAndZero, PredDefEqv, PredDefEqv, PredDefEqv, PredDefEqv, eq63, h.1, h.2, h'.1, h'.2, f₁, h₁]
  exact ⟨⟨(k hc.1).1, (k hc.2.1).1, (k hc.2.2.1).1, (k hc.2.2.2).1⟩, (k hc.1).2.1⟩
theorem smul (h : d.Pred10 X X') (t : ℝ≥0) : d.Pred10 (t • X) (t • X') :=
  ⟨(congrArg (t • ·) h.1).trans (unit_smul_eq_smul3 d.toFintypeSubImp t _).symm,
    (congrArg (t • ·) h.2).trans (unit_smul_eq_smul3 d.toFintypeSubImp t _).symm⟩
theorem aux16 (h : d.Pred10 X X') (h' : d.Pred10 Y Y') (hs : Eq4 X Y Z) (hs' : Eq4 X' Y' Z') :
    d.Pred10 Z Z' :=
  ⟨by rw [hs'.2.1, hs.2.1, h.1, h'.1, unit_eq_unit15 d h'.pred5 (isFinCovec_coordFn 0) (coordFn_ne_zero2 0) hs.1.1],
    by rw [hs'.2.2, hs.2.2, h.2, h'.2, unit_eq_unit7 d h'.pred5 (isFinCovec_coordFn 0) (coordFn_ne_zero2 0) hs.1.2.1]⟩
theorem aux251 (h : d.Pred10 X X') (h' : d.Pred10 Z Z') (hs : Eq4 X Y Z) (hs' : Eq4 X' Y' Z') :
    d.Pred10 Y Y' :=
  have hc : ZeroAndZero Z X := (Le.zeroAnd11 ⟨Y, hs⟩).symm
  ⟨by rw [hs'.aux251.1, hs.aux251.1, h.2, h'.1, unit_eq_unit7 d h.pred5 (isFinCovec_coordFn 0) (coordFn_ne_zero2 0) hc.1],
    by rw [hs'.aux251.2, hs.aux251.2, h.1, h'.2, unit_eq_unit15 d h.pred5 (isFinCovec_coordFn 0) (coordFn_ne_zero2 0) hc.2.1]⟩
theorem aux44 (h : d.Pred10 X X') : (d.eq52 (fn119 p)).Pred10 X.aux44 X'.aux44 :=
  ⟨by simpa using h.2, by simpa using h.1⟩
theorem eq52 (h : d.Pred10 X X') (ι) : (d.eq52 (theoremGLfinOne p ι)).Pred10 (X.eq52 ι) (X'.eq52 ι) :=
  ⟨by simpa using h.F (ne_zero12 _), by simpa using h.H (isFinCovec_coordFn _)⟩
end FintypeSubApp.Pred10
def Zero2.Def4 (Q : Zero2 a) (G : VecImpCovec a) : Prop := G.PredDefEqv 0 (Q.F (e p 0)) ∧ G.PredDefEqv 0 (Q.F (e p 1))
def Zero2.Pred62 (Q : Zero2 a) : Prop :=
  ∀ ξ : M.F, (∀ᶠ n in atTop, a.unit2 (theoremAtSwapTheorem p 0 n) ξ = ξ) → inner_ (Q.F (e p 0)) ξ ≤ 0
theorem VecImpCovec.zeroAnd10 {X G : VecImpCovec a} {Q : Zero2 a} {Q' : Zero2 (a.comp (fn119 p))}
    (h : ∀ i, X.f i = Q.F (e p i)) (h' : ∀ i, X.h i = Q'.F (e p i)) (hQ : Q.Def4 G) (hQ' : Q'.Def4 G.aux44) :
    X.ZeroAndZero G := by
  simp only [Zero2.Def4, VecImpCovec.PredDefEqv, VecImpCovec.eq487, VecImpCovec.eq478] at hQ'
  rw [VecImpCovec.ZeroAndZero, h, h, h', h']
  exact ⟨hQ.1, hQ'.1.symm, hQ.2, hQ'.2.symm⟩

end CoreLib.ModP
