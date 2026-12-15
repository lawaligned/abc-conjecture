module

public import Arithmetic.CoreLib.ModP.VecImpCovec
public import Arithmetic.CoreLib.ModP.CoordFnNeZero
import Arithmetic.CoreLib.MetricCone.Lemmas
import Arithmetic.CoreLib.RFiltration.InnerEqSubInner
import Arithmetic.CoreLib.RFiltration.DistAuxEqDist

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace CoreLib.ModP.NSAnd
open MetricCone VecImpCovec
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FinSystem.{0} K}
variable {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N} {X Y : VecImpCovec a}

theorem unit_smul_eq_smul_unit {G : Type} [Group G] (a : SysAction G M) (g : G) (t : ℝ≥0) (x : M.F) :
    a.unit2 g (t • x) = t • a.unit2 g x := smul_eq_smul42 _ _ t x
theorem unit_eq_unit8 {G : Type} [Group G] (a : SysAction G M) (g : G) (x y : M.F) :
    a.unit2 g (x ⊞₂ y) = a.unit2 g x ⊞₂ a.unit2 g y := eq551 _ _ x y
theorem continuous_unit {G : Type} [Group G] (a : SysAction G M) (g : G) : Continuous (a.unit2 g) :=
  (isometry5 _ _).continuous

theorem and16 {v : Vec p} {φ : Covec p} (hφ : IsFinCovec p φ) (h : φ v ≠ 0) :
    ∃ g : GLfin p, ∀ X : VecImpCovec a, X.F v = a.unit2 g (X.f 0) ∧ X.H φ = a.unit2 g (X.h 0) := by
  obtain ⟨g, fn94, hg⟩ := eq_and hφ h
  refine ⟨g, fun X => ⟨by rw [X.gLfinNeZeroImpUnit g _ (ne_zero12 0), fn94], ?_⟩⟩
  rw [X.gLfinImpUnit g _ (isFinCovec_coordFn 0), ← X.zModNeZeroImpSmul2 _ φ (inv_ne_zero h), ← hg]

theorem coordFn_ne_zero2 (i : ℕ) : coordFn p i (e p i) ≠ 0 := by simp
theorem opposite9 (X : VecImpCovec a) (i : ℕ) : RFiltration.Opposite (X.f i) (X.h i) := X.aux482 (isFinCovec_coordFn i) (coordFn_ne_zero2 i)
theorem aux377 (h : ZeroAndZero X Y) (i j : ℕ) : Y.PredDefEqv i (X.f j) :=
  h.pred44 (isFinCovec_coordFn i) (coordFn_ne_zero2 i) (ne_zero12 j) <|
    (eq_or_ne i j).elim (fun e => .inr ⟨1, by simp [e]⟩) fun e => .inl (by simp [e])
theorem predDef2 (h : ZeroAndZero X Y) (i j : ℕ) : Y.PredDefEqv i (X.h j) :=
  h.pred35 (isFinCovec_coordFn i) (coordFn_ne_zero2 i) (isFinCovec_coordFn j) <|
    (eq_or_ne j i).elim (fun e => .inr ⟨1, by simp [e]⟩) fun e => .inl (by simp [e])
theorem inner__eq_zero15 (h : ZeroAndZero X Y) {i j : ℕ} (hij : i ≠ j) : inner_ (X.f i) (Y.h j) = 0 := by
  rw [h.inner__eq_sub (isFinCovec_coordFn j) (ne_zero12 i), ite_eq_left (by simp [hij.symm])]
theorem inner__eq_zero23 (h : ZeroAndZero X Y) {i j : ℕ} (hij : i ≠ j) : inner_ (X.h i) (Y.f j) = 0 := by
  rw [inner__eq_inner_, inner__eq_zero15 h.symm hij.symm]
theorem inner__eq_zero9 (h : ZeroAndZero X Y) {i j : ℕ} (hij : i ≠ j) : inner_ (X.f i) (Y.f j) = 0 := by
  have := (opposite9 Y j).inner__eq_sub_inner_ (aux377 h j i)
  rw [inner__eq_zero15 h hij] at this
  exact neg_eq_zero.1 this.symm
theorem inner__eq_zero24 (h : ZeroAndZero X Y) {i j : ℕ} (hij : i ≠ j) : inner_ (X.h i) (Y.h j) = 0 := by
  rw [(opposite9 Y j).inner__eq_sub_inner_ (predDef2 h j i), inner__eq_zero23 h hij, neg_zero]

section Two
variable {L : Type*} [ValLattice L] {n n' m m' x y : RFiltration L} (hn : RFiltration.Opposite n n') (hm : RFiltration.Opposite m m')
  (eqElimEqGtEq : RFiltration.Pred64 m m' n) (p3 : RFiltration.Pred64 n n' x) (ny : RFiltration.Pred64 n n' y) (p4 : RFiltration.Pred64 m m' x)
  (my : RFiltration.Pred64 m m' y)
include hn hm eqElimEqGtEq p3 ny p4 my
theorem eq545 : (n ⊞₂ m) ⊞₂ (x ⊞₂ y) = (n ⊞₂ x) ⊞₂ (m ⊞₂ y) := by
  rw [eq70 n x, eq70 m y, eq70 (n ⊞₂ m),
    Struct39.eq368 hn hm (hn.aux19 p3) (hn.aux19 ny) (hm.aux19 p4) (hm.aux19 my) (hm.aux19 eqElimEqGtEq)]
theorem inner__eq_zero27 (h₁ : inner_ n x = 0) (h₂ : inner_ n y = 0) (h₃ : inner_ m x = 0) (h₄ : inner_ m y = 0) :
    inner_ (n ⊞₂ m) (x ⊞₂ y) = 0 := by
  rw [inner__eq_inner_, hm.inner__add_inner__inner_ eqElimEqGtEq (hm.pred83 p4 my), inner__eq_inner_ _ n, inner__eq_inner_ _ m, hn.inner__eq_inner__add_inner_2 p3 ny,
    hm.inner__eq_inner__add_inner_2 p4 my, h₁, h₂, h₃, h₄]
  simp
end Two

theorem eq387 (h : ZeroAndZero X Y) {u v : Vec p} {φ : Covec p} (hφ : IsFinCovec p φ) (hu : φ u ≠ 0) (fn94 : v ≠ 0)
    (h₀ : φ v = 0) : (X.F u ⊞₂ Y.F u) ⊞₂ (X.F v ⊞₂ Y.F v) = (X.F u ⊞₂ X.F v) ⊞₂ (Y.F u ⊞₂ Y.F v) :=
  eq545 (X.aux482 hφ hu) (Y.aux482 hφ hu)
    (h.pred44 hφ hu (fun e => hu (by simp [e])) (.inr ⟨1, (one_smul _ _).symm⟩))
    (X.zeroAnd13.pred44 hφ hu fn94 (.inl h₀)) (h.symm.pred44 hφ hu fn94 (.inl h₀)) (h.pred44 hφ hu fn94 (.inl h₀))
    (Y.zeroAnd13.pred44 hφ hu fn94 (.inl h₀))
theorem eq355 (h : ZeroAndZero X Y) {u : Vec p} {φ ψ : Covec p} (hφ : IsFinCovec p φ) (hu : φ u ≠ 0)
    (hψ : IsFinCovec p ψ) (h₀ : ψ u = 0) :
    (X.H φ ⊞₂ Y.H φ) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.H φ ⊞₂ X.H ψ) ⊞₂ (Y.H φ ⊞₂ Y.H ψ) :=
  eq545 (X.aux482 hφ hu).symm (Y.aux482 hφ hu).symm
    (h.pred35 hφ hu hφ (.inr ⟨1, (one_smul _ _).symm⟩)).symm
    (X.zeroAnd13.pred35 hφ hu hψ (.inl h₀)).symm (h.symm.pred35 hφ hu hψ (.inl h₀)).symm
    (h.pred35 hφ hu hψ (.inl h₀)).symm (Y.zeroAnd13.pred35 hφ hu hψ (.inl h₀)).symm
theorem eq394 (h : ZeroAndZero X Y) {u : Vec p} {ψ : Covec p} (hu : u ≠ 0) (hψ : IsFinCovec p ψ) (h₀ : ψ u = 0) :
    (X.F u ⊞₂ Y.F u) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.F u ⊞₂ X.H ψ) ⊞₂ (Y.F u ⊞₂ Y.H ψ) := by
  obtain ⟨i, hi⟩ := coordFn_ne_zero hu
  have hφ := isFinCovec_coordFn (p := p) i
  exact eq545 (X.aux482 hφ hi) (Y.aux482 hφ hi) (h.pred44 hφ hi hu (.inr ⟨1, (one_smul _ _).symm⟩))
    (X.zeroAnd13.pred35 hφ hi hψ (.inl h₀)) (h.symm.pred35 hφ hi hψ (.inl h₀)) (h.pred35 hφ hi hψ (.inl h₀))
    (Y.zeroAnd13.pred35 hφ hi hψ (.inl h₀))

theorem dist_zero_eq_dist_zero (h : ZeroAndZero X Y) : dist (X.h 0) (Y.h 0) = dist (X.f 0) (Y.f 0) :=
  X.opposite2.dist_eq_dist10 Y.opposite2 (predDef2 h 0 0) (aux377 h.symm 0 0)

section FintypeSubImp
variable (d : FintypeSubApp a b) (hX : RFiltration.Opposite (d.unit2 (X.f 0)) (d.unit2 (X.h 0)))
include hX
theorem opposite_unit3 {v : Vec p} {φ : Covec p} (hφ : IsFinCovec p φ) (h : φ v ≠ 0) :
    RFiltration.Opposite (d.unit2 (X.F v)) (d.unit2 (X.H φ)) := by
  obtain ⟨g, hg⟩ := and16 (a := a) hφ h
  rw [(hg X).1, (hg X).2, d.unit_eq_unit16, d.unit_eq_unit16]
  exact (opposite10 _ _).2 hX
theorem unit_eq_unit15 {v : Vec p} {φ : Covec p} (hφ : IsFinCovec p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : RFiltration.Pred64 (X.F v) (X.H φ) z) : d.unit2 (z ⊞₂ X.F v) = d.unit2 z ⊞₂ d.unit2 (X.F v) :=
  unit_eq_unit14 d.toFintypeSubImp (pred_unit_and_inner_ d.toFintypeSubImp (opposite_unit3 d hX hφ h) hz).2.1.le
theorem unit_eq_unit7 {v : Vec p} {φ : Covec p} (hφ : IsFinCovec p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : RFiltration.Pred64 (X.F v) (X.H φ) z) : d.unit2 (z ⊞₂ X.H φ) = d.unit2 z ⊞₂ d.unit2 (X.H φ) :=
  unit_eq_unit14 d.toFintypeSubImp (pred_unit_and_inner_ d.toFintypeSubImp (opposite_unit3 d hX hφ h) hz).2.2.le
end FintypeSubImp

section ZeroEq
variable {S : ℕ → VecImpCovec a}
theorem eq_of_exists_tendsto {x : M.F} (h : Tendsto (fun n => (S n).f 0) atTop (𝓝 x)) {v : Vec p} (fn94 : v ≠ 0) :
    ∃ y, Tendsto (fun n => (S n).F v) atTop (𝓝 y) ∧ ∀ X : VecImpCovec a, X.f 0 = x → X.F v = y := by
  obtain ⟨i, hi⟩ := coordFn_ne_zero fn94
  obtain ⟨g, hg⟩ := and16 (a := a) (isFinCovec_coordFn i) hi
  refine ⟨a.unit2 g x, ?_, fun X e => by rw [(hg X).1, e]⟩
  simpa only [(hg _).1, Function.comp_def] using ((continuous_unit a g).tendsto x).comp h
theorem eq_of_exists_tendsto2 {x : M.F} (h : Tendsto (fun n => (S n).h 0) atTop (𝓝 x)) {φ : Covec p} (hφ : IsFinCovec p φ) :
    ∃ y, Tendsto (fun n => (S n).H φ) atTop (𝓝 y) ∧ ∀ X : VecImpCovec a, X.h 0 = x → X.H φ = y := by
  obtain ⟨v, fn94⟩ := ne_zero40 hφ
  obtain ⟨g, hg⟩ := and16 (a := a) hφ fn94
  refine ⟨a.unit2 g x, ?_, fun X e => by rw [(hg X).2, e]⟩
  simpa only [(hg _).2, Function.comp_def] using ((continuous_unit a g).tendsto x).comp h
theorem zeroAnd6 (hf : Tendsto (fun n => (S n).f 0) atTop (𝓝 (X.f 0)))
    (hh : Tendsto (fun n => (S n).h 0) atTop (𝓝 (X.h 0))) (h : ∀ n, ZeroAndZero (S n) Y) : ZeroAndZero X Y := by
  obtain ⟨y, hy, h6⟩ := eq_of_exists_tendsto hf (ne_zero12 1)
  obtain ⟨z, hz, h8⟩ := eq_of_exists_tendsto2 hh (isFinCovec_coordFn 1)
  rw [← h6 X rfl] at hy
  rw [← h8 X rfl] at hz
  have cl := Y.opposite2.isClosedConvex_abs_pred.closed
  exact ⟨cl.mem_of_tendsto hf (.of_forall fun n => (h n).1), cl.mem_of_tendsto hh (.of_forall fun n => (h n).2.1),
    cl.mem_of_tendsto hy (.of_forall fun n => (h n).2.2.1), cl.mem_of_tendsto hz (.of_forall fun n => (h n).2.2.2)⟩
end ZeroEq
section Cont
variable {E : Type*} [MetricSpace E] [MetricCone E] {x y : ℕ → E} {x' y' : E}
theorem tendsto_eq_gt_inner__inner_ (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => inner_ (x n) (y n)) atTop (𝓝 (inner_ x' y')) := by
  simpa only [Function.comp_def] using (continuous_eq_gt_inner__one.tendsto (x', y')).comp (hx.prodMk_nhds hy)
theorem inner__eq_zero (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) (h : ∀ n, inner_ (x n) (y n) = 0) :
    inner_ x' y' = 0 := tendsto_nhds_unique (tendsto_eq_gt_inner__inner_ hx hy) (by simpa only [h] using tendsto_const_nhds)
theorem tendsto_eq_gt_atTop6 [Convexity E] (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) := by
  simpa only [Function.comp_def] using (continuous_eq_gt_one.tendsto (x', y')).comp (hx.prodMk_nhds hy)
end Cont

end CoreLib.ModP.NSAnd
