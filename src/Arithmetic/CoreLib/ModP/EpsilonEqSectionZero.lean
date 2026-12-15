module

public import Arithmetic.CoreLib.ModP.ZeroZModOnePointZMod
import Arithmetic.CoreLib.RFiltration.AverageEqAverageAddAverage

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSNeImpNe
open MetricCone Convexity VecImpCovec
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} K} {a : SysAction (GLfin p) M} {X Y Z : VecImpCovec a}

theorem struct_one_div_ge (h : ZeroAndZero Z X) (s) : Struct39 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') (Z.fn203 s) :=
  (X.opposite7.pred_iff_struct.1 (h.pred_and_pred_absInfty s).1).smul8 _
theorem struct_one_div_ge_zero_smul_one (h : ZeroAndZero Z X) : Struct39 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V) ∧
    Struct39 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V') := by
  obtain ⟨-, f₀, h₁⟩ := h.pred_and_pred_absInfty (0 : ZMod p)
  obtain ⟨-, f₁, h₀⟩ := h.pred_and_pred_absInfty OnePoint.infty
  rw [absInfty_zero_zMod_onePoint_zMod_eq_zero] at f₀
  rw [absInfty_zero_zMod_onePoint] at h₁
  exact ⟨((X.opposite7.pred_iff_struct.1 (X.opposite7.pred83 f₀ f₁)).smul8 _).smul _,
    ((X.opposite7.pred_iff_struct.1 (X.opposite7.pred83 h₀ h₁)).smul8 _).smul _⟩

def oneDivGe (Z X : VecImpCovec a) : M.F := (1 / 2 : ℝ≥0) • Z.V ⊞₂ (1 / 2 : ℝ≥0) • X.V'

theorem absInfty_eq_oneDiv2 (h : ZeroAndZero Z X) (s t) :
    Z.F (absInftyEqGtOne s) ⊞₂ X.H (absInftyEqGtCoordFn t) = (Z.fn203 s ⊞₂ X.fn203 t) ⊞₂ oneDivGe Z X := by
  rw [← (Z.one_div_ge_zero_smul_eq2 s).1, ← (X.one_div_ge_zero_smul_eq2 t).2]
  exact Struct39.eq368 (Z.opposite7.smul _) (X.opposite7.smul _).symm (struct_one_div_ge Z.zeroAnd13 s) (struct_one_div_ge h.symm t)
    (struct_one_div_ge h s).symm (struct_one_div_ge X.zeroAnd13 t).symm (struct_one_div_ge_zero_smul_one h).1.symm

theorem absInfty_eq_oneDiv (h : ZeroAndZero Z X) {s t} (hst : s ≠ t) :
    (Z.F (absInftyEqGtOne s) ⊞₂ X.H (absInftyEqGtCoordFn t)) ⊞₂ (Z.F (absInftyEqGtOne t) ⊞₂ X.H (absInftyEqGtCoordFn s)) = oneDivGe Z X ⊞₂ oneDivGe Z X := by
  obtain ⟨opposite2, par⟩ := aux447 (X.opposite7.smul (1 / 2)).symm (Z.opposite7.smul (1 / 2)) (struct_one_div_ge_zero_smul_one h).1.symm
    (struct_one_div_ge_zero_smul_one h).2.symm
  have aux25 := fun s t => Struct39.box opposite2 (par _ (struct_one_div_ge h s).symm (struct_one_div_ge Z.zeroAnd13 s))
    (par _ (struct_one_div_ge X.zeroAnd13 t).symm (struct_one_div_ge h.symm t))
  have zero := (aux447 (X.opposite13 hst.symm) (Z.opposite13 hst) (struct58 h hst).symm (struct58 h hst.symm)).1
  rw [absInfty_eq_oneDiv2 h, absInfty_eq_oneDiv2 h, oneDivGe,
    Struct39.eq368 opposite2 opposite2 (aux25 s t) (aux25 t s) (aux25 s t) (aux25 t s) (struct50 opposite2), zero, zero_eq10]

theorem NeImpNe.aux38 (hf : NeImpNe Z X) (h : ZeroAndZero Z X) {s t u} (hst : s ≠ t) (h6 : s ≠ u) :
    Z.F (absInftyEqGtOne s) ⊞₂ X.H (absInftyEqGtCoordFn t) = Z.F (absInftyEqGtOne s) ⊞₂ X.H (absInftyEqGtCoordFn u) := by
  rw [absInfty_eq_oneDiv2 h, absInfty_eq_oneDiv2 h, hf s t u hst h6]

theorem one_zero_eq_and {d : Vec p} {φ φ' : Covec p} (hφ : IsFinCovec p φ) (hφ' : IsFinCovec p φ') (hd : φ d = 1)
    (hd' : φ' d = 1) (ne : φ ≠ φ') :
    ∃ g : GLfin p, g.1 (e p 0) = d ∧ aux49 g (coordFn p 0) = φ ∧ aux49 g (coordFn p 0 - coordFn p 1) = φ' := by
  have hψ : IsFinCovec p (φ - φ') := ⟨sub_ne_zero.2 ne, by
    filter_upwards [hφ.2, hφ'.2] with n h₁ h₂
    simp [h₁, h₂]⟩
  obtain ⟨v, fn94⟩ := LinearMap.surjective_of_ne_zero hψ.1 1
  obtain ⟨g, hg⟩ := GLfin.eq339 ![d, v - φ v • d] ![φ, φ - φ'] (by simp [Fin.forall_fin_two, hφ, hψ])
    (by simpa [Fin.forall_fin_two, hd, hd'] using fn94)
  refine ⟨g, (hg 0).1, (hg 0).2, ?_⟩
  rw [aux49, LinearMap.sub_comp]
  exact (congrArg₂ (· - ·) (hg 0).2 (hg 1).2).trans (sub_sub_cancel φ φ')

theorem NeImpNe.linForm (hf : NeImpNe Z X) (h : ZeroAndZero Z X) {d : Vec p} {φ φ' : Covec p} (hφ : IsFinCovec p φ)
    (hφ' : IsFinCovec p φ') (hd : φ d ≠ 0) (hd' : φ' d ≠ 0) : Z.F d ⊞₂ X.H φ = Z.F d ⊞₂ X.H φ' := by
  rw [← X.zModNeZeroImpSmul2 _ φ (inv_ne_zero hd), ← X.zModNeZeroImpSmul2 _ φ' (inv_ne_zero hd')]
  by_contra ne
  obtain ⟨g, h₀, h₁, h₂⟩ := one_zero_eq_and (d := d) (hφ.smul (inv_ne_zero hd)) (hφ'.smul (inv_ne_zero hd'))
    (by simp [hd]) (by simp [hd']) fun e => ne (by rw [e])
  have key := congrArg (a.unit2 g) (hf.aux38 h zero_zMod_onePoint_zMod zero_ne_one')
  rw [unit_eq_unit8, unit_eq_unit8, Z.gLfinNeZeroImpUnit g _ (absInfty_ne_zero2 _), X.gLfinImpUnit g _ (isFinCovec_absInfty _), X.gLfinImpUnit g _ (isFinCovec_absInfty _),
    absInfty_zero_zMod_onePoint_zMod_eq_zero, absInfty_one_zMod_onePoint_zMod_eq_coordFn, h₀] at key
  exact ne (h₁ ▸ h₂ ▸ key)

def epsilonEqGtIsFinCovecAnd (d : Vec p) : Covec p := Classical.epsilon fun φ => IsFinCovec p φ ∧ φ d ≠ 0
theorem isFinCovec_epsilonEq_and_epsilonEq {d : Vec p} (hd : d ≠ 0) : IsFinCovec p (epsilonEqGtIsFinCovecAnd d) ∧ epsilonEqGtIsFinCovecAnd d d ≠ 0 := by
  obtain ⟨φ, hφ, h⟩ := covec_isFinCovec_and_eq ![d] (by simpa using hd)
  exact Classical.epsilon_spec (p := fun φ => IsFinCovec p φ ∧ φ d ≠ 0)
    ⟨φ 0, hφ 0, by simpa using (h 0 0).trans_ne one_ne_zero⟩
def epsilonEqSectionZero (Z X : VecImpCovec a) (d : Vec p) : M.F := Z.F d ⊞₂ X.H (epsilonEqGtIsFinCovecAnd d)

section Zero2
variable (hf : NeImpNe Z X) (h : ZeroAndZero Z X)
include hf h
theorem NeImpNe.epsilonEq_eq {d : Vec p} {φ : Covec p} (hφ : IsFinCovec p φ) (hd : φ d ≠ 0) :
    epsilonEqSectionZero Z X d = Z.F d ⊞₂ X.H φ := by
  have hd' := isFinCovec_epsilonEq_and_epsilonEq (d := d) fun e => hd (by rw [e, map_zero])
  exact hf.linForm h hd'.1 hφ hd'.2 hd
theorem NeImpNe.epsilonEq_eq2 (i : ℕ) : epsilonEqSectionZero Z X (e p i) = Z.f i ⊞₂ X.h i :=
  hf.epsilonEq_eq h (isFinCovec_coordFn i) (by simp)
theorem NeImpNe.unit_epsilonEq_eq_epsilonEq (g : GLfin p) (d) (hd : d ≠ 0) : a.unit2 g (epsilonEqSectionZero Z X d) = epsilonEqSectionZero Z X (g.1 d) := by
  obtain ⟨hφ, h₁⟩ := isFinCovec_epsilonEq_and_epsilonEq hd
  rw [hf.epsilonEq_eq h (d := g.1 d) (hφ.aux49 g) (by simpa using h₁), epsilonEqSectionZero, unit_eq_unit8, Z.gLfinNeZeroImpUnit g d hd, X.gLfinImpUnit g _ hφ]
theorem NeImpNe.epsilonEq_smul_eq_epsilonEq (c : ZMod p) (d) (hc : c ≠ 0) : epsilonEqSectionZero Z X (c • d) = epsilonEqSectionZero Z X d := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [_root_.smul_zero]
  obtain ⟨hφ, h₁⟩ := isFinCovec_epsilonEq_and_epsilonEq hd
  rw [hf.epsilonEq_eq h hφ (by simp [hc, h₁]), Z.zModNeZeroImpSmul c d hc, epsilonEqSectionZero]
theorem NeImpNe.epsilonEq_zero_add_one : epsilonEqSectionZero Z X (e p 0 + e p 1) ⊞₂ epsilonEqSectionZero Z X (e p 1) =
    epsilonEqSectionZero Z X (e p 0) ⊞₂ epsilonEqSectionZero Z X (e p 1) := by
  have key : ∀ {s t}, s ≠ t → epsilonEqSectionZero Z X (absInftyEqGtOne s) ⊞₂ epsilonEqSectionZero Z X (absInftyEqGtOne t) = oneDivGe Z X ⊞₂ oneDivGe Z X := fun hst => by
    rw [hf.epsilonEq_eq h (isFinCovec_absInfty _) (mt absInfty_eq_zero_iff_eq.1 hst.symm),
      hf.epsilonEq_eq h (isFinCovec_absInfty _) (mt absInfty_eq_zero_iff_eq.1 hst), absInfty_eq_oneDiv h hst]
  have := (key infty_ne_one_zMod.symm).trans (key zero_zMod_onePoint_zMod).symm
  rwa [absInfty_zero_zMod_onePoint_zMod_eq_zero, absInfty_one_zMod_onePoint] at this
end Zero2

theorem opposite9 (X : VecImpCovec a) (i : ℕ) : RFiltration.Opposite (X.f i) (X.h i) := X.aux482 (isFinCovec_coordFn i) (by simp)
theorem struct63 (h : ZeroAndZero Z X) (i j : ℕ) : Struct39 (X.f i) (X.h i) (Z.f j) :=
  (opposite9 X i).pred_iff_struct.1 (h.pred44 (isFinCovec_coordFn i) (by simp) (ne_zero12 j)
    ((eq_or_ne i j).elim (fun e => .inr ⟨1, by simp [e]⟩) fun ne => .inl (by simp [ne])))
theorem struct34 (h : ZeroAndZero Z X) (i j : ℕ) : Struct39 (X.f i) (X.h i) (Z.h j) :=
  (opposite9 X i).pred_iff_struct.1 (h.pred35 (isFinCovec_coordFn i) (by simp) (isFinCovec_coordFn j)
    ((eq_or_ne j i).elim (fun e => .inr ⟨1, by simp [e]⟩) fun ne => .inl (by simp [ne])))
theorem inner__eq5 (h : ZeroAndZero Z X) {i j : ℕ} (ne : j ≠ i) : inner_ (Z.f i) (X.h j) = 0 := by
  rw [h.inner__eq_sub (isFinCovec_coordFn j) (ne_zero12 i), ite_eq_left (by simp [ne])]
theorem inner__zero_one_eq (h : ZeroAndZero Z X) : inner_ (Z.f 0) (X.f 1) = 0 := by
  have := struct63 h 1 0
  rwa [Struct39, inner__eq5 h one_ne_zero, add_zero] at this
theorem inner__zero_one_eq_zero (h : ZeroAndZero Z X) : inner_ (Z.h 0) (X.h 1) = 0 := by
  have := struct34 h 1 0
  rwa [Struct39, inner__eq_inner_, inner__eq5 h.symm zero_ne_one, zero_add] at this

def NeImpNe.fn230 (hf : NeImpNe Z X) (h : ZeroAndZero Z X) : Zero2 a where
  F := epsilonEqSectionZero Z X
  gLfinNeZeroImpUnit := hf.unit_epsilonEq_eq_epsilonEq h
  zModNeZeroImpSmul := hf.epsilonEq_smul_eq_epsilonEq h
  mean := by rw [hf.epsilonEq_eq2 h, RFiltration.average_eq_average_add_average, Z.mean, X.average_eq (isFinCovec_coordFn 0), add_zero]
  inner_ZeroOneEqZero := by
    rw [hf.epsilonEq_eq2 h, hf.epsilonEq_eq2 h, Struct39.inner__add_inner__add_inner__add_inner_ (opposite9 X 0).symm (opposite9 X 1).symm (struct63 h 0 0).symm
      (struct63 h 0 1).symm (struct34 X.zeroAnd13 0 1).symm (struct63 h 1 0).symm (struct63 h 1 1).symm
      (struct34 X.zeroAnd13 1 0).symm, Z.inner_ZeroOneEqZero, X.inner_CoordFnZeroCoordFnOne, inner__eq_inner_, inner__eq5 h zero_ne_one, inner__eq5 h one_ne_zero]
    ring
  zeroAddOneEqZero := hf.epsilonEq_zero_add_one h

theorem NeImpNe.le (hf : NeImpNe Z X) (h : ZeroAndZero Z X) : Le X Z := by
  have h6 : ∀ i, (hf.fn230 h).F (e p i) = Z.f i ⊞₂ X.h i := hf.epsilonEq_eq2 h
  have mulAddPowAddOne : ∀ i, (hf.aux44.fn230 h.aux44).F (e p i) = Z.h i ⊞₂ X.f i := fun i =>
    (hf.aux44.epsilonEq_eq2 h.aux44 i).trans (by rw [eq487, eq478])
  refine (eq_theoremCovec (hf.fn230 h) (hf.aux44.fn230 h.aux44) ?_ ?_).elim fun Y ⟨hF, hH⟩ => ?_
  rotate_left 2
  · have h8 : ∀ i, Y.f i = Z.f i ⊞₂ X.h i := fun i => (hF _).trans (h6 i)
    have yh : ∀ i, Y.h i = Z.h i ⊞₂ X.f i := fun i => by rw [← mulAddPowAddOne, VecImpCovec.h, hH _ (isFinCovec_coordFn i), theoremCovec_coordFn_eq]
    have kf : ∀ i, X.PredDefEqv 0 (Y.f i) := fun i => X.opposite2.pred_iff_struct.2 <|
      h8 i ▸ Struct39.box X.opposite2 (struct63 h 0 i) (struct34 X.zeroAnd13 0 i)
    have h9 : ∀ i, X.PredDefEqv 0 (Y.h i) := fun i => X.opposite2.pred_iff_struct.2 <|
      yh i ▸ Struct39.box X.opposite2 (struct34 h 0 i) (struct63 X.zeroAnd13 0 i)
    refine ⟨Y, ZeroAndZero.symm ⟨kf 0, h9 0, kf 1, h9 1⟩, ?_, ?_⟩
    · rw [h8, eq70, Struct39.aux340 X.opposite2.symm (struct63 h 0 0).symm]
    · rw [yh, eq70, Struct39.aux340 X.opposite2 (struct34 h 0 0)]
  · rw [h6, mulAddPowAddOne]
    exact (aux447 X.opposite2.symm Z.opposite2 (struct63 h 0 0).symm (struct34 h 0 0).symm).1
  · rw [h6, mulAddPowAddOne, Struct39.inner__add_inner__add_inner__add_inner_ (opposite9 X 0).symm (opposite9 X 1) (struct63 h 0 0).symm (struct34 h 0 1).symm
      (struct63 X.zeroAnd13 0 1).symm (struct63 h 1 0) (struct34 h 1 1) (struct34 X.zeroAnd13 1 0), Z.inner_ZeroCoordFnOneEq,
      inner__zero_one_eq_zero h.symm, inner__zero_one_eq h, inner__eq_inner_, inner__eq5 X.zeroAnd13 zero_ne_one]
    ring

end CoreLib.ModP.NSNeImpNe
