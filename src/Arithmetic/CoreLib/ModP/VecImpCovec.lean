module

public import Arithmetic.CoreLib.ModP.ExistsImpIsometry
public import Arithmetic.CoreLib.ModP.GLfin
import Arithmetic.CoreLib.ModP.StructCoordFn
import Arithmetic.CoreLib.ModP.TendstoAbsZeroEqGt
import Arithmetic.CoreLib.MetricCone.Lemmas
import Arithmetic.CoreLib.RFiltration.InnerEqSubInner
import Arithmetic.CoreLib.RFiltration.AverageEqAverageAddAverage

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FinSystem.{0} K}
structure VecImpCovec (a : SysAction (GLfin p) M) where
  F : Vec p → M.F
  H : Covec p → M.F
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
structure Zero2 (a : SysAction (GLfin p) M) where
  F : Vec p → M.F
  gLfinNeZeroImpUnit : ∀ (g : GLfin p) d, d ≠ 0 → a.unit2 g (F d) = F (g.1 d)
  zModNeZeroImpSmul : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  mean : (F (e p 0)).average = 0
  inner_ZeroOneEqZero : inner_ (F (e p 0)) (F (e p 1)) = 0
  zeroAddOneEqZero : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
variable {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N}
namespace VecImpCovec
abbrev f (X : VecImpCovec a) (i : ℕ) : M.F := X.F (e p i)
abbrev h (X : VecImpCovec a) (i : ℕ) : M.F := X.H (coordFn p i)
abbrev PredDefEqv (X : VecImpCovec a) (i : ℕ) (z : M.F) : Prop := RFiltration.Pred64 (X.f i) (X.h i) z
def Eqv (X Y : VecImpCovec a) : Prop := X.f 0 = Y.f 0 ∧ X.h 0 = Y.h 0
def ZeroAndZero (X Y : VecImpCovec a) : Prop :=
  Y.PredDefEqv 0 (X.f 0) ∧ Y.PredDefEqv 0 (X.h 0) ∧ Y.PredDefEqv 0 (X.f 1) ∧ Y.PredDefEqv 0 (X.h 1)
def fn203 (X : VecImpCovec a) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (X.F (absInftyEqGtOne s) ⊞₂ X.H (absInftyEqGtCoordFn s))
abbrev eq63 (X Y : VecImpCovec a) : ℝ := inner_ (X.f 0) (Y.f 0)
def V (X : VecImpCovec a) : M.F := X.f 0 ⊞₂ X.f 1
def V' (X : VecImpCovec a) : M.F := X.h 0 ⊞₂ X.h 1
variable {X Y Z : VecImpCovec a}

section Sec105
open NSStruct9
variable {u v : Vec p} {φ ψ : Covec p}
private theorem unit_eq_one2 (X : VecImpCovec a) (g : GLfin p) (i : ℕ) : a.unit2 g (X.f i) = X.F (g.1 (e p i)) :=
  X.gLfinNeZeroImpUnit g _ (ne_zero12 i)
private theorem unit_eq_aux_coordFn (X : VecImpCovec a) (g : GLfin p) (i : ℕ) : a.unit2 g (X.h i) = X.H (aux49 g (coordFn p i)) :=
  X.gLfinImpUnit g _ (isFinCovec_coordFn i)
private structure Eq10 (a : SysAction (GLfin p) M) (g : GLfin p) (u v : Vec p) (φ ψ : Covec p) : Prop where
  f₀ : ∀ X : VecImpCovec a, X.F u = a.unit2 g (X.f 0)
  f₁ : ∀ X : VecImpCovec a, X.F v = a.unit2 g (X.f 1)
  h₀ : ∀ X : VecImpCovec a, X.H φ = a.unit2 g (X.h 0)
  h₁ : ∀ X : VecImpCovec a, X.H ψ = a.unit2 g (X.h 1)
private theorem aux387 (a : SysAction (GLfin p) M) (h : Struct60 u v φ ψ) : ∃ g, Eq10 a g u v φ ψ := by
  have normed : Struct60 u v ((φ u)⁻¹ • φ) ((ψ v)⁻¹ • ψ) :=
    ⟨h.field160.smul (inv_ne_zero h.neZero4), h.field158.smul (inv_ne_zero h.neZero3), by simp [h.neZero4], by simp [h.neZero3],
      by simp [h.eq₁], by simp [h.eq₂]⟩
  obtain ⟨g, e₀, e₁, s₀, s₁⟩ := normed.one_zero_eq_and2 (by simp [h.neZero4]) (by simp [h.neZero3])
  exact ⟨g, fun X => by rw [unit_eq_one2, e₀], fun X => by rw [unit_eq_one2, e₁],
    fun X => by rw [unit_eq_aux_coordFn, s₀, X.zModNeZeroImpSmul2 _ _ (inv_ne_zero h.neZero4)],
    fun X => by rw [unit_eq_aux_coordFn, s₁, X.zModNeZeroImpSmul2 _ _ (inv_ne_zero h.neZero3)]⟩
private theorem inner__unit_eq_inner_3 (g : GLfin p) (x y : M.F) : inner_ (a.unit2 g x) (a.unit2 g y) = inner_ x y := inner__eq_inner_15 _ _ x y
private theorem pred_unit (g : GLfin p) {x y z : M.F} (h : RFiltration.Pred64 x y z) :
    RFiltration.Pred64 (a.unit2 g x) (a.unit2 g y) (a.unit2 g z) := (pred82 _ _).2 h
private theorem eq_unit_zero2 (a : SysAction (GLfin p) M) (hu : u ≠ 0) : ∃ g, ∀ X : VecImpCovec a, X.F u = a.unit2 g (X.f 0) := by
  obtain ⟨_, _, _, fr⟩ := struct29 hu
  exact (aux387 a fr).imp fun _ m => m.f₀
private theorem eq_unit_zero (a : SysAction (GLfin p) M) (hφ : IsFinCovec p φ) :
    ∃ g, ∀ X : VecImpCovec a, X.H φ = a.unit2 g (X.h 0) := by
  obtain ⟨_, _, _, fr⟩ := struct49 hφ
  exact (aux387 a fr).imp fun _ m => m.h₀
private theorem eq_unit_zero_and (a : SysAction (GLfin p) M) (hφ : IsFinCovec p φ) (h : φ u ≠ 0) :
    ∃ g, ∀ X : VecImpCovec a, X.F u = a.unit2 g (X.f 0) ∧ X.H φ = a.unit2 g (X.h 0) := by
  obtain ⟨_, _, fr⟩ := struct20 hφ h
  exact (aux387 a fr).imp fun _ m X => ⟨m.f₀ X, m.h₀ X⟩
end Sec105
open NSStruct9

theorem Eqv.F (h : Eqv X Y) {d} (hd : d ≠ 0) : X.F d = Y.F d := by
  obtain ⟨g, m⟩ := eq_unit_zero2 a hd
  rw [m, m, h.1]
theorem Eqv.H (h : Eqv X Y) {φ} (hφ : IsFinCovec p φ) : X.H φ = Y.H φ := by
  obtain ⟨g, m⟩ := eq_unit_zero a hφ
  rw [m, m, h.2]
theorem aux482 (X : VecImpCovec a) {d φ} (hφ : IsFinCovec p φ) (h : φ d ≠ 0) : RFiltration.Opposite (X.F d) (X.H φ) := by
  obtain ⟨g, m⟩ := eq_unit_zero_and a hφ h
  rw [(m X).1, (m X).2]
  exact (opposite10 _ _).2 X.opposite2
theorem average_eq_zero_eq (X : VecImpCovec a) {d} (hd : d ≠ 0) : (X.F d).average = 0 := by
  obtain ⟨g, m⟩ := eq_unit_zero2 a hd
  rw [m]
  exact (average_eq_average4 _ _ _).trans X.mean
theorem average_eq (X : VecImpCovec a) {φ} (hφ : IsFinCovec p φ) : (X.H φ).average = 0 := by
  obtain ⟨d, hd⟩ := ne_zero15 hφ
  rw [(X.aux482 hφ hd).average, X.average_eq_zero_eq fun e => hd (by simp [e]), neg_zero]
theorem nrm_eq2 (X : VecImpCovec a) {d} (hd : d ≠ 0) : nrm (X.F d) = nrm (X.f 0) := by
  obtain ⟨g, m⟩ := eq_unit_zero2 a hd
  rw [m]
  exact nrm_eq_nrm16 _ _ _
theorem nrm_eq_nrm6 (X : VecImpCovec a) {φ} (hφ : IsFinCovec p φ) : nrm (X.H φ) = nrm (X.f 0) := by
  obtain ⟨d, hd⟩ := ne_zero15 hφ
  rw [(X.aux482 hφ hd).nrm_eq_nrm, X.nrm_eq2 fun e => hd (by simp [e])]

private theorem one_zero_coordFn_one (a : SysAction (GLfin p) M) : ∃ g, Eq10 a g (e p 1) (e p 0) (coordFn p 1) (coordFn p 0) :=
  aux387 a (struct_coordFn one_ne_zero)
private theorem inner__one_zero_eq (X : VecImpCovec a) : inner_ (X.f 1) (X.h 0) = 0 := by
  obtain ⟨g, m⟩ := one_zero_coordFn_one a
  rw [f, h, m.f₀, m.h₁, inner__unit_eq_inner_3, X.inner_ZeroCoordFnOneEq]
theorem zeroAnd13 (X : VecImpCovec a) : ZeroAndZero X X :=
  ⟨X.opposite2.pred87, X.opposite2.pred81,
    (X.opposite2.eq_pred_iff _).2 (by rw [inner__eq_inner_ _ (X.F _), X.inner_ZeroOneEqZero, X.inner__one_zero_eq, add_zero]),
    (X.opposite2.eq_pred_iff _).2 (by rw [inner__eq_inner_ _ (X.F _), X.inner_ZeroCoordFnOneEq, inner__eq_inner_, X.inner_CoordFnZeroCoordFnOne, add_zero])⟩
private theorem ZeroAndZero.pred_and_pred_and (h : ZeroAndZero X Y) {u v φ ψ} (fr : Struct60 u v φ ψ) :
    RFiltration.Pred64 (Y.F u) (Y.H φ) (X.F u) ∧ RFiltration.Pred64 (Y.F u) (Y.H φ) (X.H φ) ∧
      RFiltration.Pred64 (Y.F u) (Y.H φ) (X.F v) ∧ RFiltration.Pred64 (Y.F u) (Y.H φ) (X.H ψ) := by
  obtain ⟨g, m⟩ := aux387 a fr
  simp only [m.f₀, m.f₁, m.h₀, m.h₁]
  exact ⟨pred_unit g h.1, pred_unit g h.2.1, pred_unit g h.2.2.1, pred_unit g h.2.2.2⟩
theorem ZeroAndZero.symm (h : ZeroAndZero X Y) : ZeroAndZero Y X := by
  have imp2 := pred_and_pred2 X.opposite2 Y.opposite2 h.1 h.2.1
  have h6 := h.pred_and_pred_and (struct_coordFn one_ne_zero)
  have field35 := pred_and_pred2 X.opposite2 (Y.aux482 (isFinCovec_coordFn 1) (by simp)) h6.2.2.1 h6.2.2.2
  exact ⟨imp2.1, imp2.2, field35.1, field35.2⟩
theorem ZeroAndZero.congr {X' Y'} (h : ZeroAndZero X Y) (hX : Eqv X X') (hY : Eqv Y Y') : ZeroAndZero X' Y' := by
  have f₁ : X.f 1 = X'.f 1 := hX.F (ne_zero12 1)
  have h₁ : X.h 1 = X'.h 1 := hX.H (isFinCovec_coordFn 1)
  rw [ZeroAndZero, PredDefEqv, PredDefEqv, PredDefEqv, PredDefEqv, ← hX.1, ← hX.2, ← hY.1, ← hY.2, ← f₁, ← h₁]
  exact h
theorem ZeroAndZero.pred44 (h : ZeroAndZero X Y) {d φ v} (hφ : IsFinCovec p φ) (hd : φ d ≠ 0) (fn94 : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) : RFiltration.Pred64 (Y.F d) (Y.H φ) (X.F v) := by
  obtain hf | ⟨c, rfl⟩ := hf
  · obtain ⟨_, fr⟩ := struct36 hφ hd fn94 hf
    exact (h.pred_and_pred_and fr).2.2.1
  · obtain ⟨_, _, fr⟩ := struct20 hφ hd
    rw [X.zModNeZeroImpSmul c d (left_ne_zero_of_smul fn94)]
    exact (h.pred_and_pred_and fr).1
theorem ZeroAndZero.pred35 (h : ZeroAndZero X Y) {d φ ψ} (hφ : IsFinCovec p φ) (hd : φ d ≠ 0) (hψ : IsFinCovec p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) : RFiltration.Pred64 (Y.F d) (Y.H φ) (X.H ψ) := by
  obtain hf | ⟨c, rfl⟩ := hf
  · obtain ⟨_, fr⟩ := struct28 hφ hd hψ hf
    exact (h.pred_and_pred_and fr).2.2.2
  · obtain ⟨_, _, fr⟩ := struct20 hφ hd
    rw [X.zModNeZeroImpSmul2 c φ (left_ne_zero_of_smul hψ.1)]
    exact (h.pred_and_pred_and fr).2.1
theorem nrm_absZero_eq_gt_pow_eq_nrm (X : VecImpCovec a) (ι : ℕ ↪ ℕ) (n) :
    nrm (absZeroEq14 (fun i => X.f (ι i)) n) ^ 2 = nrm (X.f 0) ^ 2 * n ∧
      nrm (absZeroEq14 (fun i => X.h (ι i)) n) ^ 2 = nrm (X.f 0) ^ 2 * n := by
  have opposite2 : ∀ i, RFiltration.Opposite (X.f (ι i)) (X.h (ι i)) := fun i => X.aux482 (isFinCovec_coordFn _) (by simp)
  have fr : ∀ {i k}, i < k → Struct60 (e p (ι k)) (e p (ι i)) (coordFn p (ι k)) (coordFn p (ι i)) :=
    fun hik => struct_coordFn (ι.injective.ne hik.ne')
  refine ⟨nrm_absZero_pow_eq opposite2 (fun i => X.nrm_eq2 (ne_zero12 _)) (fun i k hik => ?_) n,
    nrm_absZero_pow_eq (fun i => (opposite2 i).symm) (fun i => X.nrm_eq_nrm6 (isFinCovec_coordFn _)) (fun i k hik => ?_) n⟩
  · obtain ⟨g, m⟩ := aux387 a (fr hik)
    exact ⟨(opposite2 k).aux19 (X.zeroAnd13.pred_and_pred_and (fr hik)).2.2.1, by rw [f, f, m.f₀, m.f₁, inner__unit_eq_inner_3, X.inner_ZeroOneEqZero]⟩
  · obtain ⟨g, m⟩ := aux387 a (fr hik)
    exact ⟨((opposite2 k).aux19 (X.zeroAnd13.pred_and_pred_and (fr hik)).2.2.2).symm, by rw [h, h, m.h₀, m.h₁, inner__unit_eq_inner_3, X.inner_CoordFnZeroCoordFnOne]⟩

private theorem inner__one_zero_le (X Y : VecImpCovec a) : (inner_ (X.f 1) (Y.f 0) ≤ 0 ∧ inner_ (X.f 1) (Y.h 0) ≤ 0) ∧
    inner_ (X.h 1) (Y.f 0) ≤ 0 ∧ inner_ (X.h 1) (Y.h 0) ≤ 0 := by
  choose g m using fun i : ℕ => aux387 a (struct_coordFn (p := p) (Nat.succ_ne_zero i).symm)
  have lines := fun n => (X.nrm_absZero_eq_gt_pow_eq_nrm succSucc_injectiveTheorem n).1.le
  have hyps := fun n => (X.nrm_absZero_eq_gt_pow_eq_nrm succSucc_injectiveTheorem n).2.le
  refine ⟨⟨le_zero9 (ξ := Y.f 0) lines fun i => ?_, le_zero9 (ξ := Y.h 0) lines fun i => ?_⟩,
    le_zero9 (ξ := Y.f 0) hyps fun i => ?_, le_zero9 (ξ := Y.h 0) hyps fun i => ?_⟩
  · rw [← inner__unit_eq_inner_3 (g i), ← (m i).f₁, ← (m i).f₀]; rfl
  · rw [← inner__unit_eq_inner_3 (g i), ← (m i).f₁, ← (m i).h₀]; rfl
  · rw [← inner__unit_eq_inner_3 (g i), ← (m i).h₁, ← (m i).f₀]; rfl
  · rw [← inner__unit_eq_inner_3 (g i), ← (m i).h₁, ← (m i).h₀]; rfl
private structure Inner_EqInner_EqSub (X Y : VecImpCovec a) (u v : Vec p) (φ ψ : Covec p) : Prop where
  eqEq11 : inner_ (X.F u) (Y.F u) = eq63 X Y
  inner_EqSub : inner_ (X.F u) (Y.H φ) = -eq63 X Y
  HF : inner_ (X.H φ) (Y.F u) = -eq63 X Y
  HH : inner_ (X.H φ) (Y.H φ) = eq63 X Y
  inner_EqZero3 : inner_ (X.F v) (Y.F u) = 0
  inner_EqZero4 : inner_ (X.F v) (Y.H φ) = 0
  inner_EqZero : inner_ (X.H ψ) (Y.F u) = 0
  inner_EqZero2 : inner_ (X.H ψ) (Y.H φ) = 0
private theorem ZeroAndZero.fn214 (h : ZeroAndZero X Y) {u v φ ψ} (fr : Struct60 u v φ ψ) : Inner_EqInner_EqSub X Y u v φ ψ := by
  obtain ⟨g, m⟩ := aux387 a fr
  obtain ⟨⟨n₁, n₂⟩, n₃, n₄⟩ := inner__one_zero_le X Y
  have k₁ := (Y.opposite2.eq_pred_iff _).1 h.1
  have k₂ := (Y.opposite2.eq_pred_iff _).1 h.2.1
  have k₃ := (Y.opposite2.eq_pred_iff _).1 h.2.2.1
  have k₄ := (Y.opposite2.eq_pred_iff _).1 h.2.2.2
  have h6 := (X.opposite2.eq_pred_iff _).1 h.symm.1
  rw [inner__eq_inner_ _ (X.F _), inner__eq_inner_ _ (X.H _)] at h6
  constructor <;> simp only [m.f₀, m.f₁, m.h₀, m.h₁, inner__unit_eq_inner_3] <;> linarith
theorem ZeroAndZero.inner__eq3 (h : ZeroAndZero X Y) {d} (hd : d ≠ 0) : inner_ (X.F d) (Y.F d) = eq63 X Y := by
  obtain ⟨_, _, _, fr⟩ := struct29 hd
  exact (h.fn214 fr).eqEq11
theorem ZeroAndZero.inner__eq4 (h : ZeroAndZero X Y) {φ} (hφ : IsFinCovec p φ) : inner_ (X.H φ) (Y.H φ) = eq63 X Y := by
  obtain ⟨_, _, _, fr⟩ := struct49 hφ
  exact (h.fn214 fr).HH
theorem ZeroAndZero.inner__eq_sub (h : ZeroAndZero X Y) {d φ} (hφ : IsFinCovec p φ) (hd : d ≠ 0) :
    inner_ (X.F d) (Y.H φ) = if φ d = 0 then 0 else -eq63 X Y := by
  split_ifs with h₀
  · obtain ⟨_, _, fr⟩ := struct22 hφ hd h₀
    exact (h.fn214 fr).inner_EqZero4
  · obtain ⟨_, _, fr⟩ := struct20 hφ h₀
    exact (h.fn214 fr).inner_EqSub
theorem ZeroAndZero.inner__eq_zero16 (h : ZeroAndZero X Y) {u v} (huv : LinearIndependent (ZMod p) ![u, v]) :
    inner_ (X.F u) (Y.F v) = 0 := by
  obtain ⟨_, _, fr, -⟩ := struct_and_eq_one_and_eq_one huv
  exact (h.fn214 fr.symm).inner_EqZero3
theorem ZeroAndZero.inner__eq_zero14 (h : ZeroAndZero X Y) {φ ψ} (hφ : IsFinCovec p φ) (hψ : IsFinCovec p ψ)
    (huv : LinearIndependent (ZMod p) ![φ, ψ]) : inner_ (X.H φ) (Y.H ψ) = 0 := by
  obtain ⟨_, _, fr, -⟩ := struct_and_eq_one hφ hψ huv
  exact (h.fn214 fr.symm).inner_EqZero2
private theorem unit_eq_unit8 (g : GLfin p) (x y : M.F) : a.unit2 g (x ⊞₂ y) = a.unit2 g x ⊞₂ a.unit2 g y := eq551 _ _ x y
theorem eq195 (X : VecImpCovec a) {u v u' v'} (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.F u ⊞₂ X.F v = X.F u' ⊞₂ X.F v' := by
  refine eq93 (P := ⊤) (B := fun u v => X.F u ⊞₂ X.F v) (fun _ _ => eq70 _ _)
    (fun c u v hc => by rw [X.zModNeZeroImpSmul c u hc]) (fun u _ v _ huv => ?_) trivial trivial h hs
  obtain ⟨φ, ψ, fr, h₁, h₂⟩ := struct_and_eq_one_and_eq_one huv
  obtain ⟨g, rfl, rfl, -⟩ := fr.one_zero_eq_and2 h₁ h₂
  have ne : e p 0 + e p 1 ≠ 0 := fun e => by simpa using congrArg (coordFn p 0) e
  rw [← map_add, ← X.gLfinNeZeroImpUnit g _ ne, ← unit_eq_one2, ← unit_eq_one2, ← unit_eq_unit8, ← unit_eq_unit8, X.zeroAddOneEqZero]
theorem eq266 (X : VecImpCovec a) {u v u' v'} (hu : IsFinCovec p u) (fn94 : IsFinCovec p v)
    (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.H u ⊞₂ X.H v = X.H u' ⊞₂ X.H v' := by
  refine eq93 (P := carrierEqAbsAtTopEq p) (B := fun u v => X.H u ⊞₂ X.H v) (fun _ _ => eq70 _ _)
    (fun c u v hc => by rw [X.zModNeZeroImpSmul2 c u hc]) (fun φ hφ ψ hψ huv => ?_) hu.2 fn94.2 h hs
  obtain ⟨u, v, fr, h₁, h₂⟩ := struct_and_eq_one ⟨huv.ne_zero 0, hφ⟩ ⟨huv.ne_zero 1, hψ⟩ huv
  obtain ⟨g, -, -, rfl, rfl⟩ := fr.one_zero_eq_and2 h₁ h₂
  have fin : IsFinCovec p (coordFn p 0 + coordFn p 1) := ⟨fun e => by simpa using LinearMap.congr_fun e (ModP.e p 0),
    (carrierEqAbsAtTopEq p).add_mem (isFinCovec_coordFn 0).2 (isFinCovec_coordFn 1).2⟩
  rw [← LinearMap.add_comp, ← X.gLfinImpUnit g _ fin, ← unit_eq_aux_coordFn, ← unit_eq_aux_coordFn, ← unit_eq_unit8, ← unit_eq_unit8, X.coordFnZeroAddCoordFnOne]
private theorem pred_of_opposite_and (X : VecImpCovec a) {u v φ ψ} (fr : Struct60 u v φ ψ) :
    RFiltration.Opposite (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) ∧ ∀ z, RFiltration.Pred64 (X.F u) (X.H φ) z → RFiltration.Pred64 (X.F v) (X.H ψ) z →
      RFiltration.Pred64 (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) z := by
  have o₁ := X.aux482 fr.field160 fr.neZero4
  have o₂ := X.aux482 fr.field158 fr.neZero3
  obtain ⟨k₁, k₂⟩ := (X.zeroAnd13.pred_and_pred_and fr.symm).2.2
  exact ⟨o₂.box o₁ k₁ k₂, fun z h₁ h₂ => o₂.pred70 o₁ k₁ k₂ h₂ h₁⟩
theorem opposite7 (X : VecImpCovec a) : RFiltration.Opposite X.V X.V' := (X.pred_of_opposite_and (struct_coordFn zero_ne_one)).1
theorem inner__indic_eq_zero_and_inner__indic (X : VecImpCovec a) {χ : Covec p} (hχ : χ = 0 ∨ IsFinCovec p χ) {S : M.Sub Unit}
    (h : ∀ v ψ, χ v = 0 → IsFinCovec p ψ → ψ v ≠ 0 → RFiltration.Pred37 (X.F v) (X.H ψ) S) {v ψ} (fn94 : χ v = 0)
    (hψ : IsFinCovec p ψ) (h' : ψ v ≠ 0) : inner_ (RFiltration.indic S) (X.F v) = 0 ∧ inner_ (RFiltration.indic S) (X.H ψ) = 0 := by
  obtain ⟨N, hN⟩ := zero_eq7 hχ hψ h'
  have field35 : ∀ i, inner_ (RFiltration.indic S) (X.f (i + N)) = inner_ (RFiltration.indic S) (X.F v) ∧
      inner_ (RFiltration.indic S) (X.h (i + N)) = -inner_ (RFiltration.indic S) (X.F v) := fun i => by
    obtain ⟨hn, ψ', fin, n₁, n₂⟩ := hN (i + N) (Nat.le_add_left N i)
    have k₁ : _ + _ = _ := h v ψ' fn94 fin n₁
    have k₂ : _ + _ = _ := h _ ψ' hn fin n₂
    have k₃ : _ + _ = _ := h _ _ hn (isFinCovec_coordFn (i + N)) (by simp)
    constructor <;> linarith
  have le := le_zero9 (ξ := RFiltration.indic S) (fun n => (X.nrm_absZero_eq_gt_pow_eq_nrm (addRightEmbedding N) n).1.le)
    fun i => ((inner__eq_inner_ _ _).trans (field35 i).1).ge
  have ge := le_zero9 (ξ := RFiltration.indic S) (fun n => (X.nrm_absZero_eq_gt_pow_eq_nrm (addRightEmbedding N) n).2.le)
    fun i => ((inner__eq_inner_ _ _).trans (field35 i).2).ge
  have k : _ + _ = _ := h v ψ fn94 hψ h'
  constructor <;> linarith

theorem opposite13 (X : VecImpCovec a) {s t} (h : s ≠ t) : RFiltration.Opposite (X.fn203 s) (X.fn203 t) := by
  have fr := struct_absInfty h
  obtain ⟨k₁, k₂⟩ := (X.zeroAnd13.pred_and_pred_and fr.symm).2.2
  have := (X.aux482 fr.field158 fr.neZero3).symm.box (X.aux482 fr.field160 fr.neZero4) k₁.symm k₂.symm
  rw [eq70 (X.H _)] at this
  exact this.smul _
private theorem ZeroAndZero.inner__eq_mul_and (h : ZeroAndZero X Y) {u v φ ψ} (fr : Struct60 u v φ ψ) :
    inner_ (X.F u ⊞₂ X.H ψ) (Y.F u ⊞₂ Y.H ψ) = 2 * eq63 X Y ∧ inner_ (X.F u ⊞₂ X.H ψ) (Y.F v ⊞₂ Y.H φ) = -(2 * eq63 X Y) := by
  have h6 := X.aux482 fr.field158 fr.neZero3
  have h8 := Y.aux482 fr.field160 fr.neZero4
  have h9 := Y.aux482 fr.field158 fr.neZero3
  have x2 := (h6.aux19 (X.zeroAnd13.pred_and_pred_and fr.symm).2.2.1).symm
  obtain ⟨x3, x4, x5, x6⟩ := h.symm.pred_and_pred_and fr.symm
  have t := h.fn214 fr
  have t' := h.fn214 fr.symm
  constructor
  · rw [Struct39.inner__add_inner__add_inner__add_inner_ h6.symm h9.symm x2 (h6.aux19 x5).symm (h6.aux19 x4).symm
      (h9.aux19 (h.pred_and_pred_and fr.symm).2.2.1).symm (h9.aux19 (Y.zeroAnd13.pred_and_pred_and fr.symm).2.2.1).symm
      (h9.aux19 (h.pred_and_pred_and fr.symm).2.1).symm, t.eqEq11, t.inner_EqZero, t'.inner_EqZero4, t'.HH]
    ring
  · rw [Struct39.inner__add_inner__add_inner__add_inner_ h6.symm h8.symm x2 (h6.aux19 x3).symm (h6.aux19 x6).symm
      (h8.aux19 (h.pred_and_pred_and fr).1).symm (h8.aux19 (Y.zeroAnd13.pred_and_pred_and fr).2.2.1).symm
      (h8.aux19 (h.pred_and_pred_and fr).2.2.2).symm, t'.inner_EqZero3, t'.HF, t.inner_EqSub, t.inner_EqZero2]
    ring
private theorem eq_eq7 (s : OnePoint (ZMod p)) : ∃ t, s ≠ t ∧ ∀ X : VecImpCovec a,
    X.V = X.F (absInftyEqGtOne s) ⊞₂ X.F (absInftyEqGtOne t) ∧ X.V' = X.H (absInftyEqGtCoordFn t) ⊞₂ X.H (absInftyEqGtCoordFn s) := by
  have fr : Struct60 (e p 0) (e p 1) (coordFn p 0) (coordFn p 1) := struct_coordFn zero_ne_one
  have fin : ∀ (c : ZMod p) (X : VecImpCovec a), X.V = X.F (absInftyEqGtOne c) ⊞₂ X.F (absInftyEqGtOne OnePoint.infty) ∧
      X.V' = X.H (absInftyEqGtCoordFn OnePoint.infty) ⊞₂ X.H (absInftyEqGtCoordFn c) := fun c X =>
    ⟨X.eq195 fr.aux451 (span_zMod_zero_one_eq_span_zMod c), X.eq266 fr.field160 fr.field158 fr.indep' (span_zMod_coordFn_zero c)⟩
  induction s using OnePoint.rec with
  | infty => exact ⟨_, OnePoint.infty_ne_coe 0, fun X =>
      ⟨(fin 0 X).1.trans (eq70 _ _), (fin 0 X).2.trans (eq70 _ _)⟩⟩
  | coe c => exact ⟨_, OnePoint.coe_ne_infty c, fin c⟩
theorem ZeroAndZero.inner__eq_div_sub (h : ZeroAndZero X Y) (s t) [Decidable (s = t)] :
    inner_ (X.fn203 s) (Y.fn203 t) = if s = t then eq63 X Y / 2 else -eq63 X Y / 2 := by
  rw [fn203, fn203, inner__smul_eq_inner_]
  split_ifs with hst
  · obtain ⟨t', ht', -⟩ := eq_eq7 (a := a) s
    rw [← hst, (h.inner__eq_mul_and (struct_absInfty ht')).1]
    push_cast
    ring
  · rw [(h.inner__eq_mul_and (struct_absInfty hst)).2]
    push_cast
    ring
theorem ZeroAndZero.pred_pred (h : ZeroAndZero X Y) {s t} (hst : s ≠ t) :
    RFiltration.Pred64 (Y.fn203 s) (Y.fn203 t) (X.fn203 s) ∧ RFiltration.Pred64 (Y.fn203 s) (Y.fn203 t) (X.fn203 t) := by
  classical
  simp only [(Y.opposite13 hst).eq_pred_iff, h.inner__eq_div_sub, hst, hst.symm, ↓reduceIte]
  constructor <;> ring
theorem ZeroAndZero.pred_and_pred_absInfty (h : ZeroAndZero X Y) (s) : RFiltration.Pred64 Y.V Y.V' (X.fn203 s) ∧
    RFiltration.Pred64 Y.V Y.V' (X.F (absInftyEqGtOne s)) ∧ RFiltration.Pred64 Y.V Y.V' (X.H (absInftyEqGtCoordFn s)) := by
  obtain ⟨t, hst, hV⟩ := eq_eq7 (a := a) s
  have fr := struct_absInfty hst
  have h6 := (Y.pred_of_opposite_and fr).2 _ (h.pred_and_pred_and fr).1 (h.pred_and_pred_and fr.symm).2.2.1
  have addMulAddAddMulPowAdd := (Y.pred_of_opposite_and fr).2 _ (h.pred_and_pred_and fr).2.2.2 (h.pred_and_pred_and fr.symm).2.1
  rw [← (hV Y).1, ← (hV Y).2] at h6 addMulAddAddMulPowAdd
  exact ⟨Y.opposite7.pred_smul6 (Y.opposite7.pred83 h6 addMulAddAddMulPowAdd) _, h6, addMulAddAddMulPowAdd⟩
private theorem one_div_ge_zero_smul_eq (x : M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  rw [smul_eq_smul, smul_eq_add_smul5, add_halves, one_smul]
theorem one_div_ge_zero_smul_eq2 (X : VecImpCovec a) (s) : X.fn203 s ⊞₂ (1 / 2 : ℝ≥0) • X.V = X.F (absInftyEqGtOne s) ∧
    X.fn203 s ⊞₂ (1 / 2 : ℝ≥0) • X.V' = X.H (absInftyEqGtCoordFn s) := by
  obtain ⟨t, hst, hV⟩ := eq_eq7 (a := a) s
  have fr := struct_absInfty hst
  have o₁ := X.aux482 fr.field160 fr.neZero4
  have o₂ := X.aux482 fr.field158 fr.neZero3
  have k₁ := o₁.aux19 (X.zeroAnd13.pred_and_pred_and fr).2.2.2
  have k₂ := (o₂.aux19 (X.zeroAnd13.pred_and_pred_and fr.symm).2.2.1).symm
  constructor
  · rw [fn203, ← smul_eq_smul, (hV X).1, Struct39.eq442 o₂.symm k₂ k₂, one_div_ge_zero_smul_eq]
  · rw [fn203, ← smul_eq_smul, (hV X).2, eq70 (X.F _), eq70 (X.H (absInftyEqGtCoordFn t)), Struct39.eq442 o₁ k₁ k₁,
      one_div_ge_zero_smul_eq]
theorem Eqv.fn203 (h : Eqv X Y) (s) : X.fn203 s = Y.fn203 s := by
  rw [VecImpCovec.fn203, VecImpCovec.fn203, h.F (absInfty_ne_zero2 s), h.H (isFinCovec_absInfty s)]
private theorem unit_smul_eq_smul_unit (g : GLfin p) (t : ℝ≥0) (x : M.F) : a.unit2 g (t • x) = t • a.unit2 g x := smul_eq_smul42 _ _ t x
private theorem unit_theoremAt_one_zero (X : VecImpCovec a) {m : ℕ} (hm : m ≠ 0) :
    a.unit2 (theoremAtSwapTheorem p 1 m) (X.fn203 (0 : ZMod p)) = (1 / 2 : ℝ≥0) • (X.h m ⊞₂ X.f 0) ∧
      a.unit2 (theoremAtSwapTheorem p 1 m) (X.fn203 OnePoint.infty) = (1 / 2 : ℝ≥0) • (X.f m ⊞₂ X.h 0) := by
  have zero : X.fn203 (0 : ZMod p) = (1 / 2 : ℝ≥0) • (X.h 1 ⊞₂ X.f 0) := by
    change _ • (X.F (e p 0 + (0 : ZMod p) • e p 1) ⊞₂ X.H ((0 : ZMod p) • coordFn p 0 - coordFn p 1)) = _
    rw [eq70, zero_smul, zero_smul, add_zero, zero_sub, ← neg_one_smul (ZMod p),
      X.zModNeZeroImpSmul2 _ _ (neg_ne_zero.2 one_ne_zero)]
  have infty : X.fn203 OnePoint.infty = (1 / 2 : ℝ≥0) • (X.f 1 ⊞₂ X.h 0) := rfl
  simp only [zero, infty, unit_smul_eq_smul_unit, unit_eq_unit8, unit_eq_one2, unit_eq_aux_coordFn, theoremAtSwapTheorem, theoremAt_eq_one_eq, aux_theoremAt_eq_coordFn, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne zero_ne_one hm.symm, and_self]
theorem tendsto_absZero_eq_gt_unit_theoremAt_one (X : VecImpCovec a) (n : ℕ) :
    Tendsto (absZeroEq7 fun l => a.unit2 (theoremAtSwapTheorem p 1 (l + n + 1)) (X.fn203 (0 : ZMod p))) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.f 0)) ∧
    Tendsto (absZeroEq7 fun l => a.unit2 (theoremAtSwapTheorem p 1 (l + n + 1)) (X.fn203 OnePoint.infty)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.h 0)) := by
  have aux25 := fun l => (X.zeroAnd13.pred_and_pred_and (struct_coordFn (l + n).succ_ne_zero.symm)).2.2
  have x2 := X.nrm_absZero_eq_gt_pow_eq_nrm (addRightEmbedding (n + 1))
  simp only [fun l => (X.unit_theoremAt_one_zero (l + n).succ_ne_zero).1, fun l => (X.unit_theoremAt_one_zero (l + n).succ_ne_zero).2]
  exact ⟨tendsto_absZero_eq_gt X.opposite2 (fun l => X.opposite2.aux19 (aux25 l).2) (fun k => (x2 k).2) _,
    tendsto_absZero_eq_gt X.opposite2.symm (fun l => (X.opposite2.aux19 (aux25 l).1).symm) (fun k => (x2 k).1) _⟩
end VecImpCovec

end CoreLib.ModP
