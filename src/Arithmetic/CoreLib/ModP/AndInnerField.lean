module

public import Arithmetic.CoreLib.ModP.ImpGeZeroDivMeasurable
public import Arithmetic.CoreLib.ModP.InnerUnitEqInner

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSAndInner
open MetricCone Convexity VecImpCovec NSAnd3

theorem eq201 {E : Type*} [MetricSpace E] [MetricCone E] {x y : E} (h : nrm x ^ 2 ≤ nrm y ^ 2)
    (h' : nrm y ^ 2 ≤ inner_ x y) : x = y :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [dist_pow_eq_pow_add x y]) (sq_nonneg _)))

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N}
section Sec123
variable {X Y A A' C D T : VecImpCovec a}
theorem predDef4 (h : ZeroAndZero X Y) (i j : ℕ) : Y.PredDefEqv i (X.f j) :=
  h.pred44 (isFinCovec_coordFn i) (by simp) (ne_zero12 j) (by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, by simp⟩, .inl (by simp [hij])])
theorem predDef (h : ZeroAndZero X Y) (i j : ℕ) : Y.PredDefEqv i (X.h j) :=
  h.pred35 (isFinCovec_coordFn i) (by simp) (isFinCovec_coordFn j) (by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, by simp⟩, .inl (by simp [hij.symm])])
theorem inner__eq_zero23 (h : ZeroAndZero X Y) {i j : ℕ} (hij : i ≠ j) : inner_ (X.h i) (Y.f j) = 0 := by
  rw [inner__eq_inner_, h.symm.inner__eq_sub (isFinCovec_coordFn i) (ne_zero12 j)]
  simp [hij]
theorem inner__eq_zero9 (h : ZeroAndZero X Y) {i j : ℕ} (hij : i ≠ j) : inner_ (X.f i) (Y.f j) = 0 := by
  have h₁ := (opposite9 Y j).inner__eq_sub_inner_ (predDef4 h j i)
  rw [inner__eq_inner_, inner__eq_zero23 h.symm hij.symm] at h₁
  exact neg_eq_zero.1 h₁.symm
theorem eq496 (hC : Eq4 A D C) (hT : Eq4 A' D T) (i : ℕ) :
    C.f i ⊞₂ T.h i = A.f i ⊞₂ A'.h i := by
  have o := opposite9 D i
  have mulPowMulAddOne := predDef4 hC.1 i i
  have h6 := predDef hT.1 i i
  rw [f, VecImpCovec.h, hC.F (ne_zero12 i), hT.H (isFinCovec_coordFn i),
    ← o.symm.eq463 (o.pred83 mulPowMulAddOne o.pred87).symm h6.symm, eq70 _ (A'.h i), ← o.eq463 h6 mulPowMulAddOne,
    o.eq528 (o.pred83 h6 mulPowMulAddOne), eq70]
theorem aux480 (h : Eq4 X Y C) (i : HomTov747052DimOf a b) : Eq4 (X.fn266 i) (Y.fn266 i) (C.fn266 i) :=
  ⟨(zeroAnd_iff_zeroAnd2 i).2 h.1, (congrArg i.unit2 h.2.1).trans (eq551 _ _ _ _),
    (congrArg i.unit2 h.2.2).trans (eq551 _ _ _ _)⟩
theorem eq_unit_and_eq (X : VecImpCovec a) (i : HomTov747052DimOf a b) : (X.fn266 i).V = i.unit2 X.V ∧ (X.fn266 i).V' = i.unit2 X.V' :=
  ⟨(eq551 _ _ _ _).symm, (eq551 _ _ _ _).symm⟩
theorem unit_eq_and_unit {d : FintypeSubApp a b} {X' : VecImpCovec b} (h : d.Pred10 X X') : d.unit2 X.V = X'.V ∧ d.unit2 X.V' = X'.V' := by
  have hf := fun i => h.F (ne_zero12 i)
  have hh := fun i => h.H (isFinCovec_coordFn i)
  constructor
  · rw [V, V, f, f, f, f, hf, hf]
    exact unit_eq_unit14 d.toFintypeSubImp (by rw [X.inner_ZeroOneEqZero]; exact (hf 0 ▸ hf 1 ▸ X'.inner_ZeroOneEqZero).le)
  · rw [V', V', VecImpCovec.h, VecImpCovec.h, VecImpCovec.h, VecImpCovec.h, hh, hh]
    exact unit_eq_unit14 d.toFintypeSubImp (by rw [X.inner_CoordFnZeroCoordFnOne]; exact (hh 0 ▸ hh 1 ▸ X'.inner_CoordFnZeroCoordFnOne).le)
end Sec123

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : VecImpCovec a} (B : MeasureFinIsFiniteMeasureSuppIco X)
def AndInner_ (i : ℕ) (u : M.F) : Prop := ∀ δ, (B.field44 δ).PredDefEqv i u ∧ inner_ u ((B.field44 δ).f i) = 0
variable {B} {i j : ℕ} {u v : M.F}
theorem AndInner_.inner__field_eq_zero2 (h : AndInner_ B i u) (δ) : inner_ u ((B.field44 δ).h i) = 0 := by
  rw [(opposite9 _ i).inner__eq_sub_inner_ (h δ).1, (h δ).2, neg_zero]
theorem AndInner_.box (h : AndInner_ B i u) (h' : AndInner_ B i v) : AndInner_ B i (u ⊞₂ v) := fun δ =>
  ⟨(opposite9 _ i).pred83 (h δ).1 (h' δ).1, by
    rw [inner__eq_inner_, (opposite9 _ i).inner__eq_inner__add_inner_2 (h δ).1 (h' δ).1, inner__eq_inner_ _ u, inner__eq_inner_ _ v, (h δ).2, (h' δ).2, add_zero]⟩
theorem AndInner_.smul (h : AndInner_ B i u) (t : ℝ≥0) : AndInner_ B i (t • u) := fun δ =>
  ⟨(opposite9 _ i).pred_smul6 (h δ).1 t, by rw [inner__smul_eq_mul_inner_, (h δ).2, mul_zero]⟩
theorem andInner_field2 (B : MeasureFinIsFiniteMeasureSuppIco X) (γ) (h : j ≠ i) : AndInner_ B i ((B.field44 γ).f j) := fun δ =>
  ⟨predDef4 (B.zeroAnd11 γ δ) i j, inner__eq_zero9 (B.zeroAnd11 γ δ) h⟩
theorem andInner_field (B : MeasureFinIsFiniteMeasureSuppIco X) (γ) (h : j ≠ i) : AndInner_ B i ((B.field44 γ).h j) := fun δ =>
  ⟨predDef (B.zeroAnd11 γ δ) i j, inner__eq_zero23 (B.zeroAnd11 γ δ) h⟩
theorem andInner2 (B : MeasureFinIsFiniteMeasureSuppIco X) (γ γ') (h : j ≠ i) : AndInner_ B i (B.fn162 γ γ' j) :=
  (andInner_field2 B γ h).box (andInner_field B γ' h)
theorem AndInner_.fn162 (h : AndInner_ B i u) (γ γ') :
    RFiltration.Pred64 (B.fn162 γ γ' i) (B.fn162 γ' γ i) u ∧ inner_ u (B.fn162 γ γ' i) = 0 := by
  have ge : ∀ δ δ', 0 ≤ inner_ u (B.fn162 δ δ' i) := fun δ δ' => by
    simpa only [(h δ).2, h.inner__field_eq_zero2 δ', add_zero, MeasureFinIsFiniteMeasureSuppIco.fn162] using inner__add_inner__inner_ u ((B.field44 δ).f i) ((B.field44 δ').h i)
  have le := (B.opposite17 γ γ' i).inner__inner__le u
  exact ⟨(B.opposite17 γ γ' i).pred18 (add_nonneg (ge _ _) (ge _ _)), by linarith [ge γ γ', ge γ' γ]⟩
theorem defFact_one_one (B : MeasureFinIsFiniteMeasureSuppIco X) (γ : ImpGeZeroDivMeasurable (p := p)) (i : ℕ) :
    (B.field44 γ.defFactPrime).f i ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.field44 γ).h i = B.fn162 γ.defEqSmulAdd γ.smulAddOne i := by
  have hs := (B.smul ((p + 1) / 2) γ (γ.smul ((p + 1) / 2)) fun _ => rfl).H (isFinCovec_coordFn i)
  rw [VecImpCovec.h, ← smul_eq_smul19, ← hs]
  refine eq496 (D := B.field44 (γ.defFactPrime.defEqZeroEq γ.defEqSmulAdd)) (B.add _ _ _ fun μ => ?_) (B.add _ _ _ fun μ => ?_) i
  · exact (add_tsub_cancel_of_le (tsub_le_self : γ.defEqSmulAdd.1 μ ≤ γ.defFactPrime.1 μ)).symm
  · change _ = _ - _ + (_ - (_ - _))
    rw [tsub_tsub_eq_min, min_comm, tsub_add_min]
theorem unit_theoremAt_zero_one (B : MeasureFinIsFiniteMeasureSuppIco X) (γ γ') : a.unit2 (theoremAtSwapTheorem p 0 1) (B.fn162 γ γ' 1) = B.fn162 γ γ' 0 := by
  rw [MeasureFinIsFiniteMeasureSuppIco.fn162, unit_eq_unit11, gLfinNeZeroImpUnit _ _ _ (ne_zero12 1), gLfinImpUnit _ _ _ (isFinCovec_coordFn 1), theoremAt_one_eq_swap,
    show _ ∘ₗ _ = _ from aux_theoremAt_coordFn_eq_coordFn_swap 0 1 1, Equiv.swap_apply_right, MeasureFinIsFiniteMeasureSuppIco.fn162]

end CoreLib.ModP.NSAndInner
