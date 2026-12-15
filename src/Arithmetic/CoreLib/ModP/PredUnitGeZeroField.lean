module

public import Arithmetic.CoreLib.ModP.StructSmulConst
import Arithmetic.CoreLib.ModP.InnerUnitEqInner

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSEqEq
open MetricCone Convexity

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open VecImpCovec NSAnd3

theorem unit_smul_eq_unit_smul_unit {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N} (d : FintypeSubApp a b) {x x' z : M.F}
    (h : RFiltration.Opposite (d.unit2 x) (d.unit2 x')) (hz : RFiltration.Pred64 x x' z) (t : ℝ≥0) :
    d.unit2 (z ⊞₂ t • x) = d.unit2 z ⊞₂ t • d.unit2 x := by
  simp only [FintypeSubApp.unit2]
  rw [unit_eq_unit14, unit_smul_eq_smul3]
  rw [unit_smul_eq_smul3, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, (pred_unit_and_inner_ d.toFintypeSubImp h hz).2.1]

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
structure EqEq (σ : Struct47 K p) (l : ℝ≥0) (Φ : Imp2 (l • σ.X) 0) (u : σ.S.src.M.F) : Prop where
  zeroLt11 : ZeroLtAndAbsEq p σ.B.m l
  zero5 : σ.S.d.unit2 Φ.zero5 = σ.B.fn162 (ImpGeZeroDivMeasurable.const l).smulAddOne (ImpGeZeroDivMeasurable.const l).defEqSmulAdd 0
  unitEqConst : σ.S.d.unit2 u = σ.B.fn162 (ImpGeZeroDivMeasurable.const l).defEqSmulAdd (ImpGeZeroDivMeasurable.const l).smulAddOne 0
  fixed : ∀ g, σ.S.src.a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) u = u
  aux25 : σ.X.PredDefEqv 0 u
def geZeroAdd {σ : Struct47 K p} (l : ℝ≥0) (u : σ.S.src.M.F) : σ.S.src.M.F := u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0

set_option linter.unusedSectionVars false
namespace EqEq
variable {σ : Struct47 K p} {l : ℝ≥0} {Φ : Imp2 (l • σ.X) 0} {u : σ.S.src.M.F} (h : EqEq σ l Φ u)
include h
theorem opposite_unit_zero_unit : RFiltration.Opposite (σ.S.d.unit2 Φ.zero5) (σ.S.d.unit2 u) := by
  rw [h.zero5, h.unitEqConst]
  exact σ.B.opposite17 _ _ 0
theorem smul_predDef_zero : (l • σ.X).PredDefEqv 0 u := (opposite9 σ.X 0).pred_smul7 h.aux25 l
omit h in
theorem smul_predDef_zero2 (Φ : Imp2 (l • σ.X) 0) : (l • σ.X).PredDefEqv 0 Φ.zero5 :=
  (opposite9 _ 0).pred83 (Imp2.Def4.pred_lmapDomain_succSucc_and_of_predDef_zero Φ Φ.aux25).1 ((opposite9 _ 0).pred_smul6 (opposite9 _ 0).pred81 _)
theorem unit_theoremG_succSucc_geZero (g : GLfin p) : σ.S.src.a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) (geZeroAdd l u) = geZeroAdd l u := by
  rw [geZeroAdd, unit_eq_unit11, NSAnd3.smul_eq_smul40, h.fixed, unit_theoremG_succSucc_zero3]
theorem opposite_unit_geZero : RFiltration.Opposite (σ.S.d.unit2 Φ.b) (σ.S.d.unit2 (geZeroAdd l u)) := by
  have o : RFiltration.Opposite (σ.S.d.unit2 ((l • σ.X).f 0)) (σ.S.d.unit2 ((l • σ.X).h 0)) := (σ.struct_smul_const l).Pred33.pred5
  rw [← Φ.zero_ge_zero_add, geZeroAdd, unit_smul_eq_unit_smul_unit _ o (smul_predDef_zero2 Φ), unit_smul_eq_unit_smul_unit _ o.symm h.smul_predDef_zero.symm]
  exact (o.smul _).box h.opposite_unit_zero_unit (o.pred_smul7 (pred_unit_and_inner_ _ o (smul_predDef_zero2 Φ)).1 _)
    (o.pred_smul7 (pred_unit_and_inner_ _ o h.smul_predDef_zero).1 _)
theorem opposite_geZero : RFiltration.Opposite Φ.b (geZeroAdd l u) := opposite12 σ.S.d.toFintypeSubImp h.opposite_unit_geZero
theorem pred_unit_geZero_field (δ : ImpGeZeroDivMeasurable) : RFiltration.Pred64 (σ.S.d.unit2 Φ.b) (σ.S.d.unit2 (geZeroAdd l u)) ((σ.B.field44 δ).f 1) := by
  have o := opposite9 (σ.B.field44 δ) 1
  have Pred33 := (σ.struct_smul_const l).Pred33
  have kf : ∀ γ, (σ.B.field44 δ).PredDefEqv 1 ((σ.B.field44 γ).f 0) := fun γ =>
    (σ.B.zeroAnd11 γ δ).pred44 (isFinCovec_coordFn 1) (by simp) (ne_zero12 0) (.inl (by simp))
  have h6 : ∀ γ, (σ.B.field44 δ).PredDefEqv 1 ((σ.B.field44 γ).h 0) := fun γ => (σ.B.zeroAnd11 γ δ).predDef3 _ zero_ne_one
  refine (pred_and_pred2 h.opposite_unit_geZero o ?_ ?_).1
  · rw [← Φ.zero_ge_zero_add, unit_smul_eq_unit_smul_unit _ Pred33.pred5 (smul_predDef_zero2 Φ), h.zero5, ← Pred33.1]
    exact o.pred83 (o.pred83 (kf _) (h6 _)) (o.pred_smul6 (kf _) _)
  · rw [geZeroAdd, unit_smul_eq_unit_smul_unit _ Pred33.pred5.symm h.smul_predDef_zero.symm, h.unitEqConst, ← Pred33.2]
    exact o.pred83 (o.pred83 (kf _) (h6 _)) (o.pred_smul6 (h6 _) _)
theorem pred_geZero_one_and {G : VecImpCovec σ.S.src.a} (hc : ZeroAndZero σ.X G) (hG : Φ.Def4 G 0) (hu : G.PredDefEqv 1 u) :
    RFiltration.Pred64 Φ.b (geZeroAdd l u) (G.f 1) ∧ RFiltration.Pred64 Φ.b (geZeroAdd l u) (G.h 1) := by
  have hc' : ZeroAndZero (l • σ.X) G := by simpa only [VecImpCovec.one_ge_zero_smul] using hc.smul l 1
  have o := opposite9 G 1
  exact pred_and_pred2 h.opposite_geZero o (Φ.predDef_add_one_and hc' (hG 2 le_rfl) 0).1
    (o.pred83 hu (o.pred_smul6 (hc'.predDef3 G zero_ne_one) _))
theorem pred_geZero_and_zero {z : σ.S.src.M.F} (hf : inner_ z ((l • σ.X).f 0) = 0) (hh : inner_ z ((l • σ.X).h 0) = 0)
    (h₁ : 0 ≤ inner_ z Φ.zero5) (h₂ : 0 ≤ inner_ z u) : RFiltration.Pred64 Φ.b (geZeroAdd l u) z ∧ 0 ≤ inner_ z (geZeroAdd l u) := by
  have h₃ := inner__add_inner__inner_ z Φ.zero5 ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).f 0)
  have h₄ := inner__add_inner__inner_ z u ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0)
  rw [Φ.zero_ge_zero_add, inner__smul_eq_mul_inner_2, hf, mul_zero, add_zero] at h₃
  rw [inner__smul_eq_mul_inner_2, hh, mul_zero, add_zero] at h₄
  exact ⟨h.opposite_geZero.pred18 (add_nonneg (h₁.trans h₃) (h₂.trans h₄)), h₂.trans h₄⟩

theorem eq564 {T : Struct62 K (GLfin p)} (E : Ext (σ.S.eq52 (theoremGLfinOne p succSucc_injectiveTheorem)) T)
    {c : FintypeSubApp (σ.S.src.a.comp (theoremGLfinOne p succSucc_injectiveTheorem)) T.src.a} (hc : FinSystem.OppositeInner_Eq c.toFintypeSubImp Φ.b (E.i.unit2 (geZeroAdd l u)))
    (hd : ∀ x, inner_ (σ.S.d.unit2 x) (σ.S.d.unit2 Φ.b) ≤ inner_ x Φ.b →
      RFiltration.Pred64 (σ.S.d.unit2 Φ.b) (σ.S.d.unit2 (geZeroAdd l u)) (σ.S.d.unit2 x) → T.d.unit2 (c.unit2 x) = E.i'.unit2 (σ.S.d.unit2 x)) :
    T.d.unit2 (c.unit2 Φ.H₀ ⊞₂ E.i.unit2 (geZeroAdd l u)) = E.i'.unit2 ((σ.B.field44 (ImpGeZeroDivMeasurable.const l).defFactPrime).f 1) := by
  obtain ⟨-, split, prod, -⟩ := σ.aux439 h.zeroLt11 Φ
  have o := h.opposite_unit_geZero
  have x2 := h.pred_unit_geZero_field (ImpGeZeroDivMeasurable.const l).defFactPrime
  have addMulAddAddMulPowAdd : RFiltration.Pred64 (σ.S.d.unit2 Φ.b) (σ.S.d.unit2 (geZeroAdd l u)) (σ.S.d.unit2 Φ.H₀) :=
    split ▸ o.pred83 o.pred87 x2
  have e₁ := hd _ prod.le addMulAddAddMulPowAdd
  have e₂ : T.d.unit2 (E.i.unit2 (geZeroAdd l u)) = E.i'.unit2 (σ.S.d.unit2 (geZeroAdd l u)) := E.comm _
  have h8 : inner_ (T.d.unit2 (c.unit2 Φ.H₀)) (T.d.unit2 (E.i.unit2 (geZeroAdd l u))) = inner_ (c.unit2 Φ.H₀) (E.i.unit2 (geZeroAdd l u)) := by
    rw [e₁, e₂, HomTov747052DimOf.unit2, HomTov747052DimOf.unit2, inner__eq_inner_15, o.inner__eq_sub_inner_ addMulAddAddMulPowAdd, prod]
    exact ((hc.opposite2.inner__eq_sub_inner_ (hc.pred5 _)).trans (congrArg _ (hc.inner__eq _))).symm
  refine (unit_eq_unit14 T.d.toFintypeSubImp h8.le).trans ?_
  change T.d.unit2 _ ⊞₂ T.d.unit2 _ = _
  rw [e₁, e₂, HomTov747052DimOf.unit2, HomTov747052DimOf.unit2, ← eq551, split, eq70 (σ.S.d.unit2 Φ.b), o.eq528 x2]
  rfl

theorem zero13 : ∃ (T : Struct62 K (GLfin p)) (E : Ext (σ.S.eq52 (theoremGLfinOne p succSucc_injectiveTheorem)) T) (Q : Zero2 T.src.a),
    (∀ v ≠ 0, T.d.unit2 (Q.F v) = E.i'.unit2 ((σ.B.field44 (ImpGeZeroDivMeasurable.const l).defFactPrime).F (lmapDomainDefCovec succSucc_injectiveTheorem v))) ∧
    (p ^ 2 + 1) * nrm (Q.F (e p 0)) ^ 2 ≤ fn233 (fun s => Q.F (absInftyEqGtOne s)) ^ 2 ∧
    (∀ G, ZeroAndZero σ.X G → Φ.Def4 G 0 → G.PredDefEqv 1 u → Q.Def4 ((G.eq52 succSucc_injectiveTheorem).fn266 E.i)) ∧
    ∀ z, inner_ z ((l • σ.X).f 0) = 0 → inner_ z ((l • σ.X).h 0) = 0 → 0 ≤ inner_ z Φ.H₀ → 0 ≤ inner_ z Φ.zero5 → 0 ≤ inner_ z u →
      0 ≤ inner_ (E.i.unit2 z) (Q.F (e p 0)) := by
  obtain ⟨T, E, c, hc, statement_eq, hd⟩ :=
    unit_eq_unit_of_exists_struct (σ.S.eq52 (theoremGLfinOne p succSucc_injectiveTheorem)) Φ.b (geZeroAdd l u) h.opposite_unit_geZero Φ.unit_theoremG_succSucc_eq2 h.unit_theoremG_succSucc_geZero
  obtain ⟨Q, hQ, -, star, -, hG⟩ := Φ.zero13 σ.S.src.one (σ.aux439 h.zeroLt11 Φ).1.le c hc fun g => by
    rw [← E.i.unit_eq_unit16, SysAction.comp_unit_eq_unit, h.unit_theoremG_succSucc_geZero]
  refine ⟨T, E, Q, fun v fn94 => ?_, star, fun G hc' hK hu => ?_, fun z hf hh h₀ h₁ h₂ => ?_⟩
  · obtain ⟨g, rfl⟩ := eq421 fn94
    rw [← Q.gLfinNeZeroImpUnit g _ (ne_zero12 0), T.d.unit_eq_unit16, hQ, h.eq564 E hc hd, ← E.i'.unit_eq_unit16, SysAction.comp_unit_eq_unit, unit_theoremG_succSucc_add _ g 0]
  · obtain ⟨G', Pred33, aux25⟩ := hG G hK
    obtain ⟨kf, h6⟩ := h.pred_geZero_one_and hc' hK hu
    have h8 : c.unit2 ((G.eq52 succSucc_injectiveTheorem).f 0) = E.i.unit2 ((G.eq52 succSucc_injectiveTheorem).f 0) := statement_eq _ (by rwa [eq436])
    have h9 : c.unit2 ((G.eq52 succSucc_injectiveTheorem).h 0) = E.i.unit2 ((G.eq52 succSucc_injectiveTheorem).h 0) := statement_eq _ (by rwa [eq459])
    rwa [Zero2.Def4, PredDefEqv, PredDefEqv, Pred33.1, Pred33.2, h8, h9] at aux25
  · obtain ⟨h10, h₃⟩ := h.pred_geZero_and_zero hf hh h₁ h₂
    rw [hQ]
    refine le_trans (add_nonneg ?_ ?_) (inner__add_inner__inner_ _ _ _)
    · rw [← statement_eq z h10]
      exact h₀.trans (inner__le_inner__unit3 c.toFintypeSubImp _ _)
    · rwa [HomTov747052DimOf.unit2, HomTov747052DimOf.unit2, inner__eq_inner_15]
end EqEq

end CoreLib.ModP.NSEqEq
