module

public import Arithmetic.CoreLib.ModP.UnitTheoremGSuccSuccEq
public import Arithmetic.CoreLib.ModP.Eqv2
import Arithmetic.CoreLib.ModP.EqvAndAppUnit
import Arithmetic.CoreLib.ModP.DimOfOneEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {a₂ : SysAction (GLfin p) N}
open VecImpCovec
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem struct_and_pred (O : Struct25 K (GLfin p)) {ι : Type} (𝒢 : ι → VecImpCovec O.a)
    (h : ∀ i k, ZeroAndZero (𝒢 i) (𝒢 k)) :
    ∃ (O₁ s3 : Struct25 K (GLfin p)) (d : FintypeSubApp O.a O₁.a) (j : HomTov747052DimOf s3.a O₁.a) (f3 : ι → VecImpCovec s3.a),
      Struct3 s3.a ∧ ∀ i, d.Pred10 (𝒢 i) ((f3 i).fn266 j) := by
  obtain ⟨O₁, d, pred5, min⟩ := dimOf_trans_tow976979_eq O (fun i => (𝒢 i).f 0) (fun i => (𝒢 i).h 0) fun i => (𝒢 i).opposite2
  let f4 : ι → VecImpCovec O₁.a := fun i => (𝒢 i).map d (pred5 i)
  have h₁ : ∀ i k, ZeroAndZero (f4 i) (f4 k) := fun i k =>
    ((pred_map2 d (pred5 i)).zeroAnd11 (pred_map2 d (pred5 k)) (h i k)).1
  obtain ⟨s3, j, f3, eqv, cl, gen⟩ := eqv_and_app_unit O₁ f4
  refine ⟨O₁, s3, d, j, f3, fun u hu => ?_, eqv⟩
  have fix : ∀ g, O₁.a.unit2 g (j.unit2 u) = j.unit2 u := fun g => by rw [← j.unit_eq_unit16, hu]
  obtain ⟨O₂, c, V', eq53, -⟩ := oppositeInner_tow976979_and_unit_eq O₁ (j.unit2 u) fix
  have statement_eq := min O₂ c fun i => (opposite_unit_and_pred_unit_and_pred eq53 (pred5 i) fun t =>
    pred_zero11 (fun k => h₁ k i) (cl (u.step t)) fun g => congrArg (RFiltration.step · t) (fix g)).1
  let 𝒰 : Set (s3.M.Sub Unit) := {S | j.hom.app Unit S ∈ Set.range (d.eq53 Unit)}
  have top : ⊤ ∈ 𝒰 := ⟨⊤, (d.top_eq Unit).trans j.hom.app_top_eq_top.symm⟩
  have h6 : ∀ κ [Fintype κ], s3.M.exists2 𝒰 κ = Set.univ := fun κ _ => by
    refine Set.eq_univ_of_univ_subset ((gen κ).ge.trans (FinSystem.aux333 ?_))
    rintro S ⟨i, t, ⟨v, -, e⟩ | ⟨φ, -, e⟩⟩
    exacts [⟨_, e.symm⟩, ⟨_, e.symm⟩]
  obtain ⟨φ, hφ⟩ := app_eq3 (j.eq54.trans c).toFintypeSubImp top h6 fun m n t A hA => by
    choose B hB using hA
    have e := congrFun statement_eq ⟨m, n, t, B⟩
    simp only [dimOfOneEq, FintypeSubApp.trans, OrderHom.comp_coe, Function.comp_apply, hB] at e
    rw [← j.dimOf, FinSystem.app_iSup_sub_eq]
    simp only [LatticeSystem.Hom.app_along_eq_app]
    exact e
  have dimOf : ∀ κ [Fintype κ] (A : s3.M.Sub κ), FinSystem.dimOf (M := O₂.M) (φ.app κ A) = FinSystem.dimOf A :=
    fun κ _ A => by rw [hφ, FinSystem.FintypeSubImp.dimOfEqDimOf]
  have unit2 : ∀ x, FinSystem.fn101 φ (dimOf Unit) x = c.unit2 (j.unit2 x) := fun x => RFiltration.ext (funext fun t => hφ Unit _)
  exact ⟨O₂.M, φ, dimOf, V', unit2 u ▸ eq53.opposite2, fun x => unit2 u ▸ unit2 x ▸ eq53.pred5 _⟩
set_option linter.unusedVariables false in
theorem Imp2.inner__zero_unit_theoremAt (hM : M.totalOf = 1) (hc : Struct3 a) {X : VecImpCovec a} {ε ε' : ℝ} (Φ : Imp2 X ε) (hΦ : Φ.Pred ε)
    (Ψ : Imp2 X.aux44 ε') : inner_ Φ.zero5 (a.unit2 (theoremAtSwapTheorem p 0 1) Ψ.zero5) ≤ ε * nrm Ψ.zero5 := by
  have hw := Ψ.unit_theoremG_succSucc_zero_eq_zero
  refine (inner__unit_theoremAt_zero hw Φ.unit_theoremG_succSucc_zero5).trans ((Φ.inner__zero_le_mul hc hΦ (unit_eq_gt_unit_theoremAt_zero_eq hw)).trans ?_)
  exact mul_le_mul_of_nonneg_left ((existsImp_eq_gt_unit hw).nrm_le_nrm_zero.trans_eq (nrm_eq_nrm16 _ _ _))
    ((abs_nonneg _).trans Φ.norm)

end CoreLib.ModP
