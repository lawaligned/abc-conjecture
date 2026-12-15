module

public import Arithmetic.CoreLib.ModP.MulAddModP
public import Arithmetic.CoreLib.ProjLine.TheoremSubUnit
import Arithmetic.CoreLib.ModP.ImpSubUnitMulActionSmul
import Arithmetic.CoreLib.ModP.DimOfTheoremLe
import Arithmetic.CoreLib.ModP.DefMulEqTheoremSubTop
import Arithmetic.CoreLib.ModP.PredTheoremCarrier

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity ProjLine Matrix
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K}

omit [Infinite K] in
theorem ImpIdem.aux497 (S : ImpIdem M) : ∃ S' : SpecialLinearGroupFinImp M, S'.toImpIdem = S := by
  obtain ⟨ρ, hu, fn94, ht⟩ := S.eq103
  exact ⟨⟨S, ρ, fun α => congrArg _ (hu α), fun β => congrArg _ (fn94 β), fun t => congrArg _ (ht t)⟩, rfl⟩
theorem ImpIdem.and_and4 (S : ImpIdem M) {ε : ℝ} (hε : 0 < ε) : ∃ (O : M.Sub Unit) (n : ℕ), S.Pred O ∧
    FinSystem.dimOf O ≤ ε ∧ S.toImpIdemMulEqNe.iSupGeDef n ≤ O ∧ S.toImpIdemMulEqNe.ltLt (-n) ≤ O := by
  obtain ⟨N, hN⟩ := S.dimOf_theorem_le hε
  exact ⟨S.theorem3 N, N, S.pred_theorem N, hN, S.iSup_le_theorem N, S.ltLt_sub_le_theorem N⟩
namespace SpecialLinearGroupFinImp
variable (S : SpecialLinearGroupFinImp M)
omit [Infinite K]
theorem stab_one {T : M.Sub Unit} (h : S.Pred T) (g : SpecialLinearGroup (Fin 2) K) : Stab (S.ρ g).1 T := by
  have hg : g ∈ Subgroup.closure (Set.range (oneZeroOne (A := K)) ∪ Set.range oneZeroOneDet_fin_twoDef) :=
    closure_range_oneZero_eq (A := K) ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨α, rfl⟩ | ⟨β, rfl⟩
    · exact S.oneZeroOneEq2 α ▸ h.stab4 α
    · exact S.oneZeroOneEq β ▸ h.stab5 β
  | one => simpa using Stab.one_one T
  | mul g g' _ _ hg hg' => simpa using hg.mul hg'
  | inv g _ hg => simpa only [map_inv] using hg.inv2
theorem defMul_zero_eq_eqEq : S.defMulAddField (0 : K) = S.toImpIdemMulEqNe.eqEq14 :=
  theoremCarrier_eq fun _ => ((S.oneZeroOneEq2 0).trans S.signEq_tow067741_one.zero_eq6).symm ▸ Stab.one_one _
theorem defMul_infty_eq : S.defMulAddField OnePoint.infty = S.toImpIdemMulEqNe.w' := by
  have hu : ∀ α, S.ρ (oneZeroOne α) = S.eq62 α := fun α => Units.ext (S.oneZeroOneEq2 α)
  have fn94 : ∀ β, S.ρ (oneZeroOneDet_fin_twoDef β) = S.add2 β := fun β => Units.ext (S.oneZeroOneEq β)
  have e : S.ρ (elimZeroSub OnePoint.infty) = mul7 S.eq62 S.add2 1 := by simp only [elimZero_eq_infty_eq, mul7, map_mul, hu, fn94]
  refine RFiltration.ext (funext fun a => ?_)
  rw [defMulAddField, theoremCarrier_step_eq_step, e]
  exact congrFun (S.mul_add_smul_eq_ltLt one_ne_zero) _
theorem defMul_one_step_eq (a : ℝ) : (S.defMulAddField (1 : K)).step a = (S.toImpIdemMulEqNe.iSupGeDef ⌈a - 1 / 2⌉).mapEnd (S.u 1) := by
  rw [defMulAddField, theoremCarrier_step_eq_step, ← S.oneZeroOneEq2]
  rfl
theorem theoremCarrier_eqEq_eq_defMul (g : SpecialLinearGroup (Fin 2) K) : theoremCarrierTheoremCarrierEq (S.ρ g) S.toImpIdemMulEqNe.eqEq14 = S.defMulAddField (div2 (g 0 0) (g 1 0)) := by
  obtain ⟨t, β, e⟩ := eq_invZero_mul_oneZero _ (elimZero_div_zero_one g)
  have fix : theoremCarrierTheoremCarrierEq (S.ρ (invZeroDet_fin_two t * oneZeroOneDet_fin_twoDef β)) S.toImpIdemMulEqNe.eqEq14 = S.toImpIdemMulEqNe.eqEq14 := theoremCarrier_eq fun a => by
    rw [map_mul, Units.val_mul, S.invZeroOneEq, S.oneZeroOneEq]
    exact (S.toImpIdemMulEqNe.stab_aux _ _).mul ((S.leImp30 β).fn26 _)
  rw [defMulAddField, ← congrArg (theoremCarrierTheoremCarrierEq (S.ρ (elimZeroSub _))) fix, ← theoremCarrier_mul_eq_theoremCarrier, ← map_mul, ← e, mul_inv_cancel_left]
private theorem aux382 {s s' : OnePoint K} (h : s ≠ s') : ∃ g : SpecialLinearGroup (Fin 2) K,
    S.defMulAddField s = theoremCarrierTheoremCarrierEq (S.ρ g) S.toImpIdemMulEqNe.eqEq14 ∧ S.defMulAddField s' = theoremCarrierTheoremCarrierEq (S.ρ g) S.toImpIdemMulEqNe.w' := by
  obtain ⟨g, rfl, rfl⟩ := div_zero_one_zero h
  refine ⟨g, (S.theoremCarrier_eqEq_eq_defMul g).symm, ?_⟩
  have e := S.theoremCarrier_eqEq_eq_defMul (g * elimZeroSub OnePoint.infty)
  rw [map_mul, theoremCarrier_mul_eq_theoremCarrier, ← defMulAddField, S.defMul_infty_eq] at e
  simpa [elimZero_eq_infty_one, Matrix.mul_apply, Fin.sum_univ_two] using e.symm
theorem opposite_defMul {s s' : OnePoint K} (h : s ≠ s') : RFiltration.Opposite (S.defMulAddField s) (S.defMulAddField s') := by
  obtain ⟨g, e, e'⟩ := S.aux382 h
  rw [e, e']
  exact opposite_theoremCarrier _ S.toImpIdemMulEqNe.opposite_eqEq
theorem pred_defMul {T : M.Sub Unit} (hT : S.Pred T) {s s' : OnePoint K} (h : s ≠ s') :
    RFiltration.Pred37 (S.defMulAddField s) (S.defMulAddField s') T := by
  obtain ⟨g, e, e'⟩ := S.aux382 h
  rw [e, e']
  exact pred_theoremCarrier (S.stab_one hT g) ((S.toImpIdemMulEqNe.pred_iff2 T).2 hT.1)
theorem aux420 {O : M.Sub Unit} (hO : S.Pred O) {n : ℕ} (h₁ : S.toImpIdemMulEqNe.iSupGeDef n ≤ O) (h₂ : S.toImpIdemMulEqNe.ltLt (-n) ≤ O) :
    ∃ S' : SpecialLinearGroupFinImp (fn148 ⊤ O le_top), S'.toImpIdemMulEqNe.Pred23 n ∧ (∀ s, S'.defMulAddField s = theoremSubUnit ⊤ O le_top (S.defMulAddField s)) ∧
      ∀ T, S.Pred T → S'.Pred (eq52 ⊤ O le_top Unit T) :=
  ⟨S.fn147 hO (S.stab_one hO), S.toImpIdemMulEqNe.pred59 hO.1 h₁ h₂, S.defMul_eq_theoremSub_top hO _, fun _ => hO.fn147⟩
end SpecialLinearGroupFinImp
end CoreLib.ModP
