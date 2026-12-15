module

public import Arithmetic.CoreLib.ModP.NrmFieldConstDefFact
public import Arithmetic.CoreLib.ModP.PredLmapDomainSuccSuccAndOfPredDefZero
public import Arithmetic.CoreLib.ModP.InnerIndicFieldEq
import Arithmetic.CoreLib.RFiltration.InnerIndicStepEqInnerIndicStep

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSMemIcoOne
open MetricCone Convexity VecImpCovec

theorem inner__eq_zero2 {L : Type*} [ValLattice L] {x y : RFiltration L} (h : ∀ t, inner_ (RFiltration.indic (x.step t)) y = 0)
    (hy : y.average = 0) : inner_ x y = 0 := by
  simp [RFiltration.inner__eq_inner__indic_step_sub x y, h, hy]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N} {Y : VecImpCovec a} (Φ : Imp2 Y 0)
def hat : M.F := Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
theorem struct_zero2 : Struct39 (Y.f 0) (Y.h 0) Φ.H₀ := by
  have h₁ := Φ.aux25 0 (by norm_num)
  have h₂ := Y.opposite2.inner__inner__le Φ.H₀
  rw [sub5] at h₁
  exact le_antisymm h₂ (by linarith)
theorem add_one_pow_mul : ((p : ℝ) + 1) ^ 2 * nrm (hat Φ) ^ 2 = (p + 1) ^ 2 * Y.fn109 -
    2 * p * (p + 1) * ((p + 1) * nrm (Y.f 0) ^ 2 / 2 + Φ.g) + p ^ 2 * nrm (Y.f 0) ^ 2 := by
  have h : inner_ Φ.H₀ (Y.h 0) = -inner_ Φ.H₀ (Y.f 0) := eq_neg_of_add_eq_zero_right (struct_zero2 Φ)
  rw [hat, nrm_pow_eq_nrm_pow_add_nrm, Φ.nrm_pow_eq2, nrm_smul_eq_mul_nrm, inner__smul_eq_mul_inner_2, h, Y.nrm_eq_nrm6 (isFinCovec_coordFn 0), Imp2.g]
  push_cast
  field_simp
  ring
theorem unit_theoremG_succSucc_theoremOne (s : OnePoint (ZMod p)) :
    a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem (theoremOnePointZMod s)) (hat Φ) = Φ.H (absInftyEqGtOne s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0 := by
  have h₁ := Φ.gLfinImpUnit (theoremOnePointZMod s) _ (ne_zero12 0)
  have h₂ := Y.gLfinImpUnit (theoremGLfinOne p succSucc_injectiveTheorem (theoremOnePointZMod s)) _ (isFinCovec_coordFn 0)
  rw [theoremOne_one_zero_eq] at h₁
  rw [show _ ∘ₗ _ = _ from aux_theoremG_coordFn_eq succSucc_injectiveTheorem (theoremOnePointZMod s) (n := 0) (by simp)] at h₂
  rw [← h₁]
  conv_rhs => rw [h, ← h₂]
  rw [hat, SysAction.unit2, eq551, smul_eq_smul42]
  rfl

variable {d : FintypeSubApp a b} {Y' : VecImpCovec b} (hY : d.Pred10 Y Y')
include hY
theorem inner__unit_eq_inner__unit {u : N.F} (hu : RFiltration.Pred64 (Y'.f 0) (Y'.h 0) u) (h0 : inner_ u (Y'.h 0) = 0) :
    inner_ (d.unit2 (hat Φ)) u = inner_ (d.unit2 Φ.H₀) u := by
  have h₁ := pred_unit_and_inner_ d.toFintypeSubImp hY.pred5 ((Y.opposite2.eq_pred_iff _).2 (struct_zero2 Φ))
  have h₂ : d.unit2 (hat Φ) = d.unit2 Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y'.h 0 := by
    rw [hY.2, hat, FintypeSubApp.unit2, unit_eq_unit14, unit_smul_eq_smul3]
    · rfl
    · rw [unit_smul_eq_smul3, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, h₁.2.2]
  have h₃ : RFiltration.Pred64 (Y'.f 0) (Y'.h 0) (d.unit2 Φ.H₀) := by rw [hY.1, hY.2]; exact h₁.1
  have opposite2 : Y'.h 0 ⊞₂ Y'.f 0 = 0 := (eq70 _ _).trans Y'.opposite2
  rw [inner__eq_inner_, h₂, Struct39.inner__add_inner__inner_ (smul_zero2 opposite2 _) ((Struct39.symm ((Y'.opposite2.eq_pred_iff _).1 h₃)).smul8 _)
    ((Struct39.symm ((Y'.opposite2.eq_pred_iff _).1 hu)).smul8 _), inner__smul_eq_mul_inner_2, h0, mul_zero, add_zero, inner__eq_inner_]
theorem inner__unit_add_one_eq_inner__unit {W : VecImpCovec b} (hW : ZeroAndZero W Y') (i : ℕ) :
    inner_ (d.unit2 (hat Φ)) (W.f (i + 1)) = inner_ (d.unit2 Φ.H₀) (W.f (i + 1)) :=
  inner__unit_eq_inner__unit Φ hY (hW.pred44 (isFinCovec_coordFn 0) (by simp) (ne_zero12 _) (.inl (by simp)))
    ((hW.inner__eq_sub (isFinCovec_coordFn 0) (ne_zero12 _)).trans (by simp))
theorem inner__unit_add_one {W : VecImpCovec b} (hW : ZeroAndZero W Y') (i : ℕ) :
    inner_ (d.unit2 (hat Φ)) (W.h (i + 1)) = inner_ (d.unit2 Φ.H₀) (W.h (i + 1)) := by
  refine inner__unit_eq_inner__unit Φ hY (hW.pred35 (isFinCovec_coordFn 0) (by simp) (isFinCovec_coordFn _) (.inl (by simp)))
    (hW.inner__eq_zero14 (isFinCovec_coordFn _) (isFinCovec_coordFn 0) (LinearIndependent.pair_iff.2 fun s t h => ⟨?_, ?_⟩))
  · simpa using LinearMap.congr_fun h (e p (i + 1))
  · simpa using LinearMap.congr_fun h (e p 0)
theorem add_one_mul_nrm_zero_pow_div : (p + 1) * nrm (Y.f 0) ^ 2 / 2 - Φ.g ≤ inner_ (d.unit2 (hat Φ)) (Y'.f 1) := by
  rw [inner__unit_add_one_eq_inner__unit Φ hY Y'.zeroAnd13 0, ← Φ.inner__one_eq_inner_, show Y'.f (0 + 1) = _ from hY.F (ne_zero12 1)]
  exact inner__le_inner__unit3 _ _ _

omit hY
variable [IsAlgClosed K] (hM : M.totalOf = 1) (hN : N.totalOf = 1)
include hM in
theorem pow_add_one_mul_sub_mul_nrm : (p ^ 2 + p + 1) * (Y.fn109 - p * nrm (Y.f 0) ^ 2) ≤
    fn233 (fn187 (b.comp (theoremGLfinOne p succSucc_injectiveTheorem)) (d.unit2 (hat Φ))) ^ 2 := by
  have h₁ := le_eq_gt_unit hM d.toFintypeSubImp fun s => Φ.H (absInftyEqGtOne s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
  have h₂ : fn187 (b.comp (theoremGLfinOne p succSucc_injectiveTheorem)) (d.unit2 (hat Φ)) =
      fun s => d.toFintypeSubImp.unit2 (Φ.H (absInftyEqGtOne s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0) := funext fun s => by
    rw [fn187, SysAction.comp_unit_eq_unit, ← d.unit_eq_unit16, unit_theoremG_succSucc_theoremOne, FintypeSubApp.unit2]
  rw [h₂]
  exact (Φ.aux38.trans_eq (add_zero _)).trans (pow_le_pow_left₀ (zero_le_nrm _) h₁ 2)

variable {X : VecImpCovec a} {X' : VecImpCovec b} (hX : d.Pred10 X X') (B : MeasureFinIsFiniteMeasureSuppIco X')
  (hK : sub5 (X.f 2) (X.h 2) Φ.H₀ ≤ 0)
include hX hK in
theorem inner__unit_succSucc_field (δ) : inner_ (d.unit2 Φ.H₀) (((B.eq52 hN succSucc_injectiveTheorem).field44 δ).f 1) = 0 ∧
    inner_ (d.unit2 Φ.H₀) (((B.eq52 hN succSucc_injectiveTheorem).field44 δ).h 1) = 0 := by
  have field35 := fun t => (B.eq52 hN succSucc_injectiveTheorem).inner__indic_field_eq hN 1 ((d.unit2 Φ.H₀).step t) (fun v φ hφ h0 fn94 => by
    have hv' : lmapDomainDefCovec succSucc_injectiveTheorem v ≠ 0 := fun h => fn94 (by rw [← lmapDomain_eq2 succSucc_injectiveTheorem, h, map_zero])
    have opposite2 := X'.aux482 (hφ.fn174 succSucc_injectiveTheorem) (d := lmapDomainDefCovec succSucc_injectiveTheorem v) (by rwa [lmapDomain_eq2])
    change RFiltration.Pred37 (X'.F (lmapDomainDefCovec succSucc_injectiveTheorem v)) (X'.H (fn174 succSucc_injectiveTheorem φ)) _
    rw [hX.F hv', hX.H (hφ.fn174 succSucc_injectiveTheorem)] at opposite2 ⊢
    exact (pred_unit_and_inner_ d.toFintypeSubImp opposite2 (Φ.pred_lmapDomain_succSucc_and_inner__succSucc_eq hK hφ (h0 0 one_pos) fn94).1).1 t) δ (e p 1) (coordFn p 1)
    (isFinCovec_coordFn 1) (fun i hi => by simp [hi.ne']) (by simp)
  exact ⟨inner__eq_zero2 (fun t => (field35 t).1) (average_eq_zero_eq _ (ne_zero12 1)),
    inner__eq_zero2 (fun t => (field35 t).2) (average_eq _ (isFinCovec_coordFn 1))⟩

include hM in
theorem comp_theoremG_succSucc_unit (d : FintypeSubApp a b) (B₁ : MeasureFinIsFiniteMeasureSuppIco (X'.eq52 succSucc_injectiveTheorem)) (c) :
    fn276 B₁ (fn187 (b.comp (theoremGLfinOne p succSucc_injectiveTheorem)) (d.unit2 (hat Φ))) c ≤ p * ((p + 1) ^ 2 * nrm (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 -
      (p + 1) * Φ.g - nrm ((B₁.field44 c).f 0) ^ 2) := by
  have h₁ := pow_add_one_mul_sub_mul_nrm Φ (d := d) hM
  rw [eq_add_one_pow_mul_nrm_pow, show nrm (d.unit2 (hat Φ)) = _ from nrm_unit_eq_nrm3 _ _, add_one_pow_mul]
  rw [eq_add_one_pow hM] at h₁ ⊢
  linarith

variable {γ : ImpGeZeroDivMeasurable (p := p)} (hγ : d.Pred10 Y (B.field44 γ))
include hX hK hγ in
theorem one_succSucc_unit : One2 (B.eq52 hN succSucc_injectiveTheorem) (d.unit2 (hat Φ)) := fun δ => by
  have h := inner__unit_succSucc_field Φ hN hX B hK δ
  rw [B.field_eq_field2, eq436, eq459] at h ⊢
  exact ⟨(inner__unit_add_one_eq_inner__unit Φ hγ (B.zeroAnd11 δ γ) 1).trans h.1, (inner__unit_add_one Φ hγ (B.zeroAnd11 δ γ) 1).trans h.2⟩
theorem succSucc_field_zero_eq (δ) : ((B.eq52 hN succSucc_injectiveTheorem).field44 δ).f 0 = (B.field44 δ).f 1 := by rw [B.field_eq_field2, eq436]; rfl
include hγ in
theorem integralMul_eq_add_one : γ.integralMulAdd B.m = (p + 1) ^ 2 * nrm (Y.f 0) ^ 2 / 2 -
    2 * (p + 1) * eq63 ((B.eq52 hN succSucc_injectiveTheorem).field44 γ) ((B.eq52 hN succSucc_injectiveTheorem).field44 γ.defFactPrime) +
      2 * nrm (((B.eq52 hN succSucc_injectiveTheorem).field44 γ.defFactPrime).f 0) ^ 2 := by
  have h : nrm (((B.eq52 hN succSucc_injectiveTheorem).field44 γ).f 0) = nrm (Y.f 0) := by
    rw [succSucc_field_zero_eq, f, hγ.F (ne_zero12 1), ← Y.nrm_eq2 (ne_zero12 1)]
    exact nrm_unit_eq_nrm3 _ _
  rw [← B.eq483 hN succSucc_injectiveTheorem, ← (B.eq52 hN succSucc_injectiveTheorem).field_pow_eq_integralMul hN, ((B.eq52 hN succSucc_injectiveTheorem).compatEq_field_defFact hN γ).eq,
    field_pow_eq_add ((B.eq52 hN succSucc_injectiveTheorem).zeroAnd11 _ _), h]
  ring

include hM hN hX hK hγ
theorem pow_eq_integralMul : Y.S ^ 2 = γ.integralMulAdd B.m := by
  refine le_antisymm ?_ ?_
  · rw [← B.field_pow_eq_integralMul hN]
    exact pow_le_pow_left₀ (zero_le_nrm _) (le248 hM hγ) 2
  · have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have h₁ := le_of_mul_le_mul_left
      (((one_succSucc_unit Φ hN hX B hK hγ).mul_add_one_mul_inner__field_zero hN γ).trans (comp_theoremG_succSucc_unit Φ hM d (B.eq52 hN succSucc_injectiveTheorem) γ.defFactPrime)) hp
    have h₂ := mul_le_mul_of_nonneg_left (add_one_mul_nrm_zero_pow_div Φ hγ) (show (0 : ℝ) ≤ p + 1 by positivity)
    rw [← succSucc_field_zero_eq hN] at h₂
    rw [integralMul_eq_add_one hN B hγ]
    linarith

omit hγ in
theorem aux501 {l : ℝ≥0} (hl : ZeroLtAndAbsEq p B.m l) (hγ : d.Pred10 Y (B.field44 (.const l))) :
    nrm ((B.field44 (ImpGeZeroDivMeasurable.const l).defFactPrime).f 1) ^ 2 ≤ inner_ (d.unit2 Φ.H₀) ((B.field44 (ImpGeZeroDivMeasurable.const l).defFactPrime).f 1) ∧
      nrm ((B.field44 (ImpGeZeroDivMeasurable.const l).defFactPrime).f 1) ^ 2 =
        (p + 1) ^ 2 * nrm (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g := by
  have hx := (pow_eq_integralMul Φ hM hN hX B hK hγ).trans (integralMul_eq_add_one hN B hγ)
  have h := (one_succSucc_unit Φ hN hX B hK hγ).nrm_field_const_defFact hN (l := l) (by rwa [B.eq483])
    (E := (p + 1) * nrm (Y.f 0) ^ 2 / 2 - Φ.g -
      eq63 ((B.eq52 hN succSucc_injectiveTheorem).field44 (.const l)) ((B.eq52 hN succSucc_injectiveTheorem).field44 (ImpGeZeroDivMeasurable.const l).defFactPrime))
    (by rw [succSucc_field_zero_eq hN B (.const l)]; linarith [add_one_mul_nrm_zero_pow_div Φ hγ])
    ((comp_theoremG_succSucc_unit Φ hM d _ _).trans_eq (by rw [hx]; ring))
  rw [succSucc_field_zero_eq, inner__unit_add_one_eq_inner__unit Φ hγ (B.zeroAnd11 _ _) 0] at h
  rw [succSucc_field_zero_eq] at hx
  exact ⟨h.1, by linear_combination -hx / 2 - (p + 1) * h.2⟩

end CoreLib.ModP.NSMemIcoOne
