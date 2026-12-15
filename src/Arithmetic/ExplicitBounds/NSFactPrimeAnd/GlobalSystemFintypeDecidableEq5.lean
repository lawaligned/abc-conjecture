import Arithmetic.ExplicitBounds.NSFactPrimeAnd.OneNamespaceDefPred
import Arithmetic.CoreLib.NSAbsLeBinary.AuxBinaryMonomialsAddOne
import Arithmetic.CoreLib.DegreeFn.DataFinStructMul
import Arithmetic.CoreLib.ProjLine.StepEqTheoremPred
import Arithmetic.CoreLib.RFiltration.AverageEqZero

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds2.NSFactPrimeAnd

open CoreLib CoreLib.NSAbsFinEq MetricCone ExplicitBounds2.NSEqGtExists

private theorem totalOf_eq_mul_sum (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) :
    totalOf n κ a = κ * ∑ l ∈ Finset.range n, (fn162 a l : ℝ) := by
  simp only [NSAbsFinEq.totalOf, NSAbsFinEq.fn162, NNReal.coe_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have : (Finset.range n).filter (· ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simp only [apply_ite NNReal.toReal, NNReal.coe_zero, mul_ite, mul_zero, ← Finset.sum_filter,
    this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

def FinImpGe : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (a a' : Fin n → ℝ≥0), 0 ≤ κ → field33 a a' →
    0 ≤ totalOf n κ a - totalOf n κ a' ∧ totalOf n κ a - totalOf n κ a' ≤ n * κ

theorem finImp5 : FinImpGe := by
  intro n κ a a' hκ hi
  simp only [totalOf_eq_mul_sum]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine ⟨mul_nonneg hκ (Finset.sum_nonneg fun l _ ↦ sub_nonneg.2 (mod_cast (hi l).1)), ?_⟩
  calc κ * ∑ l ∈ Finset.range n, ((fn162 a l : ℝ) - fn162 a' l)
      ≤ κ * ∑ _l ∈ Finset.range n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
          sub_le_iff_le_add'.2 (mod_cast (hi l).2.1)) hκ
    _ = n * κ := by simp [mul_comm]

def GlobalSystemFintypeDecidableEq4 : Prop :=
  ∀ {A : GlobalSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → omegaImpVariable} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : TranslationFinImp Z α γ y ρ k N H π') {d : DegreeFn A} {n : ℕ}
        (S : FinsetPrimesMem d n) (s : ℤ × ℤ),
    A.RangeStepFinite y → F.Pred6 s → A.RangeStepFinite (F.oneNamespaceDefPred s) ∧ ProjLine.IntegralIn (F.oneNamespaceDefPred s) (k * ρ) ∧
        (F.oneNamespaceDefPred s).average = k * y.average ∧
      d.D (F.oneNamespaceDefPred s) ≤ F.mulAddMul4 S + (k * ρ : ℝ) ^ 2 * ht s

theorem globalSystem94 : GlobalSystemFintypeDecidableEq4 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s hy hs
  have hoff := globalSystem55 F s hs
  have hR : F.fn159.eq_add = k * ρ := by simp [ProjLine.Data2.eq_add, F.eq74]
  have hz : ∀ v, F.fn159.z v = A.eqEq9 (F.translation v) y := F.eqTranslationSmul
  refine ⟨GlobalSystem.rangeStep2 F.fn159.toData2 F.fn159.fin (oneNamespaceGlobalSystem s), hR ▸ NSAbsLeBinary.integralIn13 F.fn159 hoff,
    ?_, ?_⟩
  · simp [TranslationFinImp.oneNamespaceDefPred, NSAbsLeBinary.average_eq_sum_average F.fn159 hoff, hz, FieldSystem.eqEq_average_eq_average]
  · have h := S.structField.dataFin F.fn159 s hs.1 hoff
    simp only [hz, d.eqEq_eq5 _ hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hR, F.eq69] at h
    simp only [TranslationFinImp.oneNamespaceDefPred, TranslationFinImp.mulAddMul4]
    push_cast at h ⊢
    linarith

private theorem nrm_oneNamespace_average_pow {A : GlobalSystem} {σ : Type} [DecidableEq σ] {Z : σ → omegaImpVariable} {α γ :
    σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : TranslationFinImp Z α γ y ρ k N H π')
    (s : ℤ × ℤ) (hs : F.fn159.Pred49 (oneNamespaceGlobalSystem s)) :
    nrm (F.oneNamespaceDefPred s).average2 ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * F.fn159.eq_add), FinSystem.dimOf (F.fn159.fn138 (e + 1)) -
        (2 * F.fn159.eq_add + 1) * ∑ v, (F.fn159.z v).average - F.fn159.eq_add * (F.fn159.eq_add + 1) * A.M.totalOf -
        (∑ v, (F.fn159.z v).average) ^ 2 := by
  have hlg := ProjLine.Data2.sum_mem_range_mul_eqAdd_dimOf_add F.fn159.toData2 hs.1
  have h6 := ProjLine.Data2.average_eq_sum_average F.fn159.toData2 hs.1
  rw [ProjLine.Data2.eq502 F.fn159.toData2 hs] at hlg h6
  have hm : totalOf (A.M.Sub Unit) = 1 := A.mass
  rw [RFiltration.nrm_average_pow_eq hm, TranslationFinImp.oneNamespaceDefPred, h6]
  linarith

def GlobalSystemFintypeDecidableEq : Prop :=
  ∀ {A : GlobalSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → omegaImpVariable} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : TranslationFinImp Z α γ y ρ k N H π') (s s' : ℤ × ℤ), F.Pred6 s →
        F.Pred6 s' → nrm (F.oneNamespaceDefPred s).average2 = nrm (F.oneNamespaceDefPred s').average2

theorem globalSystem86 : GlobalSystemFintypeDecidableEq := by
  intro A σ _ _ Z α γ y ρ k H N π' F s s' hs hs'
  have h₀ : 0 ≤ nrm (F.oneNamespaceDefPred s).average2 := dist_nonneg
  have h₀' : 0 ≤ nrm (F.oneNamespaceDefPred s').average2 := dist_nonneg
  rw [← pow_left_inj₀ h₀ h₀' two_ne_zero, nrm_oneNamespace_average_pow F s (globalSystem55 F s hs),
    nrm_oneNamespace_average_pow F s' (globalSystem55 F s' hs')]

end ExplicitBounds2.NSFactPrimeAnd
