import Arithmetic.E.NSIsUniformP.EqCastSuccAdd
import Arithmetic.CoreLib.ModP.BigSumAddOneEqGt
import Arithmetic.CoreLib.ModP.IsUniformPairedImpEqGt
import Arithmetic.CoreLib.ModP.IsUniformTruncModComp

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid CoreLib.ModP.EqEq CoreLib.ModP.NSAux15 MetricCone

theorem factPrime7 : FactPrimeNeZero7 := by
  intro p _ _ W _ n j k l η Δ D L c E₁ E₂ Z y x h hj hk hc hE hi hy hx s
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hj' : j + 1 ≤ n := hj
  have h6 : ((L.G j).up (j + 1)).up n = (L.G j).up n := eq313 j.le_succ hj' _
  have shift : IsUniformPairedImpEqGt (OmegaImpZMod.mul (toNNRealDefAddMul η l) ((L.G (j + 1)).up n)) (OmegaImpZMod.mul (toNNRealDefAddMul η l) ((L.G j).up n)) := by
    refine IsUniformPairedImpEqGt.smul (fun L₁ L₂ hL => ?_) _
    rw [← h6]
    exact eq_gt_add_mul_eq hj' (fun _ _ hL' => by simpa only [one_smul] using hG'.shift h hG le_rfl hL') hL
  have label : ∀ t : ℤ, fn225 (OmegaImpZMod.mul (toNNRealDefAddMul η l) ((L.G (j + 1)).up n)) (OmegaImpZMod.mul (toNNRealDefAddMul η l) ((L.G j).up n)) E₁ E₂
      (fn144 p t) = x t := fun t => (shift.eq_addMul2 hE t).trans (hx t).symm
  have fn162 : fn225 (OmegaImpZMod.mul (toNNRealDefAddMul η l) ((L.G (j + 1)).up n)) (OmegaImpZMod.mul (toNNRealDefAddMul η l) ((L.G j).up n)) E₁ E₂ =
      fn225 (OmegaImpZMod.mul (toNNRealDefAddMul η l) (L.G (j + 1))) (OmegaImpZMod.mul (toNNRealDefAddMul η l) ((L.G j).up (j + 1)))
        (truncMod p (j + 1) ∘ E₁) (truncMod p (j + 1) ∘ E₂) := by
    rw [← eq_truncMod_comp_truncMod hj', ← h6]
  have u := isUniform_paired_truncMod_comp hj' hj' hE
  have low : FactorsThru (paired (truncMod p (j + 1) ∘ E₁) (truncMod p (j + 1) ∘ E₂)) (paired E₁ E₂) := fun _ _ e =>
    congrArg (fun a : ZMod (p ^ n) × ZMod (p ^ n) => (truncMod p (j + 1) a.1, truncMod p (j + 1) a.2)) e
  have ext := (injective_eq hc).extend_apply y fun _ => 0
  have hq := hG'.smul h hG (toNNRealDefAddMul η l)
  rw [mul_one] at hq
  refine ⟨?_, ?_⟩
  · rw [eqGt_eq_eqGt11 (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label (c v)) (ext v),
      eqGt_eq_eqGt11 fun v => label (c v), eqGt_eq_eqGt11 ext, fn162]
    refine hq.eqGt_eq_gt_eq_gt_smul_add h hG u _ (hi.mono low fun _ _ e => e) _ (fun v fn94 => ?_) _
    obtain ⟨i, rfl⟩ : ∃ i, fn144 p (c i) = v := by simpa [fn6] using fn94
    exact (ext i).symm ▸ hy i
  · have hk' : 2 * Real.exp (logRatio η) ≤ ((fn6 p c).card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
      have e := h.logRatio_le.2.2
      have x2 := h.ltOneDiv
      have h8 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      rw [card_onePoint_zMod_eq_add_one hc, NNReal.coe_one, mul_one]
      linarith
    have fn199 := (hG'.omegaImp_add_one h hG u (fn6 p c) le_rfl hk' (fn144 p s)).2.1
    have statement_eq : (fun v => (lo η l).toNNReal • fn225 (fun E => (1 - 1 : ℝ≥0) • (L.G j).up (j + 1) E ⊞₂
        (1 : ℝ≥0) • L.G (j + 1) E) ((L.G j).up (j + 1)) (truncMod p (j + 1) ∘ E₁) (truncMod p (j + 1) ∘ E₂) v) =
        fn225 (OmegaImpZMod.mul (toNNRealDefAddMul η l) (L.G (j + 1))) (OmegaImpZMod.mul (toNNRealDefAddMul η l) ((L.G j).up (j + 1)))
          (truncMod p (j + 1) ∘ E₁) (truncMod p (j + 1) ∘ E₂) := funext fun v => by
      simp only [fn225, tsub_self, MetricCone.zero_ge_zero_smul, zero_eq10, one_smul, smul_eq_smul, toNNRealDefAddMul]
    rw [eqGt_eq_eqGt11 fun v => label (c v), ← label s, fn162, ← statement_eq]
    rw [card_onePoint_zMod_eq_add_one hc] at fn199
    exact fn199

end Arithmetic2.E.NSIsUniformP
