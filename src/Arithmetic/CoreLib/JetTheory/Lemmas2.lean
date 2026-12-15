module
public import Arithmetic.CoreLib.JetTheory.ConstDep
public import Support.NSAux.NSAbsInlEq.AbsInlEqGtCoeff
public import Support.NSAux.NSFn.WeightMulSubEqWeight
import Arithmetic.CoreLib.JetTheory.MapAlgHomToAlgHomAlgConstDepAdd

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet
open MvPolynomial

theorem aux171 : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K]
    [CharP K p] (r T : ℕ), r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ fn163 p K m r l T s₀ := by
  obtain ⟨c, hc⟩ := NSAux32.aux171 2 3
  refine ⟨c + 2, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ K _ _ _ r T hr hT => ?_⟩
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (NSStruct7.oneZeroOneZeroOne (WittVector p K))
  obtain ⟨Q, rfl⟩ := NSStruct7.eq_eq9 hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have h6 : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), mem_iInf_mul_sub.2 ⟨fun i => mem_wtLE_dep_iff.2 fun a ha => ?_, ?_⟩⟩
  ·
    have h8 := hP.up 0 i
    rw [show NSStruct7.oneZeroOneZeroOne (WittVector p K) 0 = 1 from rfl, NSAux32.actOn_one_matrix_eq2, NSAux32.genPt_eq] at h8
    have hinj : Function.Injective fun v : VarT (constDep 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := h8 _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [NSStruct7.wdeg_indWt_eq_weight, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  ·
    intro v e he x2
    refine mem_iInf_iff_sigGen.2 fun I a ha => ?_
    have h := NSStruct7.mul_sub_add_mul hP v (Nat.not_dvd_of_pos_of_lt he (x2.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg h6 (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change _ ≤ _
    rw [NSStruct7.wdeg_one_eq_div, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end CoreLib.JetTheory.Jet
