module

public import Arithmetic.CoreLib.ZeroLtImpExistsMem.ExistsFintypeCardPowMul
public import Arithmetic.CoreLib.ImpZeroImp.PullbackEq
import Arithmetic.CoreLib.OrderDual.AbsExistsFinFintype

@[expose] public section

open Finset Filter Topology

namespace CoreLib

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]
variable {O : MemSetImp} [Nonempty V]

theorem ZeroLtImpExistsMem.sum_boxProd {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, ZeroLtImpExistsMem O (S i) (T i)) : ZeroLtImpExistsMem O (∑ i, S i) (boxProd T) :=
  OrderDual.zeroLt_sum_boxProd hT h

theorem ImpZeroImp.Struct19.le' {P : Type} {F : ImpZeroImp P} (hF : F.Struct19 O) {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (h : ZeroLtImpExistsMem O S T) (y : V → P) : F.val (defSumLogStruct S y) ≤ F.val (defSumLogStruct T y) := by
  rcases eq_or_ne S 0 with rfl | hS0
  · rw [F.zero]
    exact F.zero_le29 _
  obtain ⟨q, hq, hS⟩ := and_integral_smul S
  have hq' : (q : ℚ) ≠ 0 := by positivity
  rw [← F.smul hq' S y]
  exact hF.le hT h0 (h.smul8 q) hS (smul_ne_zero hq' hS0) y

theorem ZeroLtImpExistsMem.aux197 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : ImpZeroImp V, F.Struct19 O → F.val (defSumLogStruct S id) ≤ F.val (defSumLogStruct T id)) : ZeroLtImpExistsMem O S T := by
  inhabit V
  exact OrderDual.zeroLt26 hT h0 h

end CoreLib
