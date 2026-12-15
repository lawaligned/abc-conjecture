module

public import Arithmetic.CoreLib.ExistsImpFalseEq
public import Arithmetic.CoreLib.FinAddFinFinOption.ZeroFalseOne

@[expose] public section

open Finset

namespace CoreLib

namespace finAddFinFinOption

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem iff_zeroFalse_zero_and {p : NS3 → Prop} : (∀ l, p l) ↔ p (zeroFalseOne 0) ∧ p (zeroFalseOne 1) ∧ p (zeroFalseOne 2) ∧ p (zeroFalseOne 3) := by
  simp only [zeroFalseOne, Prod.forall, Fin.forall_fin_two, Bool.forall_bool]
  tauto

theorem pred_zeroFalse_allEq_eq : Pred21 zeroFalseTheoremStruct (allEq (A := Y) univ) fun i => Fintype.card Y ^ ![1, 1, 1, 0] i := by
  have h : ExistsImpEqGtDef (allEq (A := Y) univ) (falseEqTrue2 (fun i : Fin 3 => zeroFalseTheoremStruct i.castSucc) fun _ => Y) := by
    refine ExistsImpEqGtDef.sub' (fun _ a _ => a) fun z => ?_
    suffices h : (∀ l ∈ univ, ∀ l' ∈ univ, z l = z l') ↔
        ∀ i : Fin 3, z (zeroFalseTheoremStruct i.castSucc false) = z (zeroFalseTheoremStruct i.castSucc true) by
      simp only [allEq, falseEqTrue2, h]
      congr
    refine ⟨fun h e => h _ (mem_univ _) _ (mem_univ _), fun h => ?_⟩
    have h0 : z (zeroFalseOne 0) = z (zeroFalseOne 1) := h 0
    have h1 : z (zeroFalseOne 2) = z (zeroFalseOne 3) := h 1
    have h2 : z (zeroFalseOne 0) = z (zeroFalseOne 3) := h 2
    have h3 : ∀ l, z l = z (zeroFalseOne 0) := iff_zeroFalse_zero_and.2 ⟨rfl, h0.symm, h1.trans h2.symm, h2.symm⟩
    exact fun l _ l' _ => (h3 l).trans (h3 l').symm
  refine h.trans (existsImp_falseEq_eq_gt Fin.castSucc fun e => ?_)
  rw [prod_const, Fintype.card_fin]
  exact (congrArg _ (by revert e; decide)).le

theorem pred_zeroFalse_eq_gt [Nonempty Y] {T : (NS3 → Y) → ℚ} (hT : Integral T) :
    Pred21 zeroFalseTheoremStruct T fun i => Fintype.card Y ^ ![1, 1, 2, 0] i := by
  choose t ht using hT
  have h : ExistsImpEqGtDef T (falseEqTrue2 (fun i : Fin 4 => zeroFalseTheoremStruct (![0, 1, 2, 2] i)) fun _ => Y) := by
    refine ExistsImpEqGtDef.existsImp_falseEq zeroFalseOne (fun v x y =>
      ![t fun l => if l.2 then (if l.1 = 0 then y 2 else y 3) else if l.1 = 0 then x else y 0,
        if y 0 = x then 1 else 0, if y 1 = x then 1 else 0, if y 2 = y 1 ∧ y 3 = x then 1 else 0] v)
      (fun v x y y' hy => ?_) fun z => ?_
    · fin_cases v
      · simp [hy 0 false rfl, hy 2 false rfl, hy 3 false rfl]
      · simp [hy 0 true rfl]
      · simp [hy 1 false rfl]
      · simp [hy 1 true rfl, hy 2 true rfl, hy 3 true rfl]
    · rw [Fintype.sum_eq_single ![z (zeroFalseOne 1), z (zeroFalseOne 2), z (zeroFalseOne 2), z (zeroFalseOne 3)], ht]
      · simp only [Fin.prod_univ_four]
        simp only [Matrix.cons_val, and_self, ite_true, Int.cast_one, mul_one]
        exact congrArg (fun w => (t w : ℚ)) (funext (iff_zeroFalse_zero_and.2 ⟨rfl, rfl, rfl, rfl⟩))
      · intro y hy
        by_contra h0
        simp only [Fin.prod_univ_four, Matrix.cons_val, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one,
          mul_zero, ite_eq_right_iff, Classical.not_imp] at h0
        obtain ⟨⟨h2, h3⟩, h1, h0, -⟩ := h0
        refine hy (funext fun i => ?_)
        fin_cases i
        exacts [h0, h1, h2.trans h1, h3]
  refine h.trans (existsImp_falseEq_eq_gt _ fun e => ?_)
  rw [prod_const, Fintype.card_fin]
  exact (congrArg _ (by revert e; decide)).le

end finAddFinFinOption

end CoreLib
