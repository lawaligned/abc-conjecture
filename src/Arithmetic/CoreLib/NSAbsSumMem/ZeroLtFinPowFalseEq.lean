module

public import Arithmetic.CoreLib.ZeroLtImpExistsMem.SumBoxProd
public import Arithmetic.CoreLib.NSAbsSumMem.FalseEqTrue
import Arithmetic.CoreLib.NSAbsSumMem.SumMulFalseTrue

@[expose] public section

open Finset

namespace CoreLib.NSAbsSumMem.NSDef4

variable {V P Y : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y] [DecidableEq Y]

def fn164 (π : Equiv.Perm V) (Y : Type) [DecidableEq Y] (x : V → Y × Y) : ℚ :=
  if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0

theorem existsImp_falseEq_eq_gt_cond_eq_gt (π : Equiv.Perm V) :
    ExistsImpEqGtDef (fn164 π Y) (falseEqTrue2 (fun v b => cond b (π v) v) fun _ => Y) := by
  refine ExistsImpEqGtDef.aux36 (fun v x => if π v = v → x.2 = x.1 then 1 else 0) (fun v x e => if e = v then x.2 else x.1)
    fun x => ?_
  push_cast
  rw [Fintype.prod_boole, falseEqTrue2, ite_zero_mul_ite_zero, mul_one, fn164]
  refine if_congr ?_ rfl rfl
  rw [← forall_and]
  refine forall_congr' fun v => ?_
  by_cases fn94 : π v = v
  · simp [fn94]
  · simp [fn94, Ne.symm fn94]

omit [DecidableEq V] [Fintype Y] in
theorem powerOf_eq_gt_one (π : Equiv.Perm V) {W : Type} [DecidableEq W] {n : ℕ} (e : W ≃ (Fin n → Y))
    (x : V → W × W) : powerOf n (fn164 π Y) (fun v i => (e (x v).1 i, e (x v).2 i)) = fn164 π W x := by
  rw [powerOf, fn164]
  simp only [fn164, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h v => e.injective (funext fun i => h i v), fun h i v => by rw [h v]⟩

omit [DecidableEq V] in
theorem abs_not_iff_le (π : Equiv.Perm V) (S : V → Prop) [DecidablePred S] :
    #{v | ¬ (S v ↔ S (π v))} ≤ 2 * min #{v | S v} #{v | ¬ S v} := by
  have key : ∀ (S : V → Prop) [DecidablePred S], #{v | ¬ (S v ↔ S (π v))} ≤ 2 * #{v | S v} := fun S _ => by
    have h : #{v | S (π v)} = #{v | S v} := card_equiv π fun v => by simp
    rw [two_mul]
    nth_rewrite 2 [← h]
    classical
    refine (card_le_card fun v fn94 => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_union, mem_univ, true_and] at fn94 ⊢
    tauto
  have h1 := key S
  have h2 := key fun v => ¬ S v
  simp only [not_iff_not] at h2
  omega

theorem zeroLt_fin_pow_falseEq {O : MemSetImp} (h : ¬ ExistsImpZeroFin O) [Nonempty V] (en : P → Bool → V) {β : ℕ}
    (h6 : ∀ (S : V → Prop) [DecidablePred S],
      β * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p | ¬ (S (en p false) ↔ S (en p true))}) (π : Equiv.Perm V) :
    ZeroLtImpExistsMem O (fn164 π (Fin (2 ^ β))) (falseEqTrue en (Fin (2 ^ 4))) := by
  refine ZeroLtImpExistsMem.aux197 integral_falseEq falseEq_ne_zero fun F hF => ?_
  refine (F.eq52 (existsImp_falseEq_eq_gt_cond_eq_gt π).eq52 id).trans (le_trans ?_ (F.eq52 existsImp_falseEq_eq_gt_falseEq.eq52 id))
  have key := sum_mul_false_true h (fun v b => cond b (π v) v) en (fun _ => β) (fun _ => 4) (fun S _ => ?_) F hF
  · have h8 : ∀ m : ℕ, Real.log (Fintype.card (Fin (2 ^ m))) = m * Real.log 2 := fun m => by simp
    simp only [F.falseEqTrue2, h8, ← mul_assoc, ← sum_mul, id]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
    simpa only [mul_comm, Nat.cast_ofNat, ← mul_sum] using key
  · have h1 := Nat.mul_le_mul_left β (abs_not_iff_le π S)
    have h2 := h6 S
    simp only [sum_const, nsmul_eq_mul, cond]
    norm_cast
    nlinarith

end CoreLib.NSAbsSumMem.NSDef4
