module

public import Arithmetic.CoreLib.Counting.FintypeZeroFinFintype

@[expose] public section

namespace CoreLib.Counting.NSAux.ExistsLamLe
open Finset NSExistsFinsetLe Classical
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.fn283
variable {J E H : Type} [Fintype J] [Fintype E] [Fintype H]

lemma mul_o097893_eq_gt (S : J → Prop) (h i : ℕ) : h * o097893 (fun j => S j ∧ fn262 S j % h = i) ≤ o097893 S + h := by
  have count : #{j | S j ∧ fn262 S j % h = i} ≤ #(range (o097893 S / h + 1)) := by
    refine card_le_card_of_injOn (fn262 S · / h) (fun j hj => ?_) fun a ha b hb e => ?_
    · have hS : S j := (mem_filter.1 hj).2.1
      exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (lt_abs hS).le))
    · obtain ⟨h6, h8⟩ := (mem_filter.1 ha).2
      obtain ⟨finDefEqEq, falseTrueLemma⟩ := (mem_filter.1 hb).2
      exact aux54 h6 finDefEqEq (Nat.ext_div_mod e (h8.trans falseTrueLemma.symm))
  rw [card_range, ← o097893_eq] at count
  exact (Nat.mul_le_mul_left _ count).trans (Nat.add_le_add_right (Nat.mul_div_le ..) _)

lemma o097893_eq_sum_o097893 (S : J → Prop) (b : J → H) : o097893 S = ∑ v, o097893 fun j => S j ∧ b j = v := by
  simp only [o097893_eq_sum_one]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by by_cases S j <;> simp [*]

lemma o097893_eq_o097893_eq (p : J × Bool → Prop) : o097893 p = o097893 (fun j => p (j, true)) + o097893 fun j => p (j, false) := by
  simp only [o097893_eq_sum_one, Fintype.sum_prod_type_right, Fintype.sum_bool]

private lemma card_mul_o097893_eq_gt_eq_and (a b : J → H) (u : H) (i : ℕ) :
    card H * o097893 (fun j => a j = u ∧ fn262 (fun i => a i = a j ∧ b i = b j) j % card H = i) ≤
      o097893 (a · = u) + card H * card H := by
  rw [o097893_eq_sum_o097893 _ b, o097893_eq_sum_o097893 (a · = u) b, mul_sum]
  calc _ ≤ ∑ v, (o097893 (fun j => a j = u ∧ b j = v) + card H) := by
        refine sum_le_sum fun v _ => (Nat.mul_le_mul_left _ (o097893_le_o097893 ?_)).trans (mul_o097893_eq_gt _ _ i)
        rintro j ⟨⟨rfl, h⟩, rfl⟩
        exact ⟨⟨rfl, rfl⟩, h⟩
    _ = _ := by simp [sum_add_distrib]

lemma card_mul_o097893_eq [Nonempty H] (p : J × Bool → H) : ∃ c : J → H, ∀ u w,
    card H * o097893 (fun e => p e = u ∧ c e.1 = w) ≤ o097893 (p · = u) + 2 * (card H * card H) := by
  refine ⟨fun j => (Fintype.equivFin H).symm
    ⟨fn262 (fun i => p (i, true) = p (j, true) ∧ p (i, false) = p (j, false)) j % card H,
      Nat.mod_lt _ Fintype.card_pos⟩, fun u w => ?_⟩
  have first := card_mul_o097893_eq_gt_eq_and (fun j => p (j, true)) (fun j => p (j, false)) u (Fintype.equivFin H w)
  have second := card_mul_o097893_eq_gt_eq_and (fun j => p (j, false)) (fun j => p (j, true)) u (Fintype.equivFin H w)
  simp only [and_comm (a := p (_, false) = p (_, false))] at second
  simp only [o097893_eq_o097893_eq, Equiv.symm_apply_eq, Fin.ext_iff, mul_add]
  omega

lemma fn142 [AddCommGroup H] {r β : ℕ} {p c : E → H} (h : ∀ u w, o097893 (fun e => p e = u ∧ c e = w) ≤ r * β) :
    ∃ s : E → (Fin r × H) × Fin β, (fun e => (p e, s e)).Injective ∧ ∀ e, p e + (s e).1.2 = c e := by
  let σ : E → Fin r × Fin β := fun e => finProdFinEquiv.symm
    ⟨fn262 (fun i => p i = p e ∧ c i = c e) e, (lt_abs ⟨rfl, rfl⟩).trans_le (h ..)⟩
  refine ⟨fun e => (((σ e).1, c e - p e), (σ e).2), fun i j hij => ?_, fun e => add_sub_cancel ..⟩
  simp only [Prod.mk.injEq] at hij
  obtain ⟨hp, ⟨h1, hc⟩, h2⟩ := hij
  have hc : c i = c j := by rwa [hp, sub_left_inj] at hc
  have hr := congrArg Fin.val (finProdFinEquiv.symm.injective (Prod.ext h1 h2 : σ i = σ j))
  simp only [hp, hc] at hr
  exact aux54 ⟨hp, hc⟩ ⟨rfl, rfl⟩ hr

lemma le_mul_and_mul (M : ℕ) {h β : ℕ} (hh : 0 < h) (hβ : 0 < β) :
    ∃ r, M ≤ h * (r * β) ∧ h * (r * β) ≤ M + h * β := by
  refine ⟨M / (h * β) + 1, ?_, ?_⟩ <;> rw [mul_comm _ β, ← mul_assoc h]
  · exact (Nat.lt_mul_div_succ _ (by positivity)).le
  · rw [mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le ..) _

lemma mul_pow_le_pow_mul_pow_add {h r β d ld C M t : ℕ} (hC : ld * d ≤ C * β) (hr : h * (r * β) ≤ M + t) :
    d * (h * (d * (r * h * ld) ^ 2)) ≤ C ^ 2 * (2 * (h * M ^ 2) + 2 * (h * t ^ 2)) :=
  calc _ = h * (r * h * (ld * d)) ^ 2 := by ring
    _ ≤ h * (r * h * (C * β)) ^ 2 := by gcongr
    _ = C ^ 2 * (h * (h * (r * β)) ^ 2) := by ring
    _ ≤ C ^ 2 * (h * (2 * (M ^ 2 + t ^ 2))) := by
        gcongr
        exact (Nat.pow_le_pow_left hr 2).trans add_sq_le
    _ = _ := by ring

lemma sum_o097893_bool_eq (a b : J → H) : ∑ u, o097893 (fun e : J × Bool => cond e.2 a b e.1 = u) ^ 2 ≤
    2 * (∑ u, o097893 (a · = u) ^ 2 + ∑ u, o097893 (b · = u) ^ 2) := by
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [o097893_eq_o097893_eq]
  exact add_sq_le

end
end CoreLib.Counting.NSAux.ExistsLamLe
