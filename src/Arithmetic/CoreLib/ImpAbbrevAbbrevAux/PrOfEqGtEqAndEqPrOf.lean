module

public import Arithmetic.CoreLib.ImpAbbrevAbbrevAux.EqSumSubLogPrOfEqGt

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib.ImpAbbrevAbbrevAux
variable {Ω α β : Type*} [Fintype Ω]

private theorem prOf_eq_prOf2 {p q : Ω → Prop} (h : ∀ ω, p ω ↔ q ω) : prOf p = prOf q :=
  congrArg prOf (funext fun ω => propext (h ω))

private theorem zero_lt_prOf {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < prOf p :=
  div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨ω, by simpa using h⟩))
    (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨ω⟩))

private theorem prOf_eq_zero3 {p : Ω → Prop} (h : ∀ ω, ¬p ω) : prOf p = 0 := by
  simp [prOf, h]

private theorem eq123 (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, prOf (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := s) fun ω _ => hs ω, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g a) fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul, prOf, div_mul_eq_mul_div]

private theorem sum_mem_prOf_eq_eq [Nonempty Ω] (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, prOf (fun ω => Y ω = a) = 1 := by
  simpa using (eq123 Y (fun _ => 1) hs).symm

private theorem mul_log_sub_log {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p → 0 < q) :
    p * (Real.log q - Real.log p) ≤ q - p ∧ (p * (Real.log q - Real.log p) = q - p → p = q) := by
  rcases hp.eq_or_lt with rfl | hp
  · exact ⟨by simpa using hq, fun e => by simpa using e⟩
  have ratio := div_pos (h hp) hp
  have e : q - p = p * (q / p - 1) := by field_simp
  rw [← Real.log_div (h hp).ne' hp.ne', e]
  refine ⟨mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ratio) hp.le, fun eq => ?_⟩
  by_contra ne
  have ne' : q / p ≠ 1 := fun one => ne ((div_eq_one_iff_eq hp.ne').1 one).symm
  exact (Real.log_lt_sub_one_of_pos ratio ne').ne (mul_left_cancel₀ hp.ne' eq)

theorem prOf_eq_gt_eq2 [Nonempty Ω] (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω)) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a = 1)
    (e : H Y = (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω) : ∀ a ∈ s, prOf (fun ω => Y ω = a) = q a := by
  have pos : ∀ a, 0 < prOf (fun ω => Y ω = a) → 0 < q a := fun a ha => by
    by_contra h
    exact ha.ne' (prOf_eq_zero3 fun ω e => h (e ▸ hq ω))
  have term := fun a ha => mul_log_sub_log (zero_le_prOf2 fun ω => Y ω = a) (h0 a ha) (pos a)
  rw [eq_sum_sub_log_prOf_eq_gt, eq123 Y (fun a => -Real.log (prOf fun ω => Y ω = a)) hs,
    eq123 Y (fun a => -Real.log (q a)) hs] at e
  have total : ∑ a ∈ s, prOf (fun ω => Y ω = a) * (Real.log (q a) - Real.log (prOf fun ω => Y ω = a)) =
      ∑ a ∈ s, (q a - prOf fun ω => Y ω = a) := by
    simp only [mul_neg, Finset.sum_neg_distrib, neg_inj] at e
    simp only [mul_sub, Finset.sum_sub_distrib, e, h1, sum_mem_prOf_eq_eq Y hs, sub_self]
  exact fun a ha => (term a ha).2 ((Finset.sum_eq_sum_iff_of_le fun a ha => (term a ha).1).1 total a ha)

theorem prOf_eq_gt_eq_and_eq_prOf {Y : Ω → α} {Z : Ω → β} (h : H (fun ω => (Y ω, Z ω)) = H Y + H Z) (a : α) (b : β) :
    prOf (fun ω => Y ω = a ∧ Z ω = b) = prOf (fun ω => Y ω = a) * prOf fun ω => Z ω = b := by
  classical
  rcases isEmpty_or_nonempty Ω with x2 | x2
  · simp [prOf]
  have hY : ∀ ω, Y ω ∈ insert a (Finset.univ.image Y) := fun ω => by simp
  have eqGt5 : ∀ ω, Z ω ∈ insert b (Finset.univ.image Z) := fun ω => by simp
  have h6 : ∀ ω, 0 < prOf fun ω' => Y ω' = Y ω := fun ω => zero_lt_prOf (ω := ω) rfl
  have h8 : ∀ ω, 0 < prOf fun ω' => Z ω' = Z ω := fun ω => zero_lt_prOf (ω := ω) rfl
  rw [prOf_eq_prOf2 (q := fun ω => (Y ω, Z ω) = (a, b)) fun _ => Prod.mk_inj.symm]
  refine prOf_eq_gt_eq2 (fun ω => (Y ω, Z ω)) (fun c => prOf (fun ω => Y ω = c.1) * prOf fun ω => Z ω = c.2)
    (fun ω => mul_pos (h6 ω) (h8 ω)) _ (fun ω => Finset.mk_mem_product (hY ω) (eqGt5 ω))
    (fun _ _ => mul_nonneg (zero_le_prOf2 _) (zero_le_prOf2 _)) ?_ ?_ (a, b) (by simp)
  · rw [Finset.sum_product' (f := fun a b => prOf (fun ω => Y ω = a) * prOf fun ω => Z ω = b), ← Finset.sum_mul_sum,
      sum_mem_prOf_eq_eq Y hY, sum_mem_prOf_eq_eq Z eqGt5, one_mul]
  · simp only [fun ω => Real.log_mul (h6 ω).ne' (h8 ω).ne', neg_add, Finset.sum_add_distrib, add_div]
    rw [h, eq_sum_sub_log_prOf_eq_gt Y, eq_sum_sub_log_prOf_eq_gt Z]

end CoreLib.ImpAbbrevAbbrevAux
