module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace ImpAbbrevAbbrevAux
variable {Ω α β : Type*} [Fintype Ω]
open Classical in
def prOf (p : Ω → Prop) : ℝ := (Finset.univ.filter p).card / Fintype.card Ω
open Classical in
def H (Y : Ω → α) : ℝ := ∑ a ∈ Finset.univ.image Y, Real.negMulLog (prOf fun ω => Y ω = a)
def eqGtSubSectionTheorem (Y : Ω → α) (Z : Ω → β) : ℝ := H (fun ω => (Y ω, Z ω)) - H Z

section factPrime120

private theorem zero_le_prOf (p : Ω → Prop) : 0 ≤ prOf p := by
  unfold prOf; positivity

private theorem prOf_le_prOf {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : prOf p ≤ prOf q := by
  classical
  unfold prOf
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun ω hω => ?_)) (Nat.cast_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact h ω hω

private theorem prOf_le_one (p : Ω → Prop) : prOf p ≤ 1 := by
  unfold prOf
  exact div_le_one_of_le₀ (Nat.cast_le.2 (Finset.card_le_univ _)) (Nat.cast_nonneg _)

private theorem zero_lt_card (ω : Ω) : (0 : ℝ) < Fintype.card Ω :=
  Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨ω⟩)

private theorem zero_lt_prOf {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < prOf p := by
  unfold prOf
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨ω, ?_⟩)) (zero_lt_card ω)
  simpa using h

private theorem zero_lt_prOf_eq_gt_eq (Y : Ω → α) (ω : Ω) : 0 < prOf fun ω' => Y ω' = Y ω :=
  zero_lt_prOf (ω := ω) rfl

private theorem prOf_eq_gt_not [Nonempty Ω] (p : Ω → Prop) : prOf (fun ω => ¬ p ω) = 1 - prOf p := by
  classical
  have hN := (zero_lt_card (Classical.arbitrary Ω)).ne'
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) p
  rw [Finset.card_univ] at h
  unfold prOf
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hN, ← h, Nat.cast_add, add_comm]
  congr

private theorem sum_mem_prOf_eq_gt_eq_and (Y : Ω → α) (p : Ω → Prop) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, prOf (fun ω => Y ω = a ∧ p ω) = prOf p := by
  classical
  unfold prOf
  rw [← Finset.sum_div, Finset.card_eq_sum_card_fiberwise (f := Y) (t := s) fun ω _ => hs ω, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  ext ω
  simp [and_comm]

private theorem sum_mem_prOf_eq (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, prOf (fun ω => Y ω = a) ≤ 1 := by
  have h := sum_mem_prOf_eq_gt_eq_and Y (fun _ => True) hs
  simp only [and_true] at h
  exact h ▸ prOf_le_one _

private theorem eq123 (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, prOf (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := s) fun ω _ => hs ω, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g a) fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul, prOf, div_mul_eq_mul_div]

private theorem sum_div_card_eq (p : Ω → Prop) [DecidablePred p] (x y : ℝ) :
    (∑ ω, if p ω then x else y) / Fintype.card Ω = prOf p * x + prOf (fun ω => ¬ p ω) * y := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, add_div, prOf, prOf,
    div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr

private theorem eq163 [Nonempty Ω] (c : ℝ) : (∑ _ω : Ω, c) / Fintype.card Ω = c := by
  have hN := (zero_lt_card (Classical.arbitrary Ω)).ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hN]

private theorem le263 {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    (∑ ω, f ω) / Fintype.card Ω ≤ (∑ ω, g ω) / Fintype.card Ω :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

private theorem eq_sum_sub_log (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (prOf fun ω' => Y ω' = Y ω)) / Fintype.card Ω := by
  classical
  rw [eq123 Y (fun a => -Real.log (prOf fun ω' => Y ω' = a)) (s := Finset.univ.image Y)
    fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω), H]
  refine Finset.sum_congr (by congr) fun a _ => ?_
  rw [Real.negMulLog, neg_mul, mul_neg]

private theorem eq_zero81 [IsEmpty Ω] (Y : Ω → α) : H Y = 0 := by
  simp [eq_sum_sub_log]

private theorem eqGt_eq_zero3 [IsEmpty Ω] (Y : Ω → α) (Z : Ω → β) : eqGtSubSectionTheorem Y Z = 0 := by
  simp [eqGtSubSectionTheorem, eq_zero81]

private theorem le199 {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') : H Y ≤ H Z := by
  rw [eq_sum_sub_log, eq_sum_sub_log]
  exact le263 fun ω => neg_le_neg (Real.log_le_log (zero_lt_prOf_eq_gt_eq Z ω) (prOf_le_prOf fun ω' => h ω' ω))

private theorem le_sum_sub_log (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω)) (s : Finset α) (hs : ∀ ω, Y ω ∈ s)
    (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a ≤ 1) :
    H Y ≤ (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω := by
  rcases isEmpty_or_nonempty Ω with x2 | x2
  · simp [eq_zero81]
  have h6 : ∀ ω, -Real.log (prOf fun ω' => Y ω' = Y ω) ≤
      -Real.log (q (Y ω)) + q (Y ω) / (prOf fun ω' => Y ω' = Y ω) - 1 := fun ω => by
    have h := Real.log_le_sub_one_of_pos (div_pos (hq ω) (zero_lt_prOf_eq_gt_eq Y ω))
    rw [Real.log_div (hq ω).ne' (zero_lt_prOf_eq_gt_eq Y ω).ne'] at h
    linarith
  have h8 : (∑ ω, q (Y ω) / prOf fun ω' => Y ω' = Y ω) / Fintype.card Ω ≤ 1 := by
    rw [eq123 Y (fun a => q a / prOf fun ω' => Y ω' = a) hs]
    refine le_trans (Finset.sum_le_sum fun a ha => ?_) h1
    rw [mul_div_assoc', mul_comm, mul_div_assoc]
    exact mul_le_of_le_one_right (h0 a ha) (div_self_le_one _)
  have h := le263 h6
  rw [← eq_sum_sub_log, Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_div, add_div, eq163] at h
  linarith

private theorem eqGt_le_sum_sub (Y : Ω → α) (Z : Ω → β) (r : α → β → ℝ) (hr : ∀ ω, 0 < r (Y ω) (Z ω))
    (s : β → Finset α) (hs : ∀ ω, Y ω ∈ s (Z ω)) (h0 : ∀ a b, 0 ≤ r a b) (h1 : ∀ b, ∑ a ∈ s b, r a b ≤ 1) :
    eqGtSubSectionTheorem Y Z ≤ (∑ ω, -Real.log (r (Y ω) (Z ω))) / Fintype.card Ω := by
  classical
  have eqGt5 : ∀ ω, Z ω ∈ Finset.univ.image Z := fun ω => Finset.mem_image_of_mem Z (Finset.mem_univ ω)
  let e : (Σ _ : β, α) ↪ α × β := ⟨fun x => (x.2, x.1), by rintro ⟨b, a⟩ ⟨b', a'⟩ ⟨⟩; rfl⟩
  have h := le_sum_sub_log (fun ω => (Y ω, Z ω)) (fun x => prOf (fun ω => Z ω = x.2) * r x.1 x.2)
    (fun ω => mul_pos (zero_lt_prOf_eq_gt_eq Z ω) (hr ω)) (((Finset.univ.image Z).sigma s).map e)
    (fun ω => Finset.mem_map.2 ⟨⟨Z ω, Y ω⟩, Finset.mem_sigma.2 ⟨eqGt5 ω, hs ω⟩, rfl⟩)
    (fun x _ => mul_nonneg (zero_le_prOf _) (h0 _ _)) (by
      rw [Finset.sum_map, Finset.sum_sigma]
      refine le_trans (Finset.sum_le_sum fun b _ => ?_) (sum_mem_prOf_eq Z eqGt5)
      change ∑ a ∈ s b, prOf (fun ω => Z ω = b) * r a b ≤ _
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (zero_le_prOf _) (h1 b))
  have hsplit : ∀ ω, -Real.log (prOf (fun ω' => Z ω' = Z ω) * r (Y ω) (Z ω)) =
      -Real.log (prOf fun ω' => Z ω' = Z ω) + -Real.log (r (Y ω) (Z ω)) := fun ω => by
    rw [Real.log_mul (zero_lt_prOf_eq_gt_eq Z ω).ne' (hr ω).ne', neg_add]
  simp only [hsplit] at h
  rw [Finset.sum_add_distrib, add_div, ← eq_sum_sub_log] at h
  rw [eqGtSubSectionTheorem]
  linarith

private theorem eqGt_le_binEntropy_prOf_eq_gt_ne (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    eqGtSubSectionTheorem Y Z ≤ Real.binEntropy (prOf fun ω => Y ω ≠ f (Z ω)) +
      (prOf fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := by
  classical
  rcases isEmpty_or_nonempty Ω with x2 | x2
  · simp [eqGt_eq_zero3, prOf]
  have hk : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, hs (Classical.arbitrary Ω)⟩)
  set ε := prOf fun ω => Y ω ≠ f (Z ω) with hε
  have hε0 : 0 ≤ ε := zero_le_prOf _
  have h6 : ε ≤ 1 := prOf_le_one _
  have hright : prOf (fun ω => ¬ Y ω ≠ f (Z ω)) = 1 - ε := prOf_eq_gt_not _
  have h := eqGt_le_sum_sub Y Z (fun a b => if a ≠ f b then ε / s.card else 1 - ε)
    (fun ω => by
      split_ifs with hω
      · exact div_pos (zero_lt_prOf (ω := ω) hω) hk
      · exact hright ▸ zero_lt_prOf (ω := ω) hω)
    (fun _ => s) hs (fun a b => by split_ifs; exacts [div_nonneg hε0 hk.le, sub_nonneg.2 h6])
    (fun b => by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have h8 : ((s.filter fun a => a ≠ f b).card : ℝ) ≤ s.card :=
        Nat.cast_le.2 (Finset.card_filter_le _ _)
      have h9 : ((s.filter fun a => ¬ a ≠ f b).card : ℝ) ≤ 1 := by
        refine Nat.cast_le_one.2 (Finset.card_le_one.2 fun a ha a' ha' => ?_)
        rw [not_not.1 (Finset.mem_filter.1 ha).2, not_not.1 (Finset.mem_filter.1 ha').2]
      have h₁ := mul_le_mul_of_nonneg_right h8 (div_nonneg hε0 hk.le)
      have h₂ := mul_le_mul_of_nonneg_right h9 (sub_nonneg.2 h6)
      rw [mul_div_cancel₀ _ hk.ne'] at h₁
      linarith)
  simp only [apply_ite fun x => -Real.log x] at h
  rw [sum_div_card_eq, hright, ← hε] at h
  have h10 : ε * -Real.log (ε / s.card) = ε * -Real.log ε + ε * Real.log s.card := by
    rcases hε0.eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [Real.log_div h0.ne' hk.ne']; ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  linarith

private theorem le_log_card (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) : H Y ≤ Real.log s.card := by
  rcases isEmpty_or_nonempty Ω with x2 | x2
  · simpa only [eq_zero81] using Real.log_natCast_nonneg s.card
  have hk : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, hs (Classical.arbitrary Ω)⟩)
  have h := le_sum_sub_log Y (fun _ => (s.card : ℝ)⁻¹) (fun _ => inv_pos.2 hk) s hs (fun _ _ => (inv_pos.2 hk).le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk.ne'])
  rwa [eq163, Real.log_inv, neg_neg] at h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*} [∀ i, Fintype (Θ i)]

end factPrime120

theorem eqGt_le3 (Y : Ω → α) (Z : Ω → β) : eqGtSubSectionTheorem Y Z ≤ H Y := by
  classical
  have hY : ∀ ω, Y ω ∈ Finset.univ.image Y := fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  rw [eq_sum_sub_log]
  exact eqGt_le_sum_sub Y Z (fun a _ => prOf fun ω => Y ω = a) (zero_lt_prOf_eq_gt_eq Y) (fun _ => Finset.univ.image Y) hY
    (fun _ _ => zero_le_prOf _) fun _ => sum_mem_prOf_eq Y hY
theorem field119 [Fintype α] (Y : Ω → α) (Z : Ω → β) (f : β → α) :
    eqGtSubSectionTheorem Y Z ≤ Real.binEntropy (prOf fun ω => Y ω ≠ f (Z ω)) +
      (prOf fun ω => Y ω ≠ f (Z ω)) * Real.log (Fintype.card α) :=
  eqGt_le_binEntropy_prOf_eq_gt_ne Y Z f Finset.univ fun _ => Finset.mem_univ _
variable {γ : Type*}
theorem zero_le_prOf2 (p : Ω → Prop) : 0 ≤ prOf p := zero_le_prOf p
theorem prOf_le_one2 (p : Ω → Prop) : prOf p ≤ 1 := prOf_le_one p
theorem zero_le24 (Y : Ω → α) : 0 ≤ H Y := by
  rw [eq_sum_sub_log]
  exact div_nonneg (Finset.sum_nonneg fun ω _ => neg_nonneg.2 (Real.log_nonpos (zero_le_prOf2 _) (prOf_le_one2 _)))
    (Nat.cast_nonneg _)
theorem le131 {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') : H Y ≤ H Z :=
  le199 h
theorem eq204 {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' ↔ Y ω = Y ω') : H Y = H Z :=
  le_antisymm (le131 fun ω ω' => (h ω ω').1) (le131 fun ω ω' => (h ω ω').2)
theorem comp_eq2 {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (Y : Ω → α) : H (Y ∘ e) = H Y := by
  classical
  have hpr : ∀ p : Ω → Prop, prOf (fun ω' => p (e ω')) = prOf p := fun p => by
    unfold prOf
    rw [Fintype.card_congr e]
    congr 2
    exact Finset.card_equiv e fun ω' => by simp
  rw [eq_sum_sub_log, eq_sum_sub_log, Fintype.card_congr e, ← e.sum_comp]
  congr 1
  exact Finset.sum_congr rfl fun ω' _ => by rw [← hpr fun ω => Y ω = Y (e ω')]; rfl
theorem le_log_card2 [Fintype α] (Y : Ω → α) : H Y ≤ Real.log (Fintype.card α) :=
  le_log_card Y fun _ => Finset.mem_univ _
theorem eq_sum_sub_log_prOf_eq_gt (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (prOf fun ω' => Y ω' = Y ω)) / Fintype.card Ω := eq_sum_sub_log Y
theorem eq_log_card [Fintype α] [Nonempty Ω] {Y : Ω → α} (h : ∀ a, prOf (fun ω => Y ω = a) = 1 / Fintype.card α) :
    H Y = Real.log (Fintype.card α) := by
  rw [eq_sum_sub_log]
  simp only [h, one_div, Real.log_inv, neg_neg]
  exact eq163 _
theorem le_add10 (Y : Ω → α) (Z : Ω → β) : H (fun ω => (Y ω, Z ω)) ≤ H Y + H Z := by
  have := eqGt_le3 Y Z
  rw [eqGtSubSectionTheorem] at this; linarith
theorem eq_gt_eq_add {Y : Ω → α} {Z : Ω → β} (h : ∀ a b, prOf (fun ω => Y ω = a ∧ Z ω = b) =
    prOf (fun ω => Y ω = a) * prOf fun ω => Z ω = b) : H (fun ω => (Y ω, Z ω)) = H Y + H Z := by
  rw [eq_sum_sub_log, eq_sum_sub_log Y, eq_sum_sub_log Z, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Prod.mk.injEq]
  rw [h, Real.log_mul (zero_lt_prOf_eq_gt_eq Y ω).ne' (zero_lt_prOf_eq_gt_eq Z ω).ne', neg_add]
theorem eqGt_le_binEntropy_prOf (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    eqGtSubSectionTheorem Y Z ≤ Real.binEntropy (prOf fun ω => Y ω ≠ f (Z ω)) +
      (prOf fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := eqGt_le_binEntropy_prOf_eq_gt_ne Y Z f s hs
end ImpAbbrevAbbrevAux

end CoreLib
