module

public import Arithmetic.CoreLib.Networks.ImpImpFintypeZero
import Arithmetic.CoreLib.Networks.SSupEqEqOneEq
import Arithmetic.CoreLib.Networks.EqEqLeMulLogRatio

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
open NSAbsInlFalse NSFinsetInlFalse
variable {F : Flat} {I : Finset BitIdx} {E : Finset ℝ}

theorem Local2.move {x : VarPath BitIdx} (hx : Local2 I E x) {g : Equiv.Perm (Sample BitIdx)} (hg : Renaming g I) :
    Local2 I E (x.move g) := local2_move hx hg

section aux
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

private theorem cardMul_le_cardMul_add {φ : ImpFintypeImp (BoolAbbrevFinset E)} {s : ImpImp4 BitIdx ρ κ} {s' : ImpImp4 BitIdx ρ' κ'} {j : ℕ} {L c : ℝ}
    (hc : Fintype.card ρ' = Fintype.card ρ) (h : Nonempty ρ → sSupAbsInlTheorem φ s' I j ≤ sSupAbsInlTheorem φ s I j + c) :
    cardMulSSup φ s' I j L ≤ cardMulSSup φ s I j L + Fintype.card ρ * c := by
  rw [cardMulSSup, cardMulSSup, hc, ← mul_add]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · exact mul_le_mul_of_nonneg_left (by linarith [h hρ]) (Nat.cast_nonneg _)

private theorem cardMul_eq_cardMul {φ : ImpFintypeImp (BoolAbbrevFinset E)} {s : ImpImp4 BitIdx ρ κ} {s' : ImpImp4 BitIdx ρ' κ'} {j : ℕ} {L : ℝ}
    (hc : Fintype.card ρ' = Fintype.card ρ) (h : Nonempty ρ → sSupAbsInlTheorem φ s' I j = sSupAbsInlTheorem φ s I j) :
    cardMulSSup φ s' I j L = cardMulSSup φ s I j L := by
  rw [cardMulSSup, cardMulSSup, hc]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · exact congrArg (fun a => _ * (a - _)) (h hρ)

private theorem sSup_eq_cardMul_div [Nonempty ρ] (φ : ImpFintypeImp (BoolAbbrevFinset E)) (s : ImpImp4 BitIdx ρ κ) (j : ℕ) (L : ℝ) : sSupAbsInlTheorem φ s I j =
    cardMulSSup φ s I j L / Fintype.card ρ + L * (Real.log (Fintype.card ρ) + fn83 I j) := by
  rw [cardMulSSup, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), sub_add_cancel]

variable [DecidableEq ρ] [DecidableEq ρ'] (Φ : ImpImpFintypeZero F I E)

private theorem ImpImpFintypeZero.eq_zero110 [IsEmpty ρ] {s : ImpImp4 BitIdx ρ κ} (hs : s.AndAnd (Local2 I E)) : Φ.q s = 0 :=
  eq141 (Φ.tendsto_eq_gt_cardMul hs) tendsto_const_nhds (.of_forall fun _ => by simp [cardMulSSup])

private theorem ImpImpFintypeZero.aux_eq_add {s : ImpImp4 BitIdx ρ κ} {s' : ImpImp4 BitIdx ρ' κ'} (hs : s.AndAnd (Local2 I E))
    (hs' : s'.AndAnd (Local2 I E)) (h : IsEmpty ρ ∨ IsEmpty ρ') : Φ.q (s.aux16 s') = Φ.q s + Φ.q s' := by
  rcases h with h | h
  · rw [Φ.eq_zero110 hs, zero_add]
    refine eq141 (Φ.tendsto_eq_gt_cardMul (aux_andAnd hs hs')) (Φ.tendsto_eq_gt_cardMul hs')
      ((zero_lt_one_and #I).mono fun p hp => cardMul_eq_cardMul (by simp) fun _ => ?_)
    rw [← sSup_zero_eq_sSup _ s (ne_zero23 hs') hp.2, ← Subsingleton.elim s.v 0]
    rfl
  · rw [Φ.eq_zero110 hs', add_zero]
    refine eq141 (Φ.tendsto_eq_gt_cardMul (aux_andAnd hs hs')) (Φ.tendsto_eq_gt_cardMul hs)
      ((zero_lt_one_and #I).mono fun p hp => cardMul_eq_cardMul (by simp) fun _ => ?_)
    rw [← sSup_zero_eq_sSup2 _ s' (ne_zero23 hs) hp.2, ← Subsingleton.elim s'.v 0]
    rfl

end aux

namespace ImpImpFintypeZero
variable (Φ : ImpImpFintypeZero F I E)

theorem fintypeDecidable13 : FintypeDecidableEqFintype11 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' p p' q hs hs' h h' fn94 hq
  have hc : Fintype.card ρ' = Fintype.card ρ := by
    have := Matrix.trace_mul_comm p p'
    rwa [h, h', Matrix.trace_one, Matrix.trace_one, Nat.cast_inj] at this
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have : IsEmpty ρ' := Fintype.card_eq_zero_iff.1 (hc.trans Fintype.card_eq_zero)
    exact ((Φ.eq_zero110 hs').trans (Φ.eq_zero110 hs).symm).le
  have : Nonempty ρ' := Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos)
  obtain ⟨K, hK⟩ := eqEq_le_mul_logRatio Φ (zero_lt11 hs)
  refine le144 (Φ.tendsto_eq_gt_cardMul hs') (Φ.tendsto_eq_gt_cardMul hs) (Fintype.card ρ * (Real.log (Fintype.card κ') * K)) 0
    ((zero_lt_one_and #I).mono fun r hr => ?_)
  rw [zero_div, add_zero, mul_assoc, mul_assoc]
  refine cardMul_le_cardMul_add hc fun _ => (sSup_le_sSup_add_eqEq_mul_log _ p q fn94 hq (ne_zero23 hs) (ne_zero23 hs') hr.2).trans ?_
  linarith [mul_le_mul_of_nonneg_left (hK r) (Real.log_natCast_nonneg (Fintype.card κ'))]

theorem fintypeDecidable22 : FintypeDecidableEqFintype12 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s u s' hs hs' hu
  have hsum := aux_andAnd hs hs'
  refine le_of_tendsto_of_tendsto (Φ.tendsto_eq_gt_cardMul hsum) (Φ.tendsto_eq_gt_cardMul hu)
    (((zero_lt_one_and #I).mono fun p hp => ?_).filter_mono (Ultrafilter.of_le _))
  simpa using cardMul_le_cardMul_add (c := 0) rfl fun _ =>
    (sSup_aux_le_sSup (Φ.Φ p) s u s' (ne_zero23 hsum) hp.2).trans_eq (add_zero _).symm

theorem fintypeDecidable43 : FintypeDecidableEqFintype17 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' g hs hs' hg
  have hm : (s.eqGtDefDefRescaleImpImp (VarPath.move g)).AndAnd (Local2 I E) := ⟨fun i => (hs.1 i).move hg, hs.2⟩
  refine eq141 (Φ.tendsto_eq_gt_cardMul (aux_andAnd hm hs')) (Φ.tendsto_eq_gt_cardMul (aux_andAnd hs hs'))
    ((zero_lt_one_and #I).mono fun p hp => cardMul_eq_cardMul rfl fun hρ => sSup_eqGt_move_aux _ s s' hg ?_ hp.2)
  rcases nonempty_sum.1 hρ with _ | _
  exacts [.inl (ne_zero23 hs), .inr (ne_zero23 hs')]

theorem fintypeDecidable9 : FintypeDecidableEqFintype19 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' hs hs'
  by_cases hρ : IsEmpty ρ ∨ IsEmpty ρ'
  · exact (Φ.aux_eq_add hs hs' hρ).le
  obtain ⟨_, _⟩ : Nonempty ρ ∧ Nonempty ρ' := by simpa [not_or] using hρ
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  obtain ⟨K', hK'⟩ := Φ.bdd s' hs'
  obtain ⟨C, hC⟩ := one_le_and_le_of_exists_zero Φ (zero_lt11 hs)
  set B : ℝ := Fintype.card ρ + Fintype.card ρ'
  have hb : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have hb' : (1 : ℝ) ≤ Fintype.card ρ' := Nat.one_le_cast.2 Fintype.card_pos
  have hB : 0 ≤ B * Real.log B := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  refine le144 (Φ.tendsto_eq_gt_cardMul (aux_andAnd hs hs')) ((Φ.tendsto_eq_gt_cardMul hs).add (Φ.tendsto_eq_gt_cardMul hs'))
    (B * Real.log B * C) (2 * max K K' ^ 2) ?_
  filter_upwards [zero_lt_one_and #I, hK, hK', tendsto_eq_gt_one_atTop.eventually_ge_atTop (max K K')] with p hp h1 h2 hL
  have h6 : (0 : ℝ) < p.1 := Nat.cast_pos.2 hp.1
  obtain ⟨hG, hG'⟩ := hC p hp.1
  have h := exp_sSup_aux_div (Φ.Φ p) (ne_zero23 hs) (ne_zero23 hs') hp.2 (h6.trans_le hG)
  rw [sSup_eq_cardMul_div _ s _ p.1, sSup_eq_cardMul_div _ s' _ p.1] at h
  have h3 := add_mul_sub_mul h6 hG hL hb hb' (h1.trans (le_max_left ..)) (h2.trans (le_max_right ..)) h
  rw [cardMulSSup, Fintype.card_sum, Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hG') hB]

theorem fintypeDecidable14 : FintypeDecidableEqFintype13 I E Φ.q := by
  intro ρ κ _ _ _ s hs
  refine le_antisymm ((Φ.fintypeDecidable9 s s hs hs).trans_eq (two_mul _).symm) ?_
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ((Φ.aux_eq_add hs hs (.inl hρ)).trans (two_mul _).symm).ge
  obtain ⟨C, hC⟩ := one_le_and_le_of_exists_zero Φ (zero_lt11 hs)
  refine le_of_tendsto_of_tendsto ((Φ.tendsto_eq_gt_cardMul hs).const_mul 2) (Φ.tendsto_eq_gt_cardMul (aux_andAnd hs hs))
    (((zero_lt_one_and #I).mono fun p hp => ?_).filter_mono (Ultrafilter.of_le _))
  have hb : (0 : ℝ) < Fintype.card ρ := Nat.cast_pos.2 Fintype.card_pos
  have h := sSup_aux_eq_sSup (Φ.Φ p) (ne_zero23 hs) hp.2
  have h2 := mul_le_mul_of_nonneg_left (hC p hp.1).1 (mul_nonneg hb.le (Real.log_nonneg one_le_two))
  rw [sSupAbsInlTheorem, sSupAbsInlTheorem, univ_eq2 Φ hp.1] at h
  simp only [cardMulSSup, h, Fintype.card_sum, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero hb.ne']
  linarith

theorem fintypeDecidable38 {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (h : ∀ p : ℕ × ℕ, 0 < p.1 → ∀ {X : BoolAbbrevFinset E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      (Φ.Φ p).val ((ℓ : ℚ) • T) = (Φ.Φ p).val T - 1) : FintypeDecidableEqFintypeDecidableEqImpImp I E Φ.q ℓ := by
  intro ρ κ _ _ _ _ s i hs hs'
  exact eq141 (Φ.tendsto_eq_gt_cardMul hs') (Φ.tendsto_eq_gt_cardMul hs) ((zero_lt_one_and #I).mono fun p hp =>
    cardMul_eq_cardMul rfl fun _ => sSup_eqEq_one_eq _ s i ℓ (Nat.cast_ne_zero.2 hℓ) (h p hp.1) (ne_zero23 hs)
      (ne_zero23 hs') hp.2)

end ImpImpFintypeZero
end CoreLib.Networks
