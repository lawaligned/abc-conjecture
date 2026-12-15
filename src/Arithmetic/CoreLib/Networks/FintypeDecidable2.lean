module

public import Arithmetic.CoreLib.Networks.ImpImpFintypeZero
public import Arithmetic.CoreLib.Networks.LogImageUnionLeLogImage
import Arithmetic.CoreLib.Networks.EqCMFieldPropertiesEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
variable {F : Flat} {I : Finset BitIdx} {E : Finset ℝ}

section context
open NSFinsetInlFalse
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
private theorem aux_andAnd {Q : VarPath BitIdx → Prop} {s : ImpImp4 BitIdx ρ κ} {s' : ImpImp4 BitIdx ρ' κ'} (hs : s.AndAnd Q)
    (hs' : s'.AndAnd Q) : (s.aux16 s').AndAnd Q := by
  refine ⟨Sum.rec hs.1 hs'.1, Sum.rec (fun r => ?_) fun r => ?_⟩
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [ImpImp4.aux16, ImpImp4.fn246, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [ImpImp4.aux16, ImpImp4.fn246, hi]⟩

private theorem local2_trivObj (hE : ∀ a ∈ E, 0 < a) : Local2 I E VarPath.trivObj :=
  ⟨⟨⟨∅, NeZeroImp.trivObj_varPath_tame⟩, fun t ht => by rw [NeZeroImp.trivObj_varPath_eq_le_zero_bot_top, ite_eq_left ht]⟩,
    NeZeroImp.tame NeZeroImp.trivObj_varPath_tame (empty_subset _), hE, fun s t hs hst _ => by
      rw [NeZeroImp.trivObj_varPath_eq_le_zero_bot_top, NeZeroImp.trivObj_varPath_eq_le_zero_bot_top, ite_eq_right hs.not_ge, ite_eq_right (hs.trans_le hst).not_ge]⟩

private theorem add_trivObj_eq2 (x : VarPath BitIdx) : x.add VarPath.trivObj = x := funext fun t => by
  rw [VarPath.add, NeZeroImp.trivObj_varPath_eq_le_zero_bot_top]
  split_ifs
  exacts [sup_bot_eq _, inf_top_eq _]

private theorem ImpImpFintypeZero.finsetInl_one (Φ : ImpImpFintypeZero F I E) (p : ℕ × ℕ) : FinsetInlFalse (Φ.Φ p) p.2 p.1 := fun S hS =>
  have : Nonempty S := ⟨⟨_, hS⟩⟩
  (Φ.eqGtAbsInlOne p S).trans (F.eq_halfPerimeter _)

private theorem ImpImpFintypeZero.tendsto_eq_gt_cardMul_eqGt_eq_gt {I₁ I₂ : Finset BitIdx} (hd : Disjoint I₁ I₂) (Φ : ImpImpFintypeZero F (I₁ ∪ I₂) E)
    {s : ImpImp4 BitIdx ρ κ} {s' : ImpImp4 BitIdx ρ' κ'} (hs : s.AndAnd (Local2 (I₁ ∪ I₂) E)) (hs' : s'.AndAnd (Local2 (I₁ ∪ I₂) E))
    (h : s.Supported I₁) {x' x'' : VarPath BitIdx} (hx' : Local2 (I₁ ∪ I₂) E x') (h' : x'.Tame I₂)
    (hx'' : Local2 (I₁ ∪ I₂) E x'') (h'' : x''.Tame I₂) :
    Tendsto (fun p : ℕ × ℕ => cardMulSSup (Φ.Φ p) ((s.eqGtDefDefRescaleImpImp fun x => x.add x').aux16 s') (I₁ ∪ I₂) p.2 p.1 -
      cardMulSSup (Φ.Φ p) ((s.eqGtDefDefRescaleImpImp fun x => x.add x'').aux16 s') (I₁ ∪ I₂) p.2 p.1) fn242 (𝓝 0) := by
  rcases isEmpty_or_nonempty (ρ ⊕ ρ') with hρ | hρ
  · simp only [cardMulSSup, Fintype.card_eq_zero, Nat.cast_zero, zero_mul, sub_zero, tendsto_const_nhds]
  obtain ⟨K₁, K₁', h₁⟩ := of_exists_struct (ρ := ρ) hd hs.1 hx' h h'
  obtain ⟨K₂, K₂', h₂⟩ := of_exists_struct (ρ := ρ) hd hs.1 hx'' h h''
  have h6 := ((tendsto_eq_gt_one K₁ K₁').add (tendsto_eq_gt_one K₂ K₂')).const_mul (Fintype.card (ρ ⊕ ρ') : ℝ)
  rw [add_zero, mul_zero] at h6
  refine squeeze_zero_norm' ((zero_lt_one_and (#(I₁ ∪ I₂) + 1)).mono fun p ⟨hL, hj⟩ => ?_) h6
  have hj' : #(I₁ ∪ I₂) ≤ p.2 := by omega
  have h8 : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (eqCMFieldPropertiesEq s' (I₁ ∪ I₂) E p.2).c u ≠ 0 := by
    obtain ⟨r | r⟩ := hρ
    · obtain ⟨i, hi⟩ := hs.2 r
      exact .inl ⟨r, i, by simp [hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 r
      exact .inr ⟨(r, i, (CMFieldProperties.nonempty6 hj').some), by simp [eqCMFieldPropertiesEq, hi]⟩
  have e₁ := h₁ p.2 p.1 (eqCMAbsInlInl (Φ.Φ p) s.v s' _ p.2 h8) s.β hj (by exact_mod_cast hL) (Φ.finsetInl_one p)
  have e₂ := h₂ p.2 p.1 (eqCMAbsInlInl (Φ.Φ p) s.v s' _ p.2 h8) s.β hj (by exact_mod_cast hL) (Φ.finsetInl_one p)
  rw [cardMulSSup, cardMulSSup, ← mul_sub, sub_sub_sub_cancel_right, Real.norm_eq_abs, abs_mul, Nat.abs_cast,
    sSup_aux_absInl_aux _ (s.eqGtDefDefRescaleImpImp _) s' hj' h8, sSup_aux_absInl_aux _ (s.eqGtDefDefRescaleImpImp _) s' hj' h8]
  exact mul_le_mul_of_nonneg_left ((abs_sub_le ..).trans (add_le_add e₁ ((abs_sub_comm ..).trans_le e₂)))
    (Nat.cast_nonneg _)

end context

theorem ImpImpFintypeZero.fintypeDecidable5 (Φ : ImpImpFintypeZero F I E) : FintypeDecidableEqFintype16 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h hx' h' hd h₁ h₂
  obtain ⟨I', hI', hd', rfl⟩ : ∃ I', I₁ ⊆ I' ∧ Disjoint I' I₂ ∧ I' ∪ I₂ = I :=
    ⟨I \ I₂, subset_sdiff.2 ⟨h₁, hd⟩, sdiff_disjoint, sdiff_union_of_subset h₂⟩
  have h0 := Φ.tendsto_eq_gt_cardMul_eqGt_eq_gt hd' hs hs' (fun i => NeZeroImp.tame (h i) hI') hx' h' (local2_trivObj hx'.2.2.1)
    (NeZeroImp.tame NeZeroImp.trivObj_varPath_tame (empty_subset _))
  have h6 : (s.eqGtDefDefRescaleImpImp fun x => x.add VarPath.trivObj) = s := by simp only [add_trivObj_eq2, ImpImp4.eqGtDefDefRescaleImpImp]
  have fn94 : (s.eqGtDefDefRescaleImpImp fun x => x.add x').AndAnd (Local2 (I' ∪ I₂) E) := ⟨fun i => local2_add (hs.1 i) hx', hs.2⟩
  rw [h6] at h0
  exact sub_eq_zero.1 (tendsto_nhds_unique ((Φ.tendsto_eq_gt_cardMul (aux_andAnd fn94 hs')).sub (Φ.tendsto_eq_gt_cardMul (aux_andAnd hs hs')))
    (h0.mono_left (Ultrafilter.of_le _)))

end CoreLib.Networks
