module

public import Arithmetic.CoreLib.Networks.EpsilonZeroEq

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSAux6

variable {ρ κ ρ' κ' : Type} {I : Finset BitIdx} {E : Finset ℝ} {J : ImpImpImpStructure BitIdx} {W : ℝ}

def Pred2 [Fintype ρ] [Fintype κ] (J : ImpImpImpStructure BitIdx) (W : ℝ) (s : ImpImp4 BitIdx ρ κ) (r : ℝ) : Prop :=
  ∀ sh w, AddSumMul J s sh → NonnegZeroLe2 s.v sh w → r + sumMulLog s.v w ≤ W * J s

section sum
variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {s : ImpImp4 BitIdx ρ κ} {s' : ImpImp4 BitIdx ρ' κ'} {sh : κ ⊕ κ' → ℝ}
  {w : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℝ}

theorem nonnegZero_eq_gt_inl (h : NonnegZeroLe2 (s.aux16 s').v sh w) : NonnegZeroLe2 s.v (fun i => sh (.inl i)) w.toBlocks₁₁ where
  nonneg j i := h.nonneg _ _
  supp j i fn94 := h.supp (.inl j) (.inl i) fn94
  row j := by
    have := h.row (.inl j)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun i _ => h.supp (.inl j) (.inr i) rfl, add_zero] at this
  col i := by
    have := h.col (.inl i)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun j _ => h.supp (.inr j) (.inl i) rfl, add_zero] at this

theorem nonnegZero_eq_gt_inr (h : NonnegZeroLe2 (s.aux16 s').v sh w) : NonnegZeroLe2 s'.v (fun i => sh (.inr i)) w.toBlocks₂₂ where
  nonneg j i := h.nonneg _ _
  supp j i fn94 := h.supp (.inr j) (.inr i) fn94
  row j := by
    have := h.row (.inr j)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun i _ => h.supp (.inr j) (.inl i) rfl, zero_add] at this
  col i := by
    have := h.col (.inr i)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun j _ => h.supp (.inl j) (.inr i) rfl, zero_add] at this

theorem sumMul_aux_eq_sumMul (h : NonnegZeroLe2 (s.aux16 s').v sh w) :
    sumMulLog (s.aux16 s').v w = sumMulLog s.v w.toBlocks₁₁ + sumMulLog s'.v w.toBlocks₂₂ := by
  have h₁ : ∀ j i, w (.inl j) (.inr i) = 0 := fun j i => h.supp _ _ rfl
  have h₂ : ∀ j i, w (.inr j) (.inl i) = 0 := fun j i => h.supp _ _ rfl
  simp only [sumMulLog, Fintype.sum_sum_type, h₁, h₂, zero_mul, Real.negMulLog_zero, add_zero, sum_const_zero,
    zero_add]
  rfl

variable [DecidableEq ρ] [DecidableEq ρ'] (f3 : FintypeDecidableEqFintype18 I E J) (hs : s.AndAnd (Local2 I E))
  (hs' : s'.AndAnd (Local2 I E))
include f3 hs hs'

theorem addSum_eq_gt_inl (h : AddSumMul J (s.aux16 s') sh) : AddSumMul J s fun i => sh (.inl i) := fun β => by
  have h₁ := h (Sum.elim β s'.β)
  have h₂ : J ((s.aux16 s').defRescaleByImpImp (Sum.elim β s'.β)) = J (s.defRescaleByImpImp β) + J s' := f3 (s.defRescaleByImpImp β) s' hs hs'
  have h₃ : J (s.aux16 s') = J s + J s' := f3 s s' hs hs'
  simp only [h₂, h₃, Fintype.sum_sum_type] at h₁
  simp only [ImpImp4.aux16, ImpImp4.fn246, Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, sum_const_zero] at h₁
  linarith

theorem addSum_eq_gt_inr (h : AddSumMul J (s.aux16 s') sh) : AddSumMul J s' fun i => sh (.inr i) := fun β => by
  have h₁ := h (Sum.elim s.β β)
  have h₂ : J ((s.aux16 s').defRescaleByImpImp (Sum.elim s.β β)) = J s + J (s'.defRescaleByImpImp β) := f3 s (s'.defRescaleByImpImp β) hs hs'
  have h₃ : J (s.aux16 s') = J s + J s' := f3 s s' hs hs'
  simp only [h₂, h₃, Fintype.sum_sum_type] at h₁
  simp only [ImpImp4.aux16, ImpImp4.fn246, Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, sum_const_zero] at h₁
  linarith

theorem Pred2.aux16 {r r' : ℝ} (h : Pred2 J W s r) (h' : Pred2 J W s' r') : Pred2 J W (s.aux16 s') (r + r') := by
  intro sh w h6 hw
  have h₁ := h _ _ (addSum_eq_gt_inl f3 hs hs' h6) (nonnegZero_eq_gt_inl hw)
  have h₂ := h' _ _ (addSum_eq_gt_inr f3 hs hs' h6) (nonnegZero_eq_gt_inr hw)
  rw [sumMul_aux_eq_sumMul hw, f3 s s' hs hs']
  linarith

end sum

theorem sumMul_one_matrix_eq [Fintype ρ] [DecidableEq ρ] {sh : ρ → ℝ} {w : Matrix ρ ρ ℝ}
    (h : NonnegZeroLe2 (1 : Matrix ρ ρ ℤ) sh w) : sumMulLog (1 : Matrix ρ ρ ℤ) w = 0 := by
  have off : ∀ j i, i ≠ j → w j i = 0 := fun j i h8 => h.supp j i (Matrix.one_apply_ne h8.symm)
  refine sum_eq_zero fun j _ => sum_eq_zero fun i _ => ?_
  by_cases hij : i = j
  · subst hij
    have := h.row i
    rw [sum_eq_single i (fun i' _ h8 => off i i' h8) (by simp)] at this
    simp [this]
  · simp [off j i hij]

theorem pred_mul_sum [Fintype ρ] [DecidableEq ρ] (hdiag : FintypeDecidableEqImpVarPathBitIdx I E J) {x : ρ → VarPath BitIdx}
    (hx : ∀ j, Local2 I E (x j)) (β : ρ → ℝ) : Pred2 J W (ImpImp4.fn264 x β) (W * ∑ j, β j) := fun sh w _ hw => by
  have : sumMulLog (ImpImp4.fn264 x β).v w = 0 := sumMul_one_matrix_eq hw
  rw [this, hdiag x β hx, add_zero]

theorem le_sum_mem_log {P : Finset ℕ} {Δ : ℕ → ImpImpImpStructure BitIdx} : FintypeDecidableEqFintype15 I E J P Δ ↔
    ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 BitIdx ρ κ), s.AndAnd (Local2 I E) →
      ∀ r, Pred2 J (∑ ℓ ∈ P, Real.log ℓ) s r → r ≤ ∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s := by
  constructor
  · intro h ρ κ _ _ _ s hs r hr
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨sh, w, h6, hw, hle⟩ := h s hs ε hε
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hle
    linarith [hr sh w h6 hw]
  · intro h ρ κ _ _ _ s hs ε hε
    by_contra h8
    have := h s hs (∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s + ε) fun sh w h6 hw => by
      have hlt := not_le.1 fun hle => h8 ⟨sh, w, h6, hw, hle⟩
      simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hlt
      linarith
    linarith

def carrierEqAbsExistsFintypeDecidable (f3 : FintypeDecidableEqFintype18 I E J) (hdiag : FintypeDecidableEqImpVarPathBitIdx I E J) (W : ℝ) : AddSubmonoid (And4 I E × ℝ) where
  carrier := {x | ∃ a : FintypeDecidableEqFintypeImpImpBitIdx I E, x.1 = eqEq6 a.valid ∧ Pred2 J W a.s x.2}
  zero_mem' := ⟨⟨andAnd2⟩, rfl, by
    simpa [fn283] using pred_mul_sum (W := W) hdiag (x := Empty.elim) (fun j => j.elim) Empty.elim⟩
  add_mem' := by
    rintro x y ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    exact ⟨⟨aux_andAnd a.valid b.valid⟩, by rw [Prod.fst_add, ha, hb, eqEq_add_eqEq_eq], h.aux16 f3 a.valid b.valid h'⟩

end CoreLib.Networks.NSAux6
