module

public import Arithmetic.CoreLib.Networks.SSupLeSSup
public import Arithmetic.CoreLib.Networks.EqCMFieldPropertiesEq
import Arithmetic.CoreLib.Networks.TypeEqGt
import Arithmetic.CoreLib.Networks.SSupLe

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSAbsInlFalse
open NSFinsetInlFalse
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset BitIdx} {j : ℕ}
  (φ : ImpFintypeImp (BoolAbbrevFinset E))

abbrev sSupAbsInlTheorem (φ : ImpFintypeImp (BoolAbbrevFinset E)) (s : ImpImp4 BitIdx ρ κ) (I : Finset BitIdx) (j : ℕ) : ℝ :=
  φ.sSupAbsExistsImpZero (eq21 s I E j) (absInlFalse5 s I E j)

theorem eqCM_ne_zero {s : ImpImp4 BitIdx ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) : ∃ u, (eqCMFieldPropertiesEq s I E j).c u ≠ 0 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
  exact ⟨(r, i, (CMFieldProperties.nonempty6 hj).some), Int.cast_ne_zero.2 hi⟩

theorem ne_zero30 {s : ImpImp4 BitIdx ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) : eq21 s I E j ≠ 0 := by
  obtain ⟨⟨r, i, ω⟩, hu⟩ := eqCM_ne_zero (E := E) h hj
  exact Function.ne_iff.2 ⟨absInlFalse4 s I E j r i ω, (NSTypeEqGt.absInl_eq2 r i ω).symm ▸ hu⟩

omit [Fintype ρ] [Fintype κ] in
theorem ne_zero23 [DecidableEq ρ] [Nonempty ρ] {s : ImpImp4 BitIdx ρ κ} {Q : VarPath BitIdx → Prop} (hs : s.AndAnd Q) :
    s.v ≠ 0 := fun h => by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  simpa [h] using hi r

theorem sSup_eq_sSup {s : ImpImp4 BitIdx ρ κ} {σ : ImpImp4 BitIdx ρ' κ'} {f : ρ → ρ'} {g : κ → κ'} (hf : Function.Injective f)
    (hg : Function.Injective g) (fn94 : ∀ r i, σ.v (f r) (g i) = s.v r i)
    (h0 : ∀ r i, σ.v r i ≠ 0 → r ∈ Set.range f ∧ i ∈ Set.range g) (hx : ∀ i, σ.x (g i) = s.x i)
    (hβ : ∀ i, σ.β (g i) = s.β i) (hs : s.v ≠ 0) (hj : #I ≤ j) : sSupAbsInlTheorem φ σ I j = sSupAbsInlTheorem φ s I j := by
  rw [sSupAbsInlTheorem, sSupAbsInlTheorem, ← eqCM_inl_false_absInl, ← eqCM_inl_false_absInl]
  refine (Struct28.eq147 (N := eqCMFieldPropertiesEq σ I E j) (N' := eqCMFieldPropertiesEq s I E j) φ _ (fun u => (f u.1, g u.2.1, u.2.2))
    ?_ (fun u => congrArg Int.cast (fn94 _ _)) ?_ (eqCM_ne_zero hs hj) ?_).symm
  · rintro ⟨r, i, ω⟩ hu
    by_contra h6
    obtain ⟨⟨r, rfl⟩, i, rfl⟩ := h0 r i (Int.cast_ne_zero.1 h6)
    exact hu ⟨(r, i, ω), rfl⟩
  · rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ ((_ | _) | a) <;> simp [eqCMFieldPropertiesEq, absInlFalse4, hf.eq_iff, hg.eq_iff, hx]
  · rintro ⟨r, i, ω⟩
    simp [eqCMFieldPropertiesEq, absInlFalse4, absInlFalse5, hx, hβ]

def fn211 (s : ImpImp4 BitIdx ρ κ) (s' : ImpImp4 BitIdx ρ' κ') (v : Matrix ρ κ ℤ) (v' : Matrix ρ' κ' ℤ) :
    ImpImp4 BitIdx (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks v 0 0 v', (s.aux16 s').x, (s.aux16 s').β⟩

theorem sSup_zero_eq_sSup2 {s : ImpImp4 BitIdx ρ κ} (s' : ImpImp4 BitIdx ρ' κ') (hs : s.v ≠ 0) (hj : #I ≤ j) :
    sSupAbsInlTheorem φ (fn211 s s' s.v 0) I j = sSupAbsInlTheorem φ s I j := by
  refine sSup_eq_sSup φ Sum.inl_injective Sum.inl_injective (fun _ _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) hs hj
  rintro (r | r) (i | i) <;> simp [fn211]

theorem sSup_zero_eq_sSup (s : ImpImp4 BitIdx ρ κ) {s' : ImpImp4 BitIdx ρ' κ'} (hs : s'.v ≠ 0) (hj : #I ≤ j) :
    sSupAbsInlTheorem φ (fn211 s s' 0 s'.v) I j = sSupAbsInlTheorem φ s' I j := by
  refine sSup_eq_sSup φ Sum.inr_injective Sum.inr_injective (fun _ _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) hs hj
  rintro (r | r) (i | i) <;> simp [fn211]

private theorem aux_eq_zero_add (s : ImpImp4 BitIdx ρ κ) (s' : ImpImp4 BitIdx ρ' κ') :
    eq21 (s.aux16 s') I E j = eq21 (fn211 s s' s.v 0) I E j + eq21 (fn211 s s' 0 s'.v) I E j := by
  funext z
  simp only [eq21, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ?_
  by_cases h : z = absInlFalse4 (s.aux16 s') I E j r i ω
  · rw [ite_eq_left h, ite_eq_left (by exact h), ite_eq_left (by exact h)]
    rcases r with r | r <;> rcases i with i | i <;> simp [fn211, ImpImp4.aux16, ImpImp4.fn246]
  · rw [ite_eq_right h, ite_eq_right (by exact h), ite_eq_right (by exact h), add_zero]

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
theorem aux_ne_zero2 {s : ImpImp4 BitIdx ρ κ} {s' : ImpImp4 BitIdx ρ' κ'} (h : s.v ≠ 0 ∨ s'.v ≠ 0) : (s.aux16 s').v ≠ 0 := fun h0 => by
  have h1 := Matrix.fromBlocks_inj.1 (h0.trans Matrix.fromBlocks_zero.symm)
  exact h.elim (· h1.1) (· h1.2.2.2)

theorem exp_sSup_aux_div {s : ImpImp4 BitIdx ρ κ} {s' : ImpImp4 BitIdx ρ' κ'} (hs : s.v ≠ 0) (hs' : s'.v ≠ 0) (hj : #I ≤ j)
    (hG : 0 < φ.G) : Real.exp (sSupAbsInlTheorem φ (s.aux16 s') I j / φ.G) ≤
      Real.exp (sSupAbsInlTheorem φ s I j / φ.G) + Real.exp (sSupAbsInlTheorem φ s' I j / φ.G) := by
  classical
  set T : Bool → _ := fun b => if b then eq21 (fn211 s s' s.v 0) I E j else eq21 (fn211 s s' 0 s'.v) I E j
  have hT : ∑ b, T b = eq21 (s.aux16 s') I E j := by simp [T, aux_eq_zero_add]
  have h := φ.exp_sSup_sum_div T (absInlFalse5 (s.aux16 s') I E j) le_rfl hG (hT ▸ ne_zero30 (aux_ne_zero2 (.inl hs)) hj)
  rw [hT] at h
  refine h.trans ((sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le).trans_eq ?_)
  rw [Fintype.sum_bool, ← sSup_zero_eq_sSup2 φ s' hs hj, ← sSup_zero_eq_sSup φ s hs' hj]
  rfl

theorem eqOne_eqCM_inl_false {M : Type} [Fintype M] {S : Finset (BoolAbbrevFinset E)} (ho : .inl false ∈ S) (m₀ : M)
    {s : ImpImp4 BitIdx ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    (eqOneEq ho m₀ (eqCMFieldPropertiesEq s I E j)).val φ (.inl false) (fun a => absInlFalse5 s I E j (.inl false) a.1) =
      sSupAbsInlTheorem φ s I j + φ.g S * Real.log (Fintype.card M) :=
  (eqOne_eq_gt_one φ ho m₀ (eqCM_ne_zero hs hj) _).trans (congrArg (· + _) (eqCM_inl_false_absInl φ s))

theorem sSup_aux_eq_sSup {s : ImpImp4 BitIdx ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    sSupAbsInlTheorem φ (s.aux16 s) I j = sSupAbsInlTheorem φ s I j + φ.g univ * Real.log 2 := by
  have h := eqOne_eqCM_inl_false φ (mem_univ _) false hs hj
  rw [Fintype.card_bool, Nat.cast_ofNat] at h
  rw [← h, sSupAbsInlTheorem, ← eqCM_inl_false_absInl]
  refine (Struct28.eq147 (N := eqCMFieldPropertiesEq (s.aux16 s) I E j) (N' := eqOneEq (mem_univ _) false (eqCMFieldPropertiesEq s I E j)) φ _
    (fun u => if u.2 then (.inl u.1.1, .inl u.1.2.1, u.1.2.2) else (.inr u.1.1, .inr u.1.2.1, u.1.2.2))
    ?_ ?_ ?_ ((eqCM_ne_zero hs hj).elim fun u hu => ⟨(u, false), hu⟩) ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨((r, i, ω), true), rfl⟩ hu
    · exact Int.cast_zero
    · exact Int.cast_zero
    · exact absurd ⟨((r, i, ω), false), rfl⟩ hu
  · rintro ⟨u, _ | _⟩ <;> rfl
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ ⟨⟨r', i', ω'⟩, _ | _⟩ ((_ | _) | a) <;>
      simp [eqOneEq, eqCMFieldPropertiesEq, absInlFalse4, ImpImp4.aux16, ImpImp4.fn246]
  · rintro ⟨u, _ | _⟩ <;> rfl

private def absInlFalseInlInr : BoolAbbrevFinset E → StructVariableDef (ρ ⊕ ρ') (κ ⊕ κ') I j → ℕ
  | .inl false, (.inl (.inr _), _) => 1
  | .inl true, (.inr (.inl _), _) => 1
  | _, _ => 0

theorem sSup_aux_le_sSup (s : ImpImp4 BitIdx ρ κ) (u : Matrix ρ κ' ℤ) (s' : ImpImp4 BitIdx ρ' κ') (hs : (s.aux16 s').v ≠ 0) (hj : #I ≤ j) :
    sSupAbsInlTheorem φ (s.aux16 s') I j ≤ sSupAbsInlTheorem φ (s.fn246 u s') I j := by
  refine sSup_le_sSup5 φ absInlFalseInlInr 1 (fun x hx => ?_) (fun x => ?_) (ne_zero30 hs hj) _
  · obtain ⟨r, i, ω, rfl, fn94⟩ := NSTypeEqGt.eq_absInl_and_ne hx
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, absInlFalseInlInr, absInlFalse4, ImpImp4.fn246] at fn94 ⊢
  by_cases hx : ∃ r i ω, x = absInlFalse4 (s.aux16 s') I E j r i ω
  · obtain ⟨r, i, ω, rfl⟩ := hx
    rw [NSTypeEqGt.absInl_eq2, show eq21 (s.fn246 u s') I E j (absInlFalse4 (s.aux16 s') I E j r i ω) = _ from
      NSTypeEqGt.absInl_eq2 r i ω]
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, absInlFalseInlInr, absInlFalse4, ImpImp4.aux16, ImpImp4.fn246]
  · have h0 (w : Matrix ρ κ' ℤ) : eq21 (s.fn246 w s') I E j x = 0 := by_contra fun h =>
      let ⟨r, i, ω, h1, _⟩ := NSTypeEqGt.eq_absInl_and_ne h
      hx ⟨r, i, ω, h1⟩
    rw [h0 u, ite_self]
    exact h0 0

end CoreLib.Networks.NSAbsInlFalse
