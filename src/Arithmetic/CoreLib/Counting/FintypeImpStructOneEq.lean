module

public import Arithmetic.CoreLib.Counting.F670928AddEq
public import Arithmetic.CoreLib.Counting.CardImpEqCardPowCard

@[expose] public section

namespace CoreLib.Counting.Pred28
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary)
open Fintype (card)
noncomputable section

lemma indic_eq_gt_mul {abbrev2 Λ A bool : Type} [Fintype abbrev2] [Fintype A] [Fintype bool] {sd : Λ → Bool} (G : (Λ → F) → A → GroupRing)
    (nm : (Λ → F) → A → bool → F) (b : (bool → F) → ℝ)
    (hb : ∀ ν, CutOutInWeight sd (b ν) fun z => ∑ a, indic (nm z a = ν) * G z a) (P : (abbrev2 → Λ → F) → (abbrev2 → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → P z a → P z' a') {B : ℝ}
    (hB : ∀ z a, P z a → (∀ t, G (z t) (a t) ≠ 0) → ∑ t, b (nm (z t) (a t)) ≤ B) :
    CutOutInWeight (fun p : abbrev2 × Λ => sd p.2) (B + (card abbrev2 * card bool : ℕ)) fun z =>
      ∑ a : abbrev2 → A, indic (P (fun t l => z (t, l)) a) * ∏ t, G (fun l => z (t, l)) (a t) := by
  let StructOneEq : (abbrev2 → bool → F) → Prop := fun ν =>
    ∃ z a, (∀ t, nm (z t) (a t) = ν t) ∧ P z a ∧ ∀ t, G (z t) (a t) ≠ 0
  have one : ∀ ν, CutOutInWeight (fun p : abbrev2 × Λ => sd p.2) B fun z => indic (StructOneEq ν) *
      ∏ t, ∑ a, indic (nm (fun l => z (t, l)) a = ν t) * G (fun l => z (t, l)) a := fun ν => by
    by_cases hν : StructOneEq ν
    · obtain ⟨z, a, e, p, g⟩ := id hν
      refine ((CutOutInWeight.aux5 fun t => (hb (ν t)).eq_gt_eq_gt2 (t, ·) fun _ => rfl).mono ?_).congr fun _ => by
        rw [indic_eq_one hν, one_mul]
      simpa only [e] using hB z a p g
    · exact CutOutInWeight.trivObj.congr fun _ => by rw [indic_eq_zero hν, zero_mul]
  refine (CutOutInWeight.eq33 (by simp [← pow_mul, mul_comm]) one).congr fun z => ?_
  simp only [← sum_prod_eq_prod, mul_sum, prod_mul_distrib, prod_indic_eq_indic, ← funext_iff]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_left_comm (indic (StructOneEq _)), sum_indic_eq_indic]
  by_cases g : ∀ t, G (fun l => z (t, l)) (a t) ≠ 0
  · exact congrArg (· * _)
      (indic_eq_indic ⟨fun p => ⟨_, _, fun _ => rfl, p, g⟩, fun ⟨z', a', e, p, _⟩ => hP _ _ _ _ e p⟩)
  · obtain ⟨t, ht⟩ := not_forall.1 g
    rw [prod_eq_zero (mem_univ t) (not_not.1 ht), mul_zero, mul_zero]

variable {T : ℕ} {Q Λ S : Type}

def eqEq (q : Q) : Λ ⊕ Bool × S → Q × Λ ⊕ Bool × Q × S := Sum.map (q, ·) fun p => (p.1, q, p.2)
def one5 (x : BoolCube T → Q × Λ ⊕ Bool × Q × S → F) (t : BoolCube T × Q) : Λ ⊕ Bool × S → F := fun v => x t.1 (eqEq t.2 v)

lemma existsFintype_card_boolCube_imp [Fintype Q] [Fintype S] {Δ : ℕ} {B : ℝ} {Φ : ((BoolCube T × Q) × (Λ ⊕ Bool × S) → F) → GroupRing} (c : Bool)
    (H : CutOutInWeight (fun p => Sum.elim (fun _ => false) (fun q : Bool × S => q.1 == c) p.2) B Φ)
    (hB : B ≤ (card (Q × S) * 2 ^ T : ℕ) - Δ) :
    ExistsFintypeImp2 (card (BoolCube T → Q × S → F) / 2 ^ Δ) (fun (q : (BoolCube T → Q × Λ → F) × (BoolCube T → Q × S → F)) b =>
      Φ fun p => one5 (fn251 q.1 (cond c q.2 b) (cond c b q.2)) p.1 p.2) := by
  refine ((ExistsFintypeImp2.comp H (fun q p => one5 (fn251 q.1 q.2 q.2) p.1 p.2) fun b p => one5 (fn251 0 b b) p.1 p.2).mono
    ?_).congr fun q b => congrArg Φ (funext fun p => ?_)
  · refine (Real.rpow_le_rpow_of_exponent_le one_le_two hB).trans_eq ?_
    rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast, card_imp_eq_card_pow_card, card_imp_eq_card_pow_card]
    simp [pow_mul]
  · rcases p with ⟨t, l | ⟨_ | _, s⟩⟩ <;> cases c <;> rfl

lemma fintypeImp_struct_one_eq [Fintype Q] [Fintype Λ] [Fintype S] {A bool : Type} [Fintype A] [Fintype bool] {Struct60 : Frame}
    {h i c m m' : ℕ} (hF : Struct60.Flat i (i + 1) h) (G : (Λ ⊕ Bool × S → F) → A → GroupRing)
    (nm : (Λ ⊕ Bool × S → F) → A → bool → F) (b : (bool → F) → Bool → ℝ)
    (hG : ∀ z a, SupportedBetween 0 i (G z a) ∧ nrm Struct60.D (G z a) ≤ 2 ^ m) (hA : card A ≤ 2 ^ m')
    (hc : c + card (BoolCube T × Q) * (m' + m) ≤ h)
    (hb : ∀ ν c, CutOutInWeight (Sum.elim (fun _ => false) fun q : Bool × S => q.1 == c) (b ν c)
      fun z => ∑ a, indic (nm z a = ν) * G z a)
    (Pred12 abbrevDivNotEq : (BoolCube T × Q → Λ ⊕ Bool × S → F) → (BoolCube T × Q → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → (Pred12 z a → Pred12 z' a') ∧ (abbrevDivNotEq z' a' → abbrevDivNotEq z a))
    (hB : ∀ z a, Pred12 z a → ¬ abbrevDivNotEq z a → (∀ t, G (z t) (a t) ≠ 0) →
      ∑ t, (b (nm (z t) (a t)) false + b (nm (z t) (a t)) true) ≤
        2 * ((card (Q × S) * 2 ^ T : ℕ) - Struct60.Δ - (card (BoolCube T × Q) * card bool : ℕ))) :
    FintypeImpGroupRing Struct60 h i 1 c
      (fun z a a' => ∑ y, indic (Pred12 (one5 (fn251 z a a')) y) * ∏ t, G (one5 (fn251 z a a') t) (y t))
      fun z a a' => ∑ y, indic (Pred12 (one5 (fn251 z a a')) y ∧ abbrevDivNotEq (one5 (fn251 z a a')) y) *
        ∏ t, G (one5 (fn251 z a a') t) (y t) := by
  let sd : (BoolCube T × Q → Λ ⊕ Bool × S → F) → (BoolCube T × Q → A) → Bool := fun z a =>
    decide (∑ t, b (nm (z t) (a t)) true ≤ ∑ t, b (nm (z t) (a t)) false)
  let P := fun c z a => Pred12 z a ∧ ¬ abbrevDivNotEq z a ∧ sd z a = c
  have cut := fun c => existsFintype_card_boolCube_imp (Δ := Struct60.Δ) c (indic_eq_gt_mul G nm (b · c) (hb · c) (P c)
    (B := (card (Q × S) * 2 ^ T : ℕ) - Struct60.Δ - (card (BoolCube T × Q) * card bool : ℕ))
    (fun z a z' a' e p => ⟨(hP _ _ _ _ e).1 p.1, mt (hP _ _ _ _ e).2 p.2.1, by simpa only [sd, e] using p.2.2⟩)
    fun z a p g => by
      have := hB z a p.1 p.2.1 g
      have e := p.2.2
      rw [sum_add_distrib] at this
      cases c <;> simp only [sd, decide_eq_true_eq, decide_eq_false_iff_not, not_le] at e <;> linarith)
    (by linarith)
  have f670928 : ∀ (R : (BoolCube T × Q → A) → Prop) (z : BoolCube T × Q → _), SupportedBetween 0 i (∑ y, indic (R y) * ∏ t, G (z t) (y t)) :=
    fun R z => SupportedBetween.aux16 fun _ _ => (ExistsSignTypeEq.indic _).f670928.mul (SupportedBetween.aux5 fun _ _ => (hG _ _).1)
  have h6 : ∀ (R : (BoolCube T × Q → A) → Prop) (z : BoolCube T × Q → _),
      nrm Struct60.D (∑ y, indic (R y) * ∏ t, G (z t) (y t)) ≤ 2 ^ (card (BoolCube T × Q) * (m' + m)) := fun R z => by
    refine (nrm_sum_mem_le _ _).trans ((sum_le_card_nsmul _ _ ((2 ^ m) ^ card (BoolCube T × Q)) fun y _ => ?_).trans ?_)
    · refine nrm_mul_le_nrm.trans ((mul_le_of_le_one_left (zero_le_nrm _ _) (nrm_indic_le_one _)).trans ?_)
      refine (nrm_prod_mem_le _ _).trans ((prod_le_prod₀ (fun _ _ => zero_le_nrm _ _) fun _ _ => (hG _ _).2).trans_eq ?_)
      rw [prod_const, card_univ]
    · rw [card_univ, card_imp_eq_card_pow_card, nsmul_eq_mul, mul_comm _ (m' + m), pow_mul, pow_add, mul_pow]
      gcongr
      exact_mod_cast Nat.pow_le_pow_left hA _
  refine FintypeImpGroupRing.drop (arg31 := fun z a a' => ∑ y, indic (P false (one5 (fn251 z a a')) y) * ∏ t, G (one5 (fn251 z a a') t) (y t))
    (arg78 := fun z a a' => ∑ y, indic (P true (one5 (fn251 z a a')) y) * ∏ t, G (one5 (fn251 z a a') t) (y t)) hF
    (fun z a a' => ?_) (fun _ _ _ => ⟨f670928 _ _, f670928 _ _, f670928 _ _⟩) (fun _ _ _ => ⟨h6 _ _, h6 _ _⟩) hc (cut false).swap
    (cut true)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← add_mul, ← add_mul]
  generalize one5 (fn251 z a a') = x
  by_cases h1 : Pred12 x y <;> by_cases h2 : abbrevDivNotEq x y <;> cases h3 : sd x y <;> simp [P, h1, h2, h3]

end
end CoreLib.Counting.Pred28
