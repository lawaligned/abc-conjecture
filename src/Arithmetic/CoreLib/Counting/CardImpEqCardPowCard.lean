module

public import Arithmetic.CoreLib.Counting.Lemmas9

@[expose] public section

namespace CoreLib.Counting.Pred28
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary)
open Fintype (card)
noncomputable section

lemma exists_eq_gt_eq_gt_eq_gt {D i u m : ℕ} {p : AbbrevTriEq} {X X' A : Type} [Fintype A] {f : X → GroupRing} {f' : X → A → GroupRing}
    {n : X → A → Bool → ℕ} (h : Exists2 D i p u m f f' n) (r : X' → X) :
    Exists2 D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := fun x => h (r x)

lemma struct64 {p : AbbrevTriEq} {h u u' σ : ℕ} (H : p.Struct11 h u σ) (e : u' ≤ u) : p.Struct11 h u' σ :=
  ⟨le_trans (by omega) H.1, le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _) H.2⟩

lemma card_imp_eq_card_pow_card (A B : Type) [Fintype A] [Fintype B] : card (A → B) = card B ^ card A := by
  convert Fintype.card_fun (α := A) (β := B)

def SumLeLemma {abbrev2 A : Type} [Fintype abbrev2] (n : A → Bool → ℕ) (σ : ℕ) (a : abbrev2 → A) : Prop := ∀ c, ∑ t, n (a t) c ≤ σ

lemma indic_sumLe_and_sumLe {Struct60 : Frame} {h i c u m m' σ : ℕ} {p : AbbrevTriEq} {Z α1 abbrev2 X A₁ A₂ : Type} [Fintype Z] [Fintype α1]
    [Fintype abbrev2] [Fintype A₁] [Fintype A₂] {f : X → GroupRing} {F₁ : X → A₁ → GroupRing} {G : X × A₁ → A₂ → GroupRing}
    {n₁ : A₁ → Bool → ℕ} {n₂ : A₂ → Bool → ℕ} (E₁ : Exists2 Struct60.D i p u m f F₁ fun _ => n₁)
    (E₂ : Exists2 Struct60.D (i + 1) p u m (fun z : X × A₁ => F₁ z.1 z.2) G fun _ => n₂) (hF : Struct60.Flat i (i + 2) h)
    (hA : card A₁ ≤ 2 ^ m') (hc : c + card abbrev2 * (m' + m + u * (p.m + 2)) + Struct60.s ≤ h)
    (hp : p.Struct11 h (card abbrev2 * u) σ) (ρ : Z × α1 × α1 → abbrev2 → X) :
    FintypeImpGroupRing Struct60 h i 2 c (fun z a b => ∏ t, f (ρ (z, a, b) t)) fun z a b => ∑ y₁ : abbrev2 → A₁, ∑ y₂ : abbrev2 → A₂,
      indic (SumLeLemma n₁ σ y₁ ∧ SumLeLemma n₂ σ y₂) * ∏ t, G (ρ (z, a, b) t, y₁ t) (y₂ t) := by
  have hc' : c + (card abbrev2 * m' + card abbrev2 * m) + card abbrev2 * u * (p.m + 2) + Struct60.s ≤ h := by
    rw [mul_add, mul_add, ← mul_assoc] at hc; omega
  have indicMulIndic : Struct60.Flat i (i + 1) h := hF.aux36 le_rfl (by omega) (by omega)
  have zModDefExistsFin : Struct60.Flat (i + 1) (i + 1 + 1) h := hF.aux36 (by omega) (by omega) le_rfl
  have R₁ := (Exists2.aux5 fun t : abbrev2 => exists_eq_gt_eq_gt_eq_gt E₁ fun x => ρ x t).rw (h := h) (c := c) indicMulIndic (by omega) hp
  have hn : ∀ _ : Z × α1 × α1, ∑ y₁ : abbrev2 → A₁, nrm Struct60.D (indic (SumLeLemma n₁ σ y₁)) ≤ 2 ^ (card abbrev2 * m') := fun _ => by
    refine (sum_le_card_nsmul _ _ 1 fun _ _ => nrm_indic_le_one _).trans ?_
    rw [card_univ, card_imp_eq_card_pow_card, nsmul_one, mul_comm, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hA _
  have R₂ := ((Exists2.aux5 fun t : abbrev2 => exists_eq_gt_eq_gt_eq_gt E₂ fun x : abbrev2 → X × A₁ => x t).mul_one_mul
    (fun _ y₁ => indic (SumLeLemma n₁ σ y₁)) (fun x y₁ t => (ρ x t, y₁ t)) (fun _ _ => (ExistsSignTypeEq.indic _).f670928) hn).rw
    (h := h) (c := c) zModDefExistsFin hc' hp
  refine (R₁.trans R₂).congr (fun _ _ _ => rfl) fun z a b => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => ?_
  rw [← mul_assoc, indic_mul_indic_eq_indic_and, and_comm]
  rfl

end
end CoreLib.Counting.Pred28
