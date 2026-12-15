module

public import Arithmetic.CoreLib.Counting.ValStructFrameStructImp
public import Arithmetic.CoreLib.Counting.ExistsFintypePowMulAddOneMulCard

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NSImpImp4

def mulZeroSection (K E Y : ℕ) : F670928AddEq := ⟨E, K * Y, K * Y, 0, Y⟩

section aux520
variable (p q : F670928AddEq)
@[simp] lemma add_f670928_eq_f670928 : (p + q).f670928 = p.f670928 + q.f670928 := rfl
@[simp] lemma add_eq_add27 : (p + q).cm = p.cm + q.cm := rfl
@[simp] lemma add_eq_add28 : (p + q).s = p.s + q.s := rfl
@[simp] lemma add_eq_add29 : (p + q).α = p.α + q.α := rfl
@[simp] lemma add_eq_add30 : (p + q).S = p.S + q.S := rfl
end aux520

lemma flat_add {Struct60 : Frame} {i₀ i₁ i e h : ℕ} (H : Struct60.Flat i₀ i₁ h) (a : i₀ ≤ i) (b : i + e ≤ i₁) :
    Struct60.Flat i (i + e) h := H.aux36 a ((Nat.le_add_right i e).trans b) b

lemma dimOf_le_dimOf2 {a b : ℕ} (h : a ≤ b) : dimOf a ≤ dimOf b :=
  Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right h)) 3

lemma one_le_dimOf (a : ℕ) : 1 ≤ dimOf a := Nat.one_le_pow _ _ (Nat.succ_pos _)

variable [V : Val] {Struct60 : Frame} {T h i W W' N N' τ τ' v v' b b' k : ℕ} {p q : F670928AddEq}

lemma FintypeCardLe8.mono (H : FintypeCardLe8 Struct60 T h i p W N τ v) (e : p.Le q) (hF : Struct60.Flat i (i + q.f670928) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : τ' ≤ τ) (h4 : v' ≤ v) : FintypeCardLe8 Struct60 T h i q W' N' τ' v' := fun Q J finAbbrevEq Kv _ _ _ _ a b c d =>
  (H Q J finAbbrevEq Kv (a.trans h1) (b.trans h2) (c.trans h3) (d.trans h4)).mono e hF

lemma FintypeCardLe9.mono (H : FintypeCardLe9 Struct60 T h i p W N b) (e : p.Le q) (hF : Struct60.Flat i (i + q.f670928) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : b' ≤ b) : FintypeCardLe9 Struct60 T h i q W' N' b' := fun Q J finAbbrevEq Kv _ _ _ _ a b c =>
  (H Q J finAbbrevEq Kv (a.trans h1) (b.trans h2) (c.trans h3)).mono e hF

lemma FintypeCardLe9.eqEq8 (hN : N ≤ 2 ^ k) : FintypeCardLe9 Struct60 T h i ⟨0, 0, W * (1000 * N * (b + 1) * (k + 1) ^ 2), 0, 0⟩ W N b := by
  intro Q J finAbbrevEq Kv _ _ _ _ hQ tendstoAtTop hb
  have hp : DefStructImp (W * (1000 * N * (b + 1) * (k + 1) ^ 2)) fun x : Q × J × (finAbbrevEq ⊕ Kv) → F =>
      ∏ q, Deduction fun p => x (q, p) := by
    let := Val.fn283
    refine aux523 (card_mul_eq_gt_prod fun q => eq_gt_eq_gt11 (mul_card_mul_card (tendstoAtTop.trans hN)) fun p => (q, p)) ?_
    gcongr
  exact Box.ofData (@ExistsFintypeBoolCube.loc2 Val.fn283 _ _ _ _ _ hp) fun x => ExistsSignTypeEq.aux5 fun g => ExistsSignTypeEq.aux5 fun q => ExistsSignTypeEq.indic _

lemma FintypeCardLe9.fintypeCard_struct_add_zero2 (H : FintypeCardLe9 Struct60 T h i p W N b) (hN : N ≤ 2 ^ k) (hb : τ + v + 2 * k + 3 ≤ b) :
    FintypeCardLe8 Struct60 T h i (p + ⟨0, W * N * b, W * N * b + W * N * b, 0, 0⟩) W N τ v := by
  intro Q J finAbbrevEq Kv _ _ _ _ hQ tendstoAtTop ht fn94
  refine Box.use ((existsFintype_card_mul_card T k Q J finAbbrevEq Kv (tendstoAtTop.trans hN)).mono ?_ le_rfl ?_) (H _ _ _ _ hQ tendstoAtTop ?_)
  · gcongr; omega
  · gcongr; omega
  · simp; omega

lemma fintypeCard_struct_add_zero_add_zero {G β L B n d τ₁ τ₂ s a : ℕ} (h6 : 0 < G) (h8 : 0 < β) (h9 : 0 < B) (hN : N ≤ G * B * β)
    (fn94 : b' + 1 ≤ L * d) (hb : L * d + b' + 1 ≤ b) (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁)
    (h2 : G * n ≤ 2 ^ τ₂) (hs : 10 ^ 8 * (L + 1) * W * (G * n * β) * (b + τ₁ + τ₂) ≤ s)
    (ha : 10 * L * W * (G * n * β) * (b + τ₁ + τ₂) ≤ a)
    (H : FintypeCardLe8 Struct60 T h i p (W * (L * G)) (2 * (n * β)) τ₁ b)
    (H' : FintypeCardLe8 Struct60 T h (i + p.f670928) q (W * L) (2 * (G * n)) τ₂ (β * b)) (hF : Struct60.Flat i (i + (p.f670928 + q.f670928)) h) :
    FintypeCardLe9 Struct60 T h i (p + q + ⟨0, a, s + a, 0, 0⟩) W N b' := by
  intro Q J finAbbrevEq Kv _ _ _ _ hQ tendstoAtTop ht
  have R := existsFintype_pow_mul_add_one_mul_card (T := T) (b := b) Q J finAbbrevEq Kv h6 h8 h9 (tendstoAtTop.trans hN) (le_trans (by omega) fn94)
    (le_trans (by omega) hb) hn h1 h2
  refine Box.use (R.mono (le_trans (by gcongr) hs) le_rfl (le_trans (by gcongr) ha)) (Box.both (H _ _ _ _ ?_ ?_ ?_ ?_)
    (H' _ _ _ _ ?_ ?_ ?_ ?_) (fun x => ExistsSignTypeEq.aux5 fun g => ExistsSignTypeEq.aux5 fun q => ExistsSignTypeEq.indic _)
    (fun x => ExistsSignTypeEq.aux5 fun g => ExistsSignTypeEq.aux5 fun q => ExistsSignTypeEq.indic _) hF)
  all_goals simp only [Fintype.card_prod, Fintype.card_fin, le_refl]
  all_goals gcongr

end NSImpImp4
end
end CoreLib.Counting
