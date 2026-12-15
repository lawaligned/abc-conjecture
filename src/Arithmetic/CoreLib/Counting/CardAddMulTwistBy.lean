module

public import Arithmetic.CoreLib.Counting.ProdIndicEqFalse

@[expose] public section

namespace CoreLib.Counting.NSElimZeroCard
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable [Val] {H G α1 bool L Y P ι : Type} [Fintype H] [Fintype G] [Fintype α1] [Fintype bool] [Fintype L] [Fintype Y]
  [Fintype P] [Nonempty ι] {κ σ R : ℕ}

structure Pred4 (H G α1 bool L Y : Type) [Fintype H] [Fintype G] [Fintype α1] [Fintype bool] [Fintype L] [Fintype Y]
    (κ σ R : ℕ) : Prop where
  pos : 0 < card α1
  slots : 2 * κ ≤ card α1
  log : 2 * card α1 ≤ 2 ^ σ
  bits : card (bool2 ⊕ bool) + card (H × L) + card L + card ((H × G) × Y) + card H + 1 ≤ R

def twistBy (m R σ : ℕ) : ℕ := m * (R + σ + 1) * (σ + 1) ^ 2

omit [Val] in
lemma mul_add_mul_add_one_le_twistBy (m R σ : ℕ) : m * R + m * (σ + 1) ≤ twistBy m R σ := by
  rw [twistBy, ← mul_add, add_assoc]
  exact Nat.le_mul_of_pos_right _ (by positivity)

variable {T : ImpImpImp H G bool L Y} (hd : fn163 1 T.boolImpGroupRing) (fn94 : ∀ v, fn163 1 (T.impBoolImp v)) (hF : Pred4 H G α1 bool L Y κ σ R)
include hF

lemma mul_twistBy_card_eq_gt_indic_elimZero {c : (ι → F) → α1 → bool2 ⊕ bool → F} (hc : ∀ j k, Unary (c · j k)) (s : Tri) :
    fn163 (400 * twistBy (card α1) R σ) fun x => indic (ElimZeroCardLe κ s (c x)) := by
  refine aux523 (mul_card_add_one3 (w := σ) hc (by have := hF.log; have := hF.pos; omega) s) ?_
  have := mul_add_mul_add_one_le_twistBy (card α1) R σ
  have := Nat.mul_le_mul_right (σ + 1) (show card α1 + 1 ≤ 2 * card α1 by have := hF.pos; omega)
  nlinarith [Nat.zero_le (card α1 * R)]

lemma mul_twistBy_card_eq {K : Type} [Fintype K] (hK : card K ≤ R) {act : (ι → F) → α1 → F} {val : (ι → F) → α1 → K → F}
    {out : (ι → F) → Fin (2 * κ) → K → F} (ha : ∀ j, Unary (act · j)) (h1 : ∀ j k, Unary (val · j k))
    (h2 : ∀ j k, Unary (out · j k)) : fn163 (200000 * twistBy (card α1) R σ) fun x =>
      indic (∀ i : Fin (2 * κ), out x i = fn48 (act x · = 1) (val x) i) := by
  have := hF.slots
  refine aux523 (fintypeAct2 ι α1 K σ (2 * κ) act val out (by have := hF.log; omega) ha h1 h2) ?_
  calc _ ≤ 10 ^ 5 * (2 * card α1) * (R + σ + 1) * (σ + 1) ^ 2 := by gcongr; omega
    _ = _ := by rw [twistBy]; ring

include hd in
lemma mul_twistBy_card_eq_gt_pDigit {c : (ι → F) → α1 → bool2 ⊕ bool → F} {sl : (ι → F) → Fin (2 * κ) → H × L → F} (hc : ∀ j k, Unary (c · j k))
    (hs : ∀ j k, Unary (sl · j k)) : fn163 (200003 * twistBy (card α1) R σ) fun x => T.pDigit (c x) (sl x) := by
  have hb := hF.bits
  have w : ∀ t, Unary fun x : ι ⊕ α1 × H × L → F => x (.inr t) := fun t => Unary.aux45 _
  refine aux523 (elim_of_card_add (B := α1 × H × L) ((add_eq_gt_indic
    (card_mul_eq_gt fun q : α1 × H × L => one_eq_gt_indic ((hc q.1 fail).eq_gt_eq_gt2 Sum.inl) (w q) (w q) fun a b _ => a ≠ 1 → b = 0)
    (mul_twistBy_card_eq hF (K := H × L) (by omega) (fun j => (hc j fail).eq_gt_eq_gt2 Sum.inl) (fun j k => w (j, k))
      fun j k => (hs j k).eq_gt_eq_gt2 Sum.inl)).mul (card_mul_eq_gt_prod fun b : α1 => hd.comp
        (g := fun x => Sum.elim (c (fun i => x (.inl i)) b) fun p => x (.inr (b, p))) ?_))) ?_
  · rintro (k | k); exacts [(hc b k).eq_gt_eq_gt2 Sum.inl, w _]
  · have := mul_add_mul_add_one_le_twistBy (card α1) R σ
    have := Nat.mul_le_mul_left (card α1) (show card (H × L) ≤ R by omega)
    have := Nat.mul_le_mul_left (card α1) (show 1 ≤ R by omega)
    rw [Fintype.card_prod α1]
    omega

include hd in
lemma card_add_mul_twistBy (e : Struct67 κ H α1 bool L P) {Θ : (ι → F) → P → F} (hΘ : ∀ p, Unary (Θ · p)) :
    fn163 (card P + 200403 * twistBy (card α1) R σ) fun x => T.fn21 e (Θ x) :=
  aux523 ((card_mul_eq_gt fun p : P => one_eq_gt_indic (hΘ p) (hΘ p) (hΘ p) fun a _ _ => (¬ ∃ a, e a = p) → a = 0).mul
    ((mul_twistBy_card_eq_gt_indic_elimZero hF (fun _ _ => hΘ _) none).mul (mul_twistBy_card_eq_gt_pDigit hd hF (fun _ _ => hΘ _) fun _ _ => hΘ _))) (by omega)

include fn94 in
lemma mul_card_card (e : Struct67 κ H α1 bool L P) (v : H) {Θ : (ι → F) → P → F} {x : (ι → F) → α1 → L → F}
    {w : (ι → F) → α1 → (Bool × G) × Y → F} (hΘ : ∀ p, Unary (Θ · p)) (hx : ∀ b l, Unary (x · b l))
    (hw : ∀ b l, Unary (w · b l)) : fn163 (200001 * twistBy (card α1) R σ) fun a => T.fn144 e v (Θ a) (x a) (w a) := by
  have hb := hF.bits
  refine aux523 ((mul_twistBy_card_eq hF (K := L) (by omega) (fun j => hΘ _) hx fun j k => hΘ _).mul
    (card_mul_eq_gt_prod fun b : α1 => (fn94 v).comp
      (g := fun a => Sum.elim (fun k => Θ a (e (.inl (b, k)))) (Sum.elim (x a b) (w a b))) ?_)) ?_
  · rintro (k | k | k); exacts [hΘ _, hx _ _, hw _ _]
  · have := mul_add_mul_add_one_le_twistBy (card α1) R σ
    have := Nat.mul_le_mul_left (card α1) (show 1 ≤ R by omega)
    omega

omit hF in
include hd fn94 in
lemma card_add_one_add (fl : G → Equiv.Perm H) {c : (ι → F) → bool2 ⊕ bool → F} {x : (ι → F) → H × L → F} (hc : ∀ k, Unary (c · k))
    (hx : ∀ k, Unary (x · k)) : fn163 (card ((H × G) × Y) + (1 + card H * 1)) fun a => ∑ u, T.fn170 fl (c a) (x a) u := by
  refine elim_of_card_add (B := (H × G) × Y) ((hd.comp
    (g := fun a => Sum.elim (c fun i => a (.inl i)) (x fun i => a (.inl i))) ?_).mul (card_mul_eq_gt_prod fun v : H => (fn94 v).comp
      (g := fun a => Sum.elim (c fun i => a (.inl i)) (Sum.elim (fun l => x (fun i => a (.inl i)) (v, l))
        fun p => a (.inr (fn271 fl v p.1, p.2)))) ?_))
  · rintro (k | k); exacts [(hc k).eq_gt_eq_gt2 Sum.inl, (hx k).eq_gt_eq_gt2 Sum.inl]
  · rintro (k | k | k); exacts [(hc k).eq_gt_eq_gt2 Sum.inl, (hx _).eq_gt_eq_gt2 Sum.inl, Unary.aux45 _]

include hd fn94 in
lemma mul_card (fl : G → Equiv.Perm H) (s : Tri) {X : (ι → F) → α1 → H × L → F} (hX : ∀ b k, Unary (X · b k)) :
    fn163 (402 * twistBy (card α1) R σ) fun a => T.eq44 fl κ s (X a) := by
  have hb := hF.bits
  have w : ∀ t, Unary fun x : ι ⊕ α1 × (bool2 ⊕ bool) → F => x (.inr t) := fun t => Unary.aux45 _
  refine (elim_of_card_add (B := α1 × (bool2 ⊕ bool)) ((mul_twistBy_card_eq_gt_indic_elimZero hF (fun j k => w (j, k)) s).mul
    (card_mul_eq_gt_prod fun b : α1 => card_add_one_add hd fn94 fl (fun k => w (b, k)) fun k => (hX b k).eq_gt_eq_gt2 Sum.inl))).mono ?_ fun a => ?_
  · have := mul_add_mul_add_one_le_twistBy (card α1) R σ
    have := Nat.mul_le_mul_left (card α1) (show card (bool2 ⊕ bool) ≤ R by omega)
    have := Nat.mul_le_mul_left (card α1) (show card ((H × G) × Y) + (1 + card H * 1) ≤ R by omega)
    rw [Fintype.card_prod α1]
    omega
  · rw [ImpImpImp.eq44, ← eq_gt_eq_sum]; rfl

end
end CoreLib.Counting.NSElimZeroCard
