module

public import Arithmetic.CoreLib.Counting.MulAddOneEqGtIndicEq

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
noncomputable section
namespace Pred13
variable {T : ℕ}

def twistBy (T i : ℕ) : BoolCube T := fun j => if j.1 = i then 1 else 0

lemma twistBy_add_twistBy_eq (i : ℕ) : twistBy T i + twistBy T i = 0 := funext fun _ => CharTwo.add_self_eq_zero _

def absZeroEq17 (c : BoolCube T → ℕ) : ℕ → BoolCube T → ℕ
  | 0, g => c g
  | i + 1, g => absZeroEq17 c i g + absZeroEq17 c i (g + twistBy T i)

variable {c : BoolCube T → ℕ} {m : ℕ}

lemma absZero_le_pow_mul (h : ∀ g, c g ≤ m) : ∀ i g, absZeroEq17 c i g ≤ 2 ^ i * m
  | 0, g => by simpa [absZeroEq17] using h g
  | i + 1, g => by
    have h1 := absZero_le_pow_mul h i g
    have h2 := absZero_le_pow_mul h i (g + twistBy T i)
    rw [absZeroEq17, pow_succ, mul_right_comm]; omega

lemma sum_absZero_eq_pow : ∀ i, ∑ g, absZeroEq17 c i g = 2 ^ i * ∑ g, c g
  | 0 => by simp [absZeroEq17]
  | i + 1 => by
    have : ∑ g, absZeroEq17 c i (g + twistBy T i) = ∑ g, absZeroEq17 c i g :=
      Equiv.sum_comp (Equiv.addRight (twistBy T i)) (absZeroEq17 c i)
    simp only [absZeroEq17, sum_add_distrib, this, sum_absZero_eq_pow i]; ring

lemma absZero_add_twistBy_eq : ∀ i j, j < i → ∀ g, absZeroEq17 c i (g + twistBy T j) = absZeroEq17 c i g
  | i + 1, j, h, g => by
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl | l
    · rw [absZeroEq17, absZeroEq17, add_assoc, twistBy_add_twistBy_eq, add_zero, add_comm]
    · rw [absZeroEq17, absZeroEq17, add_right_comm, absZero_add_twistBy_eq i j l, absZero_add_twistBy_eq i j l]

lemma eq_zero112 (h : ∀ j < T, ∀ g, c (g + twistBy T j) = c g) (g) : c g = c 0 := by
  have : ∀ S : Finset (Fin T), c (∑ i ∈ S, Pi.single i (g i)) = c 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have e : (Pi.single a 1 : BoolCube T) = twistBy T a := funext fun j => by simp [twistBy, Pi.single_apply, Fin.ext_iff]
      rw [sum_insert ha, add_comm, ← ih]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g a) with k | k <;> simp [k, e, h a a.2]
  simpa [univ_sum_single] using this univ

lemma absZero_eq_sum (g) : absZeroEq17 c T g = ∑ g, c g := by
  have k := eq_zero112 (absZero_add_twistBy_eq (c := c) T)
  have := sum_absZero_eq_pow (c := c) T
  simp only [k, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul] at this
  rw [k]; exact Nat.eq_of_mul_eq_mul_left (by positivity) this

lemma eq_absZero_iff_zero (r : BoolCube T → Fin (T + 1) → ℕ) : (∀ g i, r g i = absZeroEq17 c i g) ↔
    ∀ g, r g 0 = c g ∧ ∀ i : Fin T, r g i.succ = r g i.castSucc + r (g + twistBy T i) i.castSucc := by
  refine ⟨fun h g => ⟨h g 0, fun i => by rw [h, h, h]; rfl⟩, fun h g i => ?_⟩
  induction i using Fin.induction generalizing g with
  | zero => exact (h g).1
  | succ i ih => rw [(h g).2, ih, ih]; rfl

variable [Val] {ι J : Type} [Fintype J]

lemma eq_gt_indic_sum {a : (ι → F) → J → F} (ha : ∀ j, Unary (a · j)) {σ : ℕ} (hσ : σ < 2 ^ (2 * T + 1))
    (tendstoAtTop : card J ≤ 2 ^ T) : field30 (100 * (card J + (T + 1) ^ 2)) fun x : BoolCube T → ι → F =>
      indic (∑ g, wt (a (x g)) ≤ σ) := by
  let B := Fin (T + 1) × Fin (2 * T + 1)
  have v : ∀ g i k, Unary fun x : BoolCube T × (ι ⊕ B) → F => x (g, .inr (i, k)) := fun _ _ _ => Unary.aux45 _
  have : Nonempty (BoolCube T × (ι ⊕ B)) := ⟨0, .inr (0, 0)⟩
  refine field182 (eq_gt_elim_of_field_card (field_eq_gt_prod (add_eq_gt_indic (add_eq_gt_indic (count2 (fun j => (ha j).eq_gt_eq_gt2 fun i => (0, .inl i)) (v 0 0))
    (card_mul_eq_gt fun i : Fin T => mul_add_one_eq_of_imp_fin _ (v 0 i.castSucc) (v (twistBy T i) i.castSucc) (v 0 i.succ) (Unary.const 0)))
    (NS181.mul_add_one_eq4 _ (v 0 (.last T)) (fun k => Unary.const (invFunEncodeLemma_prj (2 * T + 1) σ k)) (Unary.const 1) (Unary.const 1)))))
    (by simp [B]; nlinarith [Nat.zero_le (T ^ 2)]) fun x => ?_
  have hlt : ∀ (i : Fin (T + 1)) g, absZeroEq17 (fun g => wt (a (x g))) i g < 2 ^ (2 * T + 1) := fun i g =>
    calc _ ≤ 2 ^ i.1 * 2 ^ T := absZero_le_pow_mul (fun g => (le61 _).trans tendstoAtTop) i g
      _ < _ := by rw [← pow_add]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
  simp only [prod_indic_eq_indic, add_zero, Sum.elim_inl, Sum.elim_inr, ZMod.val_zero, and_true, true_iff, encode_invFun_eq_prj hσ,
    ← le_iff_lt_or_eq]
  refine (NS181.sum_indic_eq_indic (fun g p => invFunEncodeLemma_prj _ (absZeroEq17 (fun g => wt (a (x g))) p.1 g) p.2) fun b => ?_).symm
  rw [forall_and, ← eq_absZero_iff_zero (c := fun g => wt (a (x g))) fun g i => encode fun k => b g (i, k)]
  refine (and_congr_left' ⟨fun h => funext₂ fun g p => congrFun (eq_invFun (h g p.1)) p.2, ?_⟩).trans
    (and_congr_right ?_)
  · rintro rfl g i
    exact encode_invFun_eq_prj (hlt i g)
  · rintro rfl
    simp only [encode_invFun_eq_prj (hlt _ _)]
    simp only [Fin.val_last, absZero_eq_sum, forall_const]

lemma field64 {a : (ι → F) → J → F} (ha : ∀ j, Unary (a · j)) (σ : ℕ) (tendstoAtTop : card J ≤ 2 ^ T) :
    field30 (100 * (card J + (T + 1) ^ 2)) fun x : BoolCube T → ι → F => indic (∑ g, wt (a (x g)) ≤ σ) := by
  rcases lt_or_ge σ (2 ^ (2 * T + 1)) with h | h
  · exact eq_gt_indic_sum ha h tendstoAtTop
  refine field182 (fn186.loc eq_gt_one2) le_rfl fun x => ?_
  rw [prod_const_one, indic_eq_one]
  calc _ ≤ #univ * 2 ^ T := sum_le_card_nsmul _ _ _ fun g _ => (le61 _).trans tendstoAtTop
    _ ≤ 2 ^ (2 * T + 1) := by simp [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ σ := h

end Pred13
end
end CoreLib.Counting
