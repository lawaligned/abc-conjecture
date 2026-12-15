module

public import Arithmetic.CoreLib.Counting.F670928AddEq
public import Arithmetic.CoreLib.Counting.Lemmas7
import Arithmetic.CoreLib.Counting.Lemmas4
import Arithmetic.CoreLib.Counting.ExistsFintypeZeroEqGt

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.fn283

private lemma add_one_pow_mul_pow_le_mul (j : ℕ) : (j + 1) ^ 6 * 2 ^ j ≤ 64 * 8 ^ j := by
  have h3 : (j + 1) ^ 3 ≤ 8 * 2 ^ j := by
    rcases Nat.lt_or_ge j 3 with h | h
    · interval_cases j <;> norm_num
    · induction j, h using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [pow_succ 2]; nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
  calc (j + 1) ^ 6 * 2 ^ j = (j + 1) ^ 3 * (j + 1) ^ 3 * 2 ^ j := by ring
    _ ≤ (8 * 2 ^ j) * (8 * 2 ^ j) * 2 ^ j := by gcongr
    _ = 64 * 8 ^ j := by rw [show 8 ^ j = 2 ^ j * 2 ^ j * 2 ^ j by rw [← mul_pow, ← mul_pow]; rfl]; ring

private lemma prod_fin_add_one_and_eqGt_one {a j n : ℕ} (h : n ≤ 2 ^ j * a) {J finAbbrevEq Kv : Type} (y : J × Struct53.fn291 finAbbrevEq Kv → F) :
    (∏ κ : Fin (j + 1), if Struct53.And4 a κ n then eqGt12 y else 1) = eqGt12 y := by
  obtain ⟨κ, hκ⟩ := Struct53.and18 h
  unfold eqGt12
  generalize (_ ∧ _ : Prop) = p
  by_cases q : p
  · simp [q]
  · rw [indic_eq_zero q]
    exact prod_eq_zero (mem_univ κ) (by simp [hκ])

theorem card_le_mul_add : ∃ c, ∀ (T W a j k : ℕ) (Q J finAbbrevEq Kv : Type) [Fintype Q] [Fintype J] [Fintype finAbbrevEq] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ a * (card finAbbrevEq + card Kv + 1) →
    ∃ (Q' J' : Type) (_ : Fintype Q') (_ : Fintype J') (And3 : (BoolCube T × Q × J → F) → Prop),
      card J' ≤ c * (j + 1) * 2 ^ j * a ∧ 2 ^ j * card Q' ≤ c * (j + 1) ^ 4 * W ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → And3 S) ∧
      ExistsFintypeBoolCubeImpGroupRing (c * 8 ^ j * W * a * (card finAbbrevEq + card Kv + k + 1)) 0 (c * 8 ^ j * W * a * (card finAbbrevEq + card Kv + 1))
        (fun x : BoolCube T → Q × J × ((Bool ⊕ finAbbrevEq) ⊕ Kv) → F =>
          indic (And3 fun p => x p.1 (p.2.1, p.2.2, .inl (.inl true))) * prodEqGtEq x)
        (prodEqGtEq (Q := Q') (J := J') (finAbbrevEq := Fin j ⊕ finAbbrevEq) (Kv := Kv)) := by
  obtain ⟨c, H⟩ := Struct53.fn124
  refine ⟨128 * (c + 1) ^ 2, fun T W a j k Q J finAbbrevEq Kv _ _ _ _ hQ tendstoAtTop hk hW hW' _ hT => ?_⟩
  rcases isEmpty_or_nonempty (Q × J × Struct53.fn291 finAbbrevEq Kv) with hE | hE
  ·
    refine ⟨Empty, Empty, inferInstance, inferInstance, fun _ => True, by simp, by simp, fun _ _ => trivial, ?_⟩
    convert (ExistsFintypeBoolCubeImpGroupRing.comp (g := prodEqGtEq (Q := Empty) (J := Empty)) (fun _ p => p.1.elim) fun p => p.1.elim).mono
      (Nat.zero_le _) le_rfl (Nat.zero_le _) using 2 with x
    simp only [prodEqGtEq, indic_true_eq_one, one_mul, univ_eq_empty (α := Empty), prod_empty, prod_const_one]
    exact prod_eq_one fun g _ => prod_eq_one fun q _ => Struct53.eqGt_eq_one3 fun i => hE.elim (q, i, Struct53.actOn)
  have hj : T / 2 + 1 + j ≤ T := (Nat.pow_le_pow_iff_right one_lt_two).1 (hW.trans hW')
  have a0 : 0 < a := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by omega) hT)
  have h6 : 2 ^ j ≤ W := (Nat.pow_le_pow_right two_pos (by omega)).trans hW
  have hκ : ∀ κ : Fin (j + 1), κ.1 ≤ j := fun κ => Nat.le_of_lt_succ κ.2
  choose Q₁ J₁ _ _ And3 Z mulPowLe2 mulPow2 cardFinPowLePow addMulAddFieldAdd fieldLePow using fun κ : Fin (j + 1) =>
    H T W a j k κ Q J finAbbrevEq Kv hQ tendstoAtTop hk a0 (hκ κ) hW hW' hT
  choose m ρ r1 r2 using fun κ : Fin (j + 1) => Struct53.prod_eqGt_eq_gt_of_exists_fin (Q := Q₁ κ) (J := J₁ κ) (finAbbrevEq := finAbbrevEq) (Kv := Kv)
    (N := c * (j + 1) * 2 ^ j * a) (hκ κ) ((Nat.mul_le_mul_left _ (mulPow2 κ)).trans_eq (by
      rw [← pow_sub_mul_pow 2 (hκ κ)]; ring))
  have c1 : c ≤ 128 * (c + 1) ^ 2 := by nlinarith
  refine ⟨Σ κ, Fin (m κ), Fin (c * (j + 1) * 2 ^ j * a), inferInstance, inferInstance, fun S => ∀ κ, And3 κ S,
    by rw [Fintype.card_fin]; gcongr, ?_, fun S h κ => cardFinPowLePow κ S h, ?_⟩
  · have : ∀ κ, 2 ^ j * m κ ≤ (c + 1) * (j + 1) ^ 3 * W := fun κ => by
      have := r1 κ; have := mulPowLe2 κ
      have : W ≤ (j + 1) ^ 3 * W := Nat.le_mul_of_pos_left _ (by positivity)
      linarith
    simp only [Fintype.card_sigma, Fintype.card_fin, mul_sum]
    refine (sum_le_card_nsmul _ _ _ fun κ _ => this κ).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul,
      show (j + 1) * ((c + 1) * (j + 1) ^ 3 * W) = (c + 1) * (j + 1) ^ 4 * W by ring]
    gcongr; nlinarith
  refine Struct53.existsFintype_zero_eq_gt (A := Σ κ, Q₁ κ × J₁ κ × Struct53.fn291 finAbbrevEq Kv) (fun x g p => Z p.1 x g p.2) ?_
    ((ExistsFintypeBoolCube.aux5 fun κ => (ExistsFintypeBoolCube.ofData (fieldLePow κ)).eq_gt_eq_gt2 (Sum.map id fun p => ⟨κ, p⟩)).mono ?_ (by simp) fun _ x => ?_)
    (fun x p => (ρ p.1.1 (p.1.2, p.2)).elim id fun s => x (.inr ⟨p.1.1, s⟩)) (fun p => ?_) fun x h => ?_
  · have : ∀ κ, card (Q₁ κ × J₁ κ × Struct53.fn291 finAbbrevEq Kv) ≤
        c * (j + 1) ^ 4 * W * (c * (j + 1) * 2 ^ j * a * (2 * (card finAbbrevEq + card Kv + 1))) := fun κ => by
      rw [Fintype.card_prod, Fintype.card_prod]
      refine Nat.mul_le_mul (((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (mulPowLe2 κ)).trans (by gcongr; omega))
        (Nat.mul_le_mul ((mulPow2 κ).trans (by gcongr; exact hκ κ)) (by simp; omega))
    rw [Fintype.card_sigma]
    refine (sum_le_card_nsmul _ _ _ fun κ _ => this κ).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul]
    calc _ = 2 * c ^ 2 * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card finAbbrevEq + card Kv + 1) := by ring
      _ ≤ 2 * (c + 1) ^ 2 * (64 * 8 ^ j) * W * a * (card finAbbrevEq + card Kv + 1) := by
        gcongr 2 * ?_ ^ 2 * ?_ * _ * _ * _; exacts [by omega, add_one_pow_mul_pow_le_mul j]
      _ = _ := by ring
  · rw [Fintype.card_fin]
    calc _ = c * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card finAbbrevEq + card Kv + k + 1) := by ring
      _ ≤ 2 * (c + 1) ^ 2 * (64 * 8 ^ j) * W * a * (card finAbbrevEq + card Kv + k + 1) := by
        gcongr ?_ * ?_ * _ * _ * _; exacts [by nlinarith, add_one_pow_mul_pow_le_mul j]
      _ = _ := by ring
  · rw [prod_indic_eq_indic]
    exact indic_eq_indic ⟨fun h => ⟨fun κ => (h κ).1, funext₂ fun g p => congrFun₂ (h p.1).2 g p.2⟩,
      fun h κ => ⟨h.1 κ, funext₂ fun g p => congrFun₂ h.2 g ⟨κ, p⟩⟩⟩
  · cases ρ p.1.1 (p.1.2, p.2)
    exacts [.const _, .aux45 _]
  · have e : ∀ κ, prodEqGtEq (Z κ x) = _ := fun κ => addMulAddFieldAdd κ x (h κ)
    simp only [prodEqGtEq, Fintype.prod_sigma, Sum.elim_inr, r2] at e ⊢
    rw [prod_comm (t := univ (α := Fin (j + 1)))]
    simp only [e]
    rw [prod_comm (s := univ (α := Fin (j + 1)))]
    refine prod_congr rfl fun g _ => ?_
    rw [prod_comm]
    exact prod_congr rfl fun q _ => (prod_fin_add_one_and_eqGt_one ((card_le_univ _).trans tendstoAtTop) _).symm

end
end CoreLib.Counting
