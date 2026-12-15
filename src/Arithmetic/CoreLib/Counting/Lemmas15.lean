module

public import Arithmetic.CoreLib.Counting.CondCardZero

@[expose] public section

namespace CoreLib.Counting.NSLatticeSystem
open Finset NSExistsFinsetLe Classical
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
noncomputable section
attribute [local instance] Val.fn283

variable {J finAbbrevEq Kg : Type} [Fintype J] [Fintype finAbbrevEq] [Fintype Kg]

def elimEqGtInlElim {L : Type} (c : J × ((Bool ⊕ finAbbrevEq) ⊕ Kg) → F) (y : J × L → F) (p : J × ((Bool ⊕ finAbbrevEq) ⊕ Kg ⊕ L)) : F :=
  p.2.elim (fun k => c (p.1, .inl k)) (Sum.elim (fun g => c (p.1, .inr g)) fun t => y (p.1, t))

lemma aux121 {σ : ℕ} (tendstoAtTop : card J ≤ 2 ^ σ) (η : ℕ) : ∃ col : (J × ((Bool ⊕ finAbbrevEq) ⊕ Kg) → F) → J × Fin η → F,
    Struct69 (η * (10 ^ 8 * card J * (card finAbbrevEq + card Kg + η + σ + 1) ^ 3)) col ∧ ∀ c, one8 (fun j k => c (j, .inl k)) →
      (∀ i j, InlTrueEqOneAnd (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
      ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
        2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
          ∀ t, col c (j, t) = m t} <
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η := by
  induction η with
  | zero => exact ⟨0, aux524 eq_gt_one2 fun x => by simp [funext_iff], fun c _ => ⟨by simp, by simp⟩⟩
  | succ η ih =>
    obtain ⟨col, eq44, hcol⟩ := ih
    obtain ⟨bit, x2, x3⟩ := aux26 (finAbbrevEq := finAbbrevEq) (Kg := Kg ⊕ Fin η) tendstoAtTop
    refine ⟨fun c p => Fin.cons (α := fun _ => F) (bit (elimEqGtInlElim c (col c)) p.1) (fun t => col c (p.1, t)) p.2, ?_,
      fun c hc => ?_⟩
    · refine aux524 (aux523 (add_eq_gt_indic (eq_gt_eq_gt11 eq44 (Sum.map id fun p => (p.1, p.2.succ))) (eq_gt_eq_gt11 x2 (Sum.elim
        (fun p => p.2.elim (fun k => .inl (p.1, .inl k)) (Sum.elim (fun g => .inl (p.1, .inr g))
          fun t => .inr (p.1, t.succ))) fun j => .inr (j, 0)))) ?_) fun x => indic_eq_indic ?_
      · rw [add_mul η 1, one_mul, Fintype.card_sum, Fintype.card_fin]
        exact Nat.add_le_add (by gcongr; omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))
      have e : (fun p : J × ((Bool ⊕ finAbbrevEq) ⊕ Kg ⊕ Fin η) => x (p.2.elim (fun k => .inl (p.1, .inl k))
          (Sum.elim (fun g => .inl (p.1, .inr g)) fun t => .inr (p.1, t.succ)))) =
          elimEqGtInlElim (fun i => x (.inl i)) fun p => x (.inr (p.1, p.2.succ)) := by
        ext ⟨j, k | g | t⟩ <;> rfl
      simp only [Sum.map_inl, Sum.map_inr, id, Sum.elim_inl, Sum.elim_inr, e]
      refine Iff.trans ?_ (and_congr_right fun h => by rw [h])
      simp only [funext_iff, Prod.forall, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, forall_and, and_comm]
    obtain ⟨c1, c2⟩ := hcol c hc
    obtain ⟨mulPowLe2, mulPow2⟩ := x3 (elimEqGtInlElim c (col c)) hc
    refine ⟨fun i j h => Fin.forall_fin_succ.2 ⟨mulPowLe2 i j h, c1 i j h⟩, fun γ m ρ => ?_⟩
    have a := c2 γ (fun t => m t.succ) ρ
    have b := mulPow2 (Sum.elim γ fun t => m t.succ) ρ (m 0)
    simp only [elimEqGtInlElim, Sum.forall, Sum.elim_inl, Sum.elim_inr, and_assoc, Fin.forall_fin_succ, Fin.cons_zero,
      Fin.cons_succ, and_comm (a := bit _ _ = m 0)] at a b ⊢
    have := Nat.mul_le_mul_left (2 ^ η) b
    rw [pow_succ, mul_assoc]
    rw [mul_add] at this
    omega

lemma mul_pow_mul_add_one_pow_le {n k σ η : ℕ} (hη : η ≤ σ) :
    η * (10 ^ 8 * n * (k + η + σ + 1) ^ 3) ≤ 10 ^ 12 * n * (k + σ + 1) ^ 5 := by
  obtain ⟨β, hβ⟩ : ∃ β, β = k + σ + 1 := ⟨_, rfl⟩
  have a : η * (10 ^ 8 * n * (k + η + σ + 1) ^ 3) ≤ β * (10 ^ 8 * n * (2 * β) ^ 3) := by gcongr <;> omega
  have b : n * β ^ 4 ≤ n * β ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  rw [← hβ]
  nlinarith [Nat.zero_le (n * β ^ 5)]

end
end CoreLib.Counting.NSLatticeSystem
