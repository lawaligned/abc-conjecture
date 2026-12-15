module

public import Arithmetic.CoreLib.Counting.Lemmas7
public import Arithmetic.CoreLib.Counting.PermAbsMemNotMem
import Arithmetic.CoreLib.Counting.EqIndicInrEq
import Arithmetic.CoreLib.Counting.EqGtIndicInrInlEqIndic
import Arithmetic.CoreLib.Counting.EqGtIndicInr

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

theorem eq_gt_indic_inr_of_exists_fintype : ∃ c, ∀ (J α1 Kv : Type) [Fintype J] [Fintype α1] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option α1 → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : α1 → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
      fn163 (c * q ^ 2 * card J * (card α1 + card Kv + 1)) fun x : Bool × J × Option α1 ⊕ J ⊕ Bool × J × Kv → F =>
        indic ((∀ a, x (.inr (.inl a)) = indic (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = one3 (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := eq_gt_indic_inr_inl_eq_indic

theorem eq_indic_inr_eq_of_exists_zero : ∃ c, ∀ (T B π q b R : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T → c * (Nat.log 2 q + 1) * B * (B * π) ≤ q * R → R ≤ B * π →
    ∃ ψ : (BoolCube T × Fin B × Fin π → Fin b → F) → BoolCube T × Fin B × Fin π → BoolCube T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ : Fin B, #{o | encode (k o) = γ} ≤ (π + 1) * 2 ^ T) → (∀ o, encode (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → encode (k o) = p.1) ∧
      ∀ (Kv : Type) [Fintype Kv], ∃ Θ : (BoolCube T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → GroupRing,
        field30 (c * q ^ 2 * (B * π) * (card Kv + (T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin B,
          #{o : BoolCube T × Fin B × Fin π | encode (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π + 1) * 2 ^ T) →
          (∀ o : BoolCube T × Fin B × Fin π, encode (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = indic (∀ g p v, x g (.inr (.inr p, v)) = one3 (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) :=
  let ⟨_, h⟩ := eq_gt_indic_inr_of_exists_fintype
  Place2.eq_indic_inr_eq h

theorem eq_gt_indic_inr_of_existsFintype_mul {T' l T : ℕ} (ε : BoolCube T' × BoolCube l ≃+ BoolCube T) (Q : Type) [Fintype Q] (S : BoolCube l → Prop) :
    ExistsFintypeUnitEq (1000 * (l + 1) * 2 ^ l * card Q) T fun x : BoolCube T → BoolCube l × Q ⊕ Q × {j // S j} → F =>
      indic (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := eq_gt_indic_inr ε Q S

end
end CoreLib.Counting
