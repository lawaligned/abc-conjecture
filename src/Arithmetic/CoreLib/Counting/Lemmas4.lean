module

public import Arithmetic.CoreLib.Counting.CardLeMulAddOfExistsFinAbbrev

@[expose] public section

namespace CoreLib.Counting.Struct53
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.fn283

variable {Q J B J' finAbbrevEq Kv : Type} {j : ℕ}

def fn166 (t : Fin j → F) : fn291 (Fin j ⊕ finAbbrevEq) Kv → F ⊕ fn291 finAbbrevEq Kv :=
  Sum.elim (Sum.elim (fun b => .inr (.inl (.inl b))) (Sum.elim (fun s => .inl (t s)) fun k => .inr (.inl (.inr k))))
    fun v => .inr (.inr v)

lemma prod_eqGt_eq_gt [Fintype Q] [Fintype B] (oneEncodeSub : Q → B) (tg : Q → Fin j → F) (pl : Q → J → J')
    (h1 : ∀ q q', oneEncodeSub q = oneEncodeSub q' → tg q = tg q' → q = q') (h2 : ∀ q, (pl q).Injective)
    (z : Q × J × fn291 finAbbrevEq Kv → F) (z' : B × J' × fn291 (Fin j ⊕ finAbbrevEq) Kv → F)
    (hz : ∀ q i c, z' (oneEncodeSub q, pl q i, c) = (fn166 (tg q) c).elim id fun c => z (q, i, c))
    (h0 : ∀ b i', z' (b, i', actOn) = 1 → ∃ q i, oneEncodeSub q = b ∧ pl q i = i') :
    ∏ b, eqGt12 (fun p => z' (b, p)) = ∏ q, eqGt12 fun p => z (q, p) := by
  rw [← Fintype.prod_fiberwise oneEncodeSub]
  refine prod_congr rfl fun b _ => ?_
  have hz' : ∀ (q : {q // oneEncodeSub q = b}) i c,
      z' (b, pl q i, c) = (fn166 (tg q) c).elim id fun c => z (q, i, c) := by
    rintro ⟨q, rfl⟩; exact hz q
  refine eqGt_eq_prod_eqGt (I := fun _ => J) (fun q : {q // oneEncodeSub q = b} => fun p => z (q, p)) _ (fun q => pl q)
    (fun i' m => ?_) fun q i _ => ⟨fun _ => hz' .., fun _ => hz' .., fun q' i' m => ?_,
      fun i' _ => ⟨fun e => h2 _ e, ?_⟩⟩
  · obtain ⟨q, i, rfl, rfl⟩ := h0 b i' m
    exact ⟨⟨q, rfl⟩, i, (hz q i actOn).symm.trans m, rfl⟩
  · refine Subtype.ext (h1 _ _ (q.2.trans q'.2.symm) (funext fun s => ?_))
    exact (hz' q i _).symm.trans ((m.2.2 (.inl s)).trans (hz' q' i' _))
  · simp [hz', fn166]

lemma prod_eqGt_eq_gt_of_exists_fin [Fintype Q] [Fintype J] {κ N : ℕ} (hκ : κ ≤ j) (hN : 2 ^ (j - κ) * card J ≤ N) :
    ∃ (m : ℕ) (ρ : Fin m × Fin N × fn291 (Fin j ⊕ finAbbrevEq) Kv → F ⊕ Q × J × fn291 finAbbrevEq Kv),
      2 ^ j * m ≤ 2 ^ κ * card Q + 2 ^ j ∧
      ∀ z : Q × J × fn291 finAbbrevEq Kv → F, ∏ b, eqGt12 (fun p => (ρ (b, p)).elim id z) = ∏ q, eqGt12 fun p => z (q, p) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  rw [Nat.add_sub_cancel_left] at hN
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Q) (β := Fin (card Q / 2 ^ i + 1) × Fin (2 ^ i)) (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact (Nat.lt_mul_div_succ _ (Nat.two_pow_pos i)).le)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (2 ^ i) × J) (β := Fin N) (by simpa using hN)
  let E : Q × J → Fin (card Q / 2 ^ i + 1) × Fin N := fun p => ((e p.1).1, e' ((e p.1).2, p.2))
  have hE : E.Injective := fun p p' h => by
    obtain ⟨a, b⟩ := Prod.ext_iff.1 h
    obtain ⟨mulPowLe2, mulPow2⟩ := Prod.ext_iff.1 (e'.injective b)
    exact Prod.ext (e.injective (Prod.ext a mulPowLe2)) mulPow2
  let tg : Q → Fin (κ + i) → F := fun q => invFunEncodeLemma_prj (κ + i) (e q).2
  have hlt : ∀ s : Fin (2 ^ i), encode (invFunEncodeLemma_prj (κ + i) s) = s :=
    fun s => encode_invFun_eq_prj (s.2.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  let ρ : Fin (card Q / 2 ^ i + 1) × Fin N → fn291 (Fin (κ + i) ⊕ finAbbrevEq) Kv → F ⊕ Q × J × fn291 finAbbrevEq Kv :=
    Function.extend E (fun p c => (fn166 (tg p.1) c).map id fun c => (p.1, p.2, c)) fun _ _ => .inl 0
  refine ⟨_, fun p => ρ (p.1, p.2.1) p.2.2, ?_, fun z => ?_⟩
  · have := Nat.mul_le_mul_left (2 ^ κ) (Nat.mul_div_le (card Q) (2 ^ i))
    rw [mul_add, mul_one, pow_add, mul_assoc]; omega
  refine prod_eqGt_eq_gt (fun q => (e q).1) tg (fun q i => e' ((e q).2, i))
    (fun q q' a b => e.injective (Prod.ext a (Fin.ext ?_))) (fun q i i' h => (Prod.ext_iff.1 (e'.injective h)).2) z
    (fun p => (ρ (p.1, p.2.1) p.2.2).elim id z) (fun q i c => ?_) fun b i' m => ?_
  · rw [← hlt, ← hlt (e q').2]; exact congrArg encode b
  · show (ρ (E (q, i)) c).elim id z = _
    simp only [ρ, hE.extend_apply]
    cases fn166 (tg q) c <;> rfl
  · by_contra n
    have : ρ (b, i') = fun _ => .inl 0 := Function.extend_apply' _ _ _ fun ⟨p, h⟩ => n ⟨p.1, p.2, Prod.ext_iff.1 h⟩
    simp only [this] at m
    exact zero_ne_one m

end
end CoreLib.Counting.Struct53
