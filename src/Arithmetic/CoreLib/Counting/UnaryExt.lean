module

public import Arithmetic.CoreLib.Counting.PermImpEqGt
public import Arithmetic.CoreLib.Counting.InrNoneEq

@[expose] public section

namespace CoreLib.Counting.NSEq8
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma toLex_lt_toLex_iff {α β : Type} [LT α] [LT β] (a a' : α) (b b' : β) :
    toLex (a, b) < toLex (a', b') ↔ a < a' ∨ a = a' ∧ b < b' := Prod.Lex.toLex_lt_toLex

lemma toLex_eq_toLex_last {n β : ℕ} {f : Fin n ×ₗ Fin (β + 1) → ℕ} {σ : Equiv.Perm _} (H : Imp4 f σ) (b i) (c : Fin n)
    (h1 : ∀ j, σ (toLex (b, i)) < toLex (c, j)) (h2 : ∀ j, f (toLex (c, j)) = f (σ (toLex (b, i)))) :
    f (σ (toLex (b, i))) = f (σ (toLex (b, .last β))) := by
  obtain rfl | l := i.le_last.eq_or_lt
  · rfl
  refine ((H _ _ ((toLex_lt_toLex_iff ..).2 (.inr ⟨rfl, l⟩))).resolve_left fun o => ?_).1
  have place : ∀ j, ∃ u, σ (toLex (b, u)) = toLex (c, j) ∧ u ≠ .last β := fun j => by
    obtain ⟨⟨a, u⟩, e⟩ := σ.surjective (toLex (c, j))
    change σ (toLex (a, u)) = _ at e
    have a1 := H (toLex (a, u)) (toLex (b, i))
    have a2 := H (toLex (b, .last β)) (toLex (a, u))
    rw [e, h2, toLex_lt_toLex_iff] at a1 a2
    have := (h1 j).not_gt
    obtain rfl : a = b := by grind
    exact ⟨u, e, fun r => o.ne (by rw [← r, e, h2])⟩
  choose π p1 p2 using place
  obtain ⟨j, e⟩ := Finite.surjective_of_injective (f := π) (fun j j' e =>
    congrArg Prod.snd ((p1 j).symm.trans (e ▸ p1 j') : (c, j) = (c, j'))) (.last β)
  exact p2 j e

variable {G B β L h : ℕ} {Kv : Type}

abbrev finOptionAbbrevEqFin (L h : ℕ) (Kv : Type) := Fin L × Fin h ⊕ Option Kv
abbrev fn3 (B β : ℕ) := Fin (B + 1) ×ₗ Fin (β + 1)
abbrev Pred12 (G B : ℕ) := Fin (G + 1) ×ₗ Fin (B + 1)
abbrev One3 (G B β : ℕ) := Pred12 G B ×ₗ Fin (β + 1)

def fn67 (r : Fin L) (v : finOptionAbbrevEqFin L h Kv → F) : ℕ := encode fun b => v (.inl (r, b))

section
variable {I I' : Type} {X : I → finOptionAbbrevEqFin L h Kv → F} {Y : I' → finOptionAbbrevEqFin L h Kv → F} {src : I' → I}

lemma inrNone_iff_inrNone (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p)) (h2 : ∀ p, ∃ q, X p = Y q) : InrNoneEq Y ↔ InrNoneEq X := by
  refine ⟨fun H p q => ?_, fun H p q a b => ?_⟩
  · obtain ⟨p', e⟩ := h2 p
    obtain ⟨q', e'⟩ := h2 q
    rw [e, e']
    exact H p' q'
  · have := H (src p) (src q)
    rw [← h1 p a, ← h1 q b] at this
    exact this a b

lemma ltImp_one_le_one [LT I] [LT I'] (r : Fin L) (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p))
    (h2 : ∀ p q, p < q → Y p (.inr none) = 1 → Y q (.inr none) = 1 →
      fn67 r (Y p) ≤ fn67 r (Y q) ∧ (fn67 r (Y p) = fn67 r (Y q) → src p < src q))
    (c : LtImpLt (r.1 + 1 ≤ ·.1.1) X) : LtImpLt (r.1 ≤ ·.1.1) Y := by
  intro p q u l1 field51 a1 a2 a3 x2 ⟨t, j⟩ ht
  obtain ⟨mulPowLe2, mulPow2⟩ := h2 p q l1 a1 a2
  obtain ⟨cardFinPowLePow, addMulAddFieldAdd⟩ := h2 q u field51 a2 a3
  have e : fn67 r (Y p) = fn67 r (Y u) := congrArg encode (funext fun b => x2 (r, b) le_rfl)
  obtain e' | ht := ht.eq_or_lt
  · obtain rfl : r = t := Fin.ext e'
    exact congrFun (injective_encode_eq_prj (mulPowLe2.antisymm (e ▸ cardFinPowLePow))) j
  have := c _ _ _ (mulPow2 (by omega)) (addMulAddFieldAdd (by omega))
  rw [← h1 p a1, ← h1 q a2, ← h1 u a3] at this
  exact this a1 a2 a3 (fun t o => x2 t (Nat.le_of_succ_le o)) _ ht
end

lemma add_one_le_pow2 : B + 1 ≤ 2 ^ h + B + 1 := by simp

def ext (x : One3 G B β × finOptionAbbrevEqFin L h Kv → F) (g : Fin (G + 1)) (y : fn3 (2 ^ h + B) β × finOptionAbbrevEqFin L h Kv) : F :=
  if o : (ofLex y.1).1.1 < B + 1 then x (toLex (toLex (g, ⟨_, o⟩), (ofLex y.1).2), y.2)
  else y.2.elim (fun t => invFunEncodeLemma_prj h ((ofLex y.1).1.1 - (B + 1)) t.2) 0

lemma unary_ext (g : Fin (G + 1)) (y : fn3 (2 ^ h + B) β × finOptionAbbrevEqFin L h Kv) : Unary (ext · g y) :=
  Unary.unary_eq_gt (fun _ => .aux45 _) fun _ => .const _

lemma ext_toLex_castLE_addOne (x : One3 G B β × finOptionAbbrevEqFin L h Kv → F) (g) (b : Fin (B + 1)) (i t) :
    ext x g (toLex (Fin.castLE add_one_le_pow2 b, i), t) = x (toLex (toLex (g, b), i), t) := dite_eq_left b.2

lemma ext_toLex_eq_elim (x : One3 G B β × finOptionAbbrevEqFin L h Kv → F) (g b i t) (o : B < b.1) :
    ext x g (toLex (b, i), t) = t.elim (fun t => invFunEncodeLemma_prj h (b.1 - (B + 1)) t.2) 0 := dite_eq_right (not_lt.2 o)

structure Struct10 (r : Fin L) (x : One3 G B β × finOptionAbbrevEqFin L h Kv → F) (σ : Fin (G + 1) → Equiv.Perm (fn3 (2 ^ h + B) β))
    (a : Pred12 G (2 ^ h + B) → Fin (β + 1) → finOptionAbbrevEqFin L h Kv → F) (ρ : Equiv.Perm (Pred12 G (2 ^ h + B))) : Prop where
  hσ : ∀ g, Imp4 (fun p => fn67 r ((ext x g).curry p)) (σ g)
  ha : ∀ g b i, a (toLex (g, b)) i = (ext x g).curry (σ g (toLex (b, i)))
  hρ : Imp4 (fun u => fn67 r (a u (.last β))) ρ

namespace Struct10
variable {r : Fin L} {x : One3 G B β × finOptionAbbrevEqFin L h Kv → F} {σ : Fin (G + 1) → Equiv.Perm (fn3 (2 ^ h + B) β)}
  {a : Pred12 G (2 ^ h + B) → Fin (β + 1) → finOptionAbbrevEqFin L h Kv → F} {ρ : Equiv.Perm (Pred12 G (2 ^ h + B))}
  (P : Struct10 r x σ a ρ)
include P

lemma eq23 {g b i} (o : a (toLex (g, b)) i (.inr none) = 1) :
    ∃ (c : Fin (B + 1)) (j : Fin (β + 1)), σ g (toLex (b, i)) = toLex (Fin.castLE add_one_le_pow2 c, j) := by
  rw [P.ha] at o
  generalize σ _ _ = y at o ⊢
  exact ⟨⟨y.1, not_le.1 fun q => zero_ne_one ((ext_toLex_eq_elim _ _ _ _ _ q).symm.trans o)⟩, y.2, rfl⟩

lemma eq_last2 {u i} (o : a u i (.inr none) = 1) : fn67 r (a u i) = fn67 r (a u (.last β)) := by
  obtain ⟨⟨g, b⟩, rfl⟩ := toLex.surjective u
  obtain ⟨c, j, e⟩ := P.eq23 o
  have lt : fn67 r (a (toLex (g, b)) i) < 2 ^ h := encode_lt_pow_prj _
  rw [P.ha, P.ha]
  refine toLex_eq_toLex_last (P.hσ g) b i ⟨fn67 r (a (toLex (g, b)) i) + (B + 1), by omega⟩
    (fun k => e.trans_lt ((toLex_lt_toLex_iff ..).2 (.inl (Nat.lt_add_left _ c.2)))) fun k => ?_
  rw [← P.ha]
  refine (congrArg encode (funext fun t => (ext_toLex_eq_elim _ _ _ _ _ (by simp; omega)).trans ?_)).trans (encode_invFun_eq_prj lt)
  simp only [Sum.elim_inl, Nat.add_sub_cancel]

lemma order {p q : One3 G (2 ^ h + B) β} (l : p < q) (a1 : a (ρ p.1) p.2 (.inr none) = 1)
    (a2 : a (ρ q.1) q.2 (.inr none) = 1) : fn67 r (a (ρ p.1) p.2) < fn67 r (a (ρ q.1) q.2) ∨
      fn67 r (a (ρ p.1) p.2) = fn67 r (a (ρ q.1) q.2) ∧ toLex (ρ p.1, p.2) < toLex (ρ q.1, q.2) := by
  rw [P.eq_last2 a1, P.eq_last2 a2, toLex_lt_toLex_iff]
  rcases (toLex_lt_toLex_iff p.1 q.1 p.2 q.2).1 l with o | o
  · exact (P.hρ _ _ o).imp id (.imp id .inl)
  · exact .inr ⟨o.1 ▸ rfl, .inr ⟨o.1 ▸ rfl, o.2⟩⟩

lemma fn184 : ∃ src : Pred12 G (2 ^ h + B) → Fin (β + 1) → One3 G B β,
    (∀ u i, a u i (.inr none) = 1 → a u i = x.curry (src u i)) ∧
    ∀ u i v j, a u i (.inr none) = 1 → a v j (.inr none) = 1 → fn67 r (a u i) = fn67 r (a v j) →
      toLex (u, i) < toLex (v, j) → src u i < src v j := by
  choose! field80 x2 k using fun g b i => P.eq23 (g := g) (b := b) (i := i)
  refine ⟨fun u i => toLex (toLex (u.1, field80 u.1 u.2 i), x2 u.1 u.2 i), fun u i o => ?_, fun u i v j a1 a2 e l => ?_⟩
  · exact (P.ha ..).trans ((congrArg _ (k _ _ _ o)).trans (funext fun t => ext_toLex_castLE_addOne ..))
  obtain ⟨⟨γ, u⟩, rfl⟩ := toLex.surjective u
  obtain ⟨⟨γ', v⟩, rfl⟩ := toLex.surjective v
  simp only [toLex_lt_toLex_iff, toLex_inj, Prod.mk.injEq] at l ⊢
  by_cases q : γ < γ'
  · exact .inl (.inl q)
  obtain rfl : γ = γ' := by tauto
  rw [P.ha, P.ha] at e
  have := ((P.hσ γ (toLex (u, i)) (toLex (v, j)) ((toLex_lt_toLex_iff ..).2 (by tauto))).resolve_left e.not_lt).2
  rw [k _ _ _ a1, k _ _ _ a2, toLex_lt_toLex_iff] at this
  exact this.imp (fun o => .inr ⟨rfl, o⟩) fun o => ⟨⟨rfl, Fin.castLE_injective _ o.1⟩, o.2⟩

lemma field49 (p : One3 G B β) : ∃ u : One3 G (2 ^ h + B) β, x.curry p = a (ρ u.1) u.2 := by
  obtain ⟨y, e⟩ := (σ p.1.1).surjective (toLex (Fin.castLE add_one_le_pow2 p.1.2, p.2))
  obtain ⟨g, e'⟩ := ρ.surjective (toLex (p.1.1, y.1))
  exact ⟨(g, y.2), (e' ▸ (P.ha ..).trans ((congrArg _ e).trans (funext fun t => ext_toLex_castLE_addOne ..))).symm⟩

theorem spec : (InrNoneEq (fun p : One3 G (2 ^ h + B) β => a (ρ p.1) p.2) ↔ InrNoneEq x.curry) ∧
    (LtImpLt (r.1 + 1 ≤ ·.1.1) x.curry → LtImpLt (r.1 ≤ ·.1.1) fun p : One3 G (2 ^ h + B) β => a (ρ p.1) p.2) := by
  obtain ⟨src, s1, s2⟩ := P.fn184
  refine ⟨inrNone_iff_inrNone (fun p => s1 _ _) P.field49, ltImp_one_le_one r (fun p => s1 _ _) fun p q l a1 a2 => ?_⟩
  have o := P.order l a1 a2
  exact ⟨o.elim (·.le) (·.1.le), fun e => s2 _ _ _ _ a1 a2 e (o.resolve_left e.not_lt).2⟩
end Struct10

end
end CoreLib.Counting.NSEq8
