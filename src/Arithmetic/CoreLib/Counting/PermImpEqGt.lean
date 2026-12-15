module

public import Arithmetic.CoreLib.Counting.ExistsFintypeImpGroupRingImp
public import Arithmetic.CoreLib.Counting.IndicTrueEq
public import Mathlib.Data.Fintype.Sort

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
attribute [local instance] Val.fn283

variable {I J J' finAbbrevEq Kv α1 : Type}

def Imp4 [LinearOrder I] (f : I → ℕ) (σ : I → I) : Prop :=
  ∀ p q, p < q → f (σ p) < f (σ q) ∨ f (σ p) = f (σ q) ∧ σ p < σ q

def aux21 (σ : (I × Kv → F) → Equiv.Perm I) (x : I × Kv → F) (p : I × Kv) : F := x (σ x p.1, p.2)

def aux24 (e : J → J') (f : α1 → Kv) (y : J × ((Bool ⊕ finAbbrevEq) ⊕ Kv) → F) (p : J' × ((Bool ⊕ finAbbrevEq) ⊕ α1)) : F :=
  if o : ∃ j, e j = p.1 then y (o.choose, p.2.map id f) else 0

lemma unary_aux [Nonempty J] (e : J → J') (f : α1 → Kv) (p : J' × ((Bool ⊕ finAbbrevEq) ⊕ α1)) : Unary (aux24 e f · p) :=
  Unary.unary_eq_gt (fun _ => .aux45 _) fun _ => .const _

lemma aux_eq_map {e : J → J'} (he : e.Injective) (f : α1 → Kv) (y : J × ((Bool ⊕ finAbbrevEq) ⊕ Kv) → F) (j k) :
    aux24 e f y (e j, k) = y (j, k.map id f) := by
  have o : ∃ i, e i = e j := ⟨j, rfl⟩
  rw [aux24, dite_eq_left o, he o.choose_spec]

lemma eqGt_eq_eqGt14 {e : J → J'} (he : e.Injective) {f : α1 → Kv} (hf : f.Surjective) (y : J × ((Bool ⊕ finAbbrevEq) ⊕ Kv) → F) :
    eqGt12 y = eqGt12 (aux24 e f y) := by
  have h1 : eqGt12 y = eqGt12 fun p : J × ((Bool ⊕ finAbbrevEq) ⊕ α1) => y (p.1, p.2.map id f) := by
    simp only [eqGt12, hf.forall, Sum.map_inl, Sum.map_inr, id]
  rw [h1, eqGt_eq_prod_eqGt (K := Unit) (fun _ (p : J × ((Bool ⊕ finAbbrevEq) ⊕ α1)) => y (p.1, p.2.map id f)) (aux24 e f y) fun _ => e]
  · simp
  · intro j hj
    by_cases o : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := o
      exact ⟨(), i, (aux_eq_map he ..).symm.trans hj, rfl⟩
    · simp [aux24, o] at hj
  · intro _ i _
    simp only [aux_eq_map he]
    exact ⟨fun _ => trivial, fun _ => trivial, fun _ _ _ => trivial, fun j _ => ⟨fun o => he o, trivial⟩⟩

variable [Fintype I] [LinearOrder I] [Fintype Kv] {h n N τ v : ℕ}

lemma existsFintype_mul_add_mul [Nonempty Kv] (h6 : Fin h → Kv) (hn : n + 1 ≤ N) (hN : N ≤ 2 ^ τ) (fn94 : card Kv ≤ v) :
    ExistsFintypeImpGroupRingImp (N * (5 * (h + τ) + 3)) (N * τ) (indicTrueEq (n := n + 1) h6) (eqGt12 (J := Fin (2 * N)) (finAbbrevEq := Fin τ) (Kv := Fin v)) := by
  obtain ⟨L, r, h1, h2, h3, h4⟩ := unary_and_mul_add h6 (hn.trans hN)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin (n + 1)) (β := Fin (2 * N))
    (by simp; omega)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin v) (by simpa using fn94)
  refine ExistsFintypeImpGroupRingImp.target ⟨_, inferInstance, L, r, ?_, aux523 h2 ?_, h3, h1, h4⟩ _ (unary_aux e _)
    (eqGt_eq_eqGt14 e.injective (Function.invFun_surjective e'.injective))
  · simpa using Nat.mul_le_mul_right τ hn
  · exact Nat.mul_le_mul_right _ (by omega)

lemma perm_imp_eq_gt [Nonempty I] [Nonempty Kv] (h6 : Fin h → Kv) (hI : card I ≤ N) (hN : N ≤ 2 ^ τ) (fn94 : card Kv ≤ v) :
    ∃ σ : (I × Kv → F) → Equiv.Perm I, (∀ x, Imp4 (fun p => encode fun b => x (p, h6 b)) (σ x)) ∧
      ExistsFintypeImpEq (N * (5 * (h + τ) + 3)) (N * τ) (aux21 σ) (eqGt12 (J := Fin (2 * N)) (finAbbrevEq := Fin τ) (Kv := Fin v)) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort fun q => encode fun b => x (o q, h6 b)), fun x p q l => ?_, ?_⟩
  · obtain ⟨a, b⟩ := Tuple.eq_sort_iff.1 (rfl : Tuple.sort (fun q => encode fun b => x (o q, h6 b)) = _)
    have l := o.symm.strictMono l
    exact (a l.le).lt_or_eq.imp id fun c => ⟨c, o.strictMono (b _ _ l c)⟩
  · refine ((existsFintype_mul_add_mul h6 (e.symm.trans_le hI) hN fn94).comp (fun (x : I × Kv ⊕ I × Kv → F) y =>
      x (cond y.1 Sum.inr Sum.inl (o y.2.1, y.2.2))) fun _ => .aux45 _).congr fun x => indic_eq_indic ?_
    rw [funext_iff, Prod.forall, o.surjective.forall]
    simp [aux21]

end
end CoreLib.Counting.NSEq8
