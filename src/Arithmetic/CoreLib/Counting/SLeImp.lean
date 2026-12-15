module

public import Arithmetic.CoreLib.Counting.OptionFinOption
import Arithmetic.CoreLib.Counting.IndicTrueEq

@[expose] public section

namespace CoreLib.Counting.Place2
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.fn283

variable {J : Type} [Fintype J] {n : ℕ}

def S''LeImp {R : Type} (e : J ≃ Fin n) (k : J → R) : Prop :=
  ∀ s s' s'', e s ≤ e s' → e s' ≤ e s'' → k s = k s'' → k s' = k s

lemma aux353 {C : Type} [Fintype C] [Nonempty C] (e : J ≃ Fin (n + 1)) {T : ℕ} (hn : n + 1 ≤ 2 ^ T)
    (hC : card C ≤ T + 1) : ∃ σ : (J → C → F) → J ≃ J, (∀ c : J → C → F, S''LeImp e fun s => c (σ c s)) ∧
      fn163 (10 ^ 5 * (n + 1) * (T + 1) ^ 3) fun x : Bool × J × C → F =>
        indic (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t)) := by
  let h6 := (Fintype.equivFin C).symm
  let f := fun (c : J → C → F) (p : Fin (n + 1)) => encode fun i => c (e.symm p) (h6 i)
  obtain ⟨L, r, h1, h2, h3⟩ := unary_and_mul_add_and_indicTrue_eq (n := n) h6 hn
  refine ⟨fun c => e.trans ((Tuple.sort (f c)).trans e.symm), fun c s s' s'' l l' k => ?_, ?_⟩
  · have m := Tuple.monotone_sort (f c)
    have k' : f c (Tuple.sort (f c) (e s)) = f c (Tuple.sort (f c) (e s'')) :=
      congrArg (fun r : C → F => encode fun i => r (h6 i)) k
    have := injective_encode_eq_prj (le_antisymm ((m l').trans k'.ge) (m l))
    exact funext (h6.surjective.forall.2 (congrFun this))
  have h4 := mul_add_one_pow_eqGt_eq_finAbbrev (J := Bool × Fin (n + 1)) (finAbbrevEq := Fin T) (Kv := C) (N := 2 * (n + 1)) (k := T + 1) (b := 8 * (T + 1))
    (by simp) (by rw [pow_succ]; omega) (by simp; omega)
  have h5 : fn163 _ (indicTrueEq (n := n + 1) h6) := aux524 (elim_of_card_add (h2.mul (h4.comp h1))) h3
  refine (eq_gt_eq_gt11 h5 fun y => (y.1, e.symm y.2.1, y.2.2)).mono ?_ fun x => indic_eq_indic ?_
  · have a1 : (T + 1 + 1) ^ 2 ≤ (2 * (T + 1)) ^ 2 := by gcongr; omega
    have a2 : T + 1 ≤ (T + 1) ^ 3 := Nat.le_self_pow (by simp) _
    have a3 : n * (5 * (card C + T) + 3) ≤ (n + 1) * (13 * (T + 1) ^ 3) := by gcongr <;> omega
    have h8 : (n + 1) * T ≤ (n + 1) * (T + 1) ^ 3 := by gcongr; omega
    have x2 := Nat.mul_le_mul_left (2 * (n + 1) * (8 * (T + 1))) a1
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((n + 1) * (T + 1) ^ 3)]
  · simp only [e.symm.surjective.forall, Equiv.trans_apply, Equiv.apply_symm_apply, f]

variable {J' Kv : Type} {b s s' : ℕ} {And3 : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}

lemma OptionFinOption.eq407 [Nonempty J] (h : OptionFinOption Kv s And3 φ) (k : J → Option (Fin b) → F) :
    ImpEqGt Kv s (And3 k) (φ k) :=
  fn163.comp h (g := fun x => Sum.elim x fun p => k p.1 p.2) (by rintro (_ | _); exacts [Unary.aux45 _, Unary.const _])

lemma OptionFinOption.sorted (h : OptionFinOption Kv s And3 φ) {σ : (J → Option (Fin b) → F) → J ≃ J}
    (h' : fn163 s' fun x : Bool × J × Option (Fin b) → F =>
      indic (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t))) :
    ImpEqGt Kv (card J * (b + 1) + (s' + s)) (fun c => And3 (fun s => c (σ c s)) c) fun c => φ (fun s => c (σ c s)) c := by
  have n1 := h'.comp (g := fun (y : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F) i =>
    y (cond i.1 (.inr i.2) (.inl (.inl i.2.1, .inl i.2.2)))) fun _ => Unary.aux45 _
  refine aux523 (card_add_eq_gt (add_eq_gt_indic n1 h) (fun x i => x (.inl (σ (fun a t => x (.inl a, .inl t)) i.1), .inl i.2))
    fun x u => ?_) (by simp)
  simp only [Bool.cond_true, Bool.cond_false, Sum.elim_inl, Sum.elim_inr]
  refine (and_congr_left' ⟨fun H => funext fun i => H i.1 i.2, fun H _ _ => congrFun H _⟩).trans (and_congr_right ?_)
  rintro rfl
  rfl

end
end CoreLib.Counting.Place2
