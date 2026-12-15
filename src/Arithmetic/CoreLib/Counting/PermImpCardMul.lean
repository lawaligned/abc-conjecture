module

public import Arithmetic.CoreLib.Counting.ExistsImpGroupRing
import Arithmetic.CoreLib.Counting.IndicTrueEq

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.fn283

lemma card_mul_sum_le (A C : Type) [Fintype A] [Fintype C] : ∃ f : A × C → ℕ, f.Injective ∧
    ∀ (v : A × C → ℕ) (M : ℕ), (∀ p, v p ≤ M) → (∀ p q, f p < f q → v p ≤ v q) →
      ∀ c, card C * ∑ a, v (a, c) ≤ ∑ p, v p + card C * M := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  refine ⟨fun p => finProdFinEquiv (e p.1, Fintype.equivFin C p.2), fun p q h => by
    simpa [Prod.ext_iff] using Fin.ext h, fun v M a b c => ?_⟩
  rw [Fintype.sum_prod_type_right, ← smul_eq_mul, ← smul_eq_mul, ← card_univ, ← sum_const, ← sum_const,
    ← sum_add_distrib]
  refine sum_le_sum fun c' _ => ?_
  rw [← e.symm.sum_comp, ← e.symm.sum_comp fun a => v (a, c')]
  have b := fun i j (h : i < j) => b (e.symm i, c) (e.symm j, c') (by
    have := Nat.mul_le_mul_left (card C) h
    have := (Fintype.equivFin C c).2
    simp [Nat.mul_succ] at *; omega)
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    linarith [sum_le_sum fun (i : Fin n) (_ : i ∈ univ) => b i.castSucc i.succ i.castSucc_lt_succ,
      a (e.symm (.last n), c), (v (e.symm 0, c')).zero_le]

lemma Struct69.eqGt19 {I Kv : Type} [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv] {h τ : ℕ}
    (h6 : Fin h → Kv) (hn : 2 * card I ≤ 2 ^ τ) : ∃ σ : (I × Kv → F) → Equiv.Perm I,
    (∀ (x : I × Kv → F) (p q : I), p < q → encode (fun b => x (σ x p, h6 b)) ≤ encode fun b => x (σ x q, h6 b)) ∧
    Struct69 (3000 * (card I * (card Kv + 3 * τ + h + 4) * (τ + 1) ^ 2)) fun x (p : I × Kv) => x (σ x p.1, p.2) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  obtain ⟨L, r, h1, h2, h3⟩ := unary_and_mul_add_and_indicTrue_eq (τ := τ) h6 (show n + 1 ≤ _ by omega)
  let ρ : Bool × Fin (n + 1) × Kv ⊕ Fin (n + 1) × Fin τ → (I × Kv ⊕ I × Kv) ⊕ Fin (n + 1) × Fin τ :=
    Sum.map (fun p => cond p.1 (.inr (o p.2.1, p.2.2)) (.inl (o p.2.1, p.2.2))) id
  let σ := fun x : I × Kv → F => o.toEquiv.permCongr (Tuple.sort fun q => encode fun b => x (o q, h6 b))
  refine ⟨σ, fun x p q l => Tuple.monotone_sort (fun q => encode fun b => x (o q, h6 b)) (o.symm.strictMono l).le, ?_⟩
  have hp := mul_add_one_pow_eqGt_eq_finAbbrev (J := Bool × Fin (n + 1)) (finAbbrevEq := Fin τ) (Kv := Kv) (N := 2 * card I) (k := τ)
    (b := card Kv + 3 * τ + h + 4) (by simp [e]) hn (by simp; omega)
  refine aux524 (aux523 (elim_of_card_add ((eq_gt_eq_gt11 h2 ρ).mul (hp.comp fun i => (h1 i).eq_gt_eq_gt2 ρ))) ?_) fun z => ?_
  · have := Nat.le_mul_of_pos_right (card I * (card Kv + 3 * τ + h + 4)) (pow_pos τ.succ_pos 2)
    simp only [Fintype.card_prod, Fintype.card_fin, e] at this ⊢
    nlinarith [Nat.zero_le (n * card Kv), Nat.zero_le (n * τ), Nat.zero_le (n * h)]
  refine (indic_eq_indic ?_).trans ((h3 fun y => z (cond y.1 (.inr (o y.2.1, y.2.2)) (.inl (o y.2.1, y.2.2)))).trans
    (sum_congr rfl fun a _ => ?_))
  · rw [funext_iff, Prod.forall]
    exact o.surjective.forall.trans (by simp [σ])
  · congr <;> ext (_ | _) <;> rfl

lemma Struct69.perm_imp_card_mul {A C I arg2 fn290 : Type} [Fintype A] [Fintype C] [Fintype I] [Fintype arg2] [Fintype fn290] {N q τ : ℕ}
    (absTrueInl : A × C ≃ I) (ac : fn290 ↪ arg2) (h1 : card I * card arg2 ≤ N) (h2 : 2 * N ≤ 2 ^ τ) (h3 : 5 * τ + 10 ^ 4 ≤ q) :
    ∃ σ : (I × arg2 → F) → Equiv.Perm I, (∀ (x : I × arg2 → F) (c : C),
      card C * ∑ a : A, wt (fun s => x (σ x (absTrueInl (a, c)), ac s)) ≤
        ∑ p : I, wt (fun s => x (p, ac s)) + card C * card fn290) ∧
      Struct69 (N * q ^ 20) fun x (p : I × arg2) => x (σ x p.1, p.2) := by
  rcases isEmpty_or_nonempty (I × arg2) with hE | hE
  · refine ⟨fun _ => 1, fun x c => ?_, aux524 eq_gt_one2 fun x => indic_eq_one (Subsingleton.elim ..)⟩
    rw [sum_eq_zero fun a _ => by
      rw [wt, card_eq_zero, filter_eq_empty_iff]; exact fun s => hE.elim (absTrueInl (a, c), ac s)]
    simp
  have : Nonempty I := hE.map Prod.fst
  have : Nonempty arg2 := hE.map Prod.snd
  have hI : card I ≤ N := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans h1
  have hS := Fintype.card_le_of_embedding ac
  have hR : card arg2 ≤ N := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans h1
  have hIS : card I * card fn290 ≤ N := (Nat.mul_le_mul_left _ hS).trans h1
  have hpos : 0 < card I := Fintype.card_pos
  obtain ⟨f, f1, f2⟩ := card_mul_sum_le A C
  obtain ⟨σ, s1, s2⟩ := @Struct69.eqGt19 I (arg2 ⊕ Fin τ) _ (.lift' _ (f1.comp absTrueInl.symm.injective)) _ _ _ τ τ .inr (by omega)
  have fn267 : ∀ a : fn290 → F, encode (invFunEncodeLemma_prj τ (wt a)) = wt a := fun a => encode_invFun_eq_prj ((card_le_univ _).trans_lt (by omega))
  let oneVarsVariable := fun (x : I × arg2 → F) (p : I × (arg2 ⊕ Fin τ)) =>
    Sum.elim (fun k => x (p.1, k)) (invFunEncodeLemma_prj τ (wt fun s => x (p.1, ac s))) p.2
  have hτ : 1 ≤ τ := Nat.pos_of_ne_zero fun o => by rw [o] at h2; omega
  have g1 : Struct69 (card I * (card arg2 + 300 * (card fn290 + 1) * (τ + 1))) oneVarsVariable := by
    refine aux524 (card_mul_eq_gt fun p : I => add_eq_gt_indic
      (card_eq_gt_indic_eq (fun k => .aux45 (.inr (p, .inl k))) fun k => .aux45 (.inl (p, k)))
      (mul_card_add_one_mul_add_one (a := fun (x : _ ⊕ _ → F) s => aux24 τ fun _ : Fin 1 => x (.inl (p, ac s)))
        (fun _ => unary_eq_gt_aux fun _ => .aux45 _) fun t => .aux45 (.inr (p, .inr t)))) fun x => indic_eq_indic ?_
    have : ∀ a : fn290 → F, ∑ s, encode (aux24 τ fun _ : Fin 1 => a s) = wt a := fun a => by
      rw [wt, card_filter]
      exact sum_congr rfl fun s _ => by rw [encode_aux_eq_encode hτ]; rcases eq_zero_or_eq_one (a s) with e | e <;> rw [e] <;> rfl
    simp only [this, funext_iff, Prod.forall, Sum.forall, oneVarsVariable, Sum.elim_inl, Sum.elim_inr]
    exact forall_congr' fun p => and_congr_right fun _ =>
      ⟨fun h => (congrArg encode (funext h)).trans (fn267 _), fun h => congrFun (eq_invFun h)⟩
  refine ⟨fun x => σ (oneVarsVariable x), fun x c => ?_, ((g1.comp s2).comp (Struct69.fn190 fun p : I × arg2 =>
    Struct69.struct_mul_pow_card (fun _ : Unit => (p.1, .inl p.2)) fun x => x ())).le ?_ fun _ => rfl⟩
  · refine (f2 (fun p => wt fun s => x (σ (oneVarsVariable x) (absTrueInl p), ac s)) _ (fun p => card_le_univ _)
      (fun p q o => ?_) c).trans_eq ?_
    · rw [← fn267, ← fn267 fun s => x (σ _ (absTrueInl q), ac s)]
      exact s1 (oneVarsVariable x) (absTrueInl p) (absTrueInl q) (by change f (absTrueInl.symm (absTrueInl p)) < f (absTrueInl.symm (absTrueInl q)); simpa using o)
    · exact congrArg (· + _) ((absTrueInl.trans (σ _)).sum_comp fun p => wt fun s => x (p, ac s))
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have a1 : card I * (card arg2 + τ) ≤ N * q := by nlinarith [Nat.mul_le_mul hI (show τ + 1 ≤ q by omega)]
  have a2 : card I * (card arg2 + 300 * (card fn290 + 1) * (τ + 1)) ≤ N * q ^ 2 := by
    have : (601 * (τ + 1)) ≤ q ^ 2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left N this, Nat.mul_le_mul_right τ hIS, Nat.mul_le_mul_right τ hI]
  have a3 : card I * (card arg2 + τ + 3 * τ + τ + 4) ≤ N * q := by
    nlinarith [Nat.mul_le_mul hI (show 5 * τ + 5 ≤ q by omega)]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  calc _ ≤ N * q + (N * q + (N * q ^ 2 + 3000 * (N * q * q ^ 2)) + N * (16 * 2 ^ 1)) := by gcongr; omega
    _ ≤ _ := by have : N * q ≤ N * q ^ 1 := by simp
                nb

end
end CoreLib.Counting
