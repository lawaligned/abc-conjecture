module

public import Arithmetic.CoreLib.Counting.MulCardAddOneEqGtIndic
import Arithmetic.CoreLib.Counting.ConsOneEq
import Arithmetic.CoreLib.Counting.ExistsFintypeMulAddOne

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

@[reducible] def Val.zeroAdd (r b D : ℕ) : Val := ⟨b + 2, Fin r, Fin.val, fun _ v =>
  (if v 0 = 0 then 0 else if v 1 = 0 then 1 else -1, (encode (fun k : Fin b => v k.succ.succ) : ℤ) - D)⟩

theorem existsFintype_zeroAdd_pow_mul {V : Val} {T s α r b D : ℕ} {ι I : Type} {Φ : I → (BoolCube T → ι → F) → GroupRing} (hV : V.IsValid D 0 r)
    (h1 : card V.field61 * 2 ^ V.a ≤ 2 ^ b) (h2 : 2 * D < 2 ^ b) (h : @ExistsFintypeBoolCube V _ _ _ s α Φ) :
    @ExistsFintypeBoolCube (Val.zeroAdd r b D) _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  have aux40 : (Val.zeroAdd r b D).Eq3 V ((Val.zeroAdd (r + 1) b D).φ (0 : Fin (r + 1))) (consOneEq b D) :=
    ⟨fun t => ⟨(⟨V.var t, (hV t).2.1⟩ : Fin r), Function.Embedding.refl _, rfl, fun _ => rfl⟩,
      fun t v => consOne_zero_eq_zero h2 ((hV t).2.2 v)⟩
  exact ExistsFintypeBoolCube.existsFintype_pow_mul_add aux40 h1 (Fintype.card_fin _) h

private lemma defStruct_one_eq_gt {r b D : ℕ} (h4 : D ≤ 2 ^ b) (f : @finImpSignType (Val.zeroAdd (r + 1) b D)) :
    ∃ (j : Fin (r + 1)) (sg : (Fin 3 ⊕ Fin (b + 2) → F) → SignType) (nb : (Fin 3 ⊕ Fin (b + 2) → F) → Fin (b + 1) → F),
      DefStructImp 1 (fun x => (sg x : GroupRing)) ∧
      (∀ k, DefStructImp 1 fun x : (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit → F => indic (x (.inr ()) = nb (fun t => x (.inl t)) k)) ∧
      (∀ x, encode (nb x) ≤ 2 ^ b) ∧ ∀ x, @finImpSignType.ev (Val.zeroAdd (r + 1) b D) f x =
        AddMonoidAlgebra.single (Finsupp.single (j : ℕ) ((encode (nb x) : ℤ) - D)) (sg x : ℤ) := by
  let _ := Val.fn283
  let R := Fin 3 ⊕ Fin (b + 2)
  have hD : encode (invFunEncodeLemma_prj (b + 1) D) = D := encode_invFun_eq_prj (by have := Nat.two_pow_pos b; omega)
  rcases f with s | ⟨j, γ, l⟩
  · refine ⟨0, fun x => s fun t => x (.inl t), fun _ => invFunEncodeLemma_prj (b + 1) D, ?_,
      fun k => one_eq_gt_indic (ι := R ⊕ Unit) (Unary.aux45 (.inr ())) (Unary.const 0) (Unary.const 0)
        fun o _ _ => o = invFunEncodeLemma_prj (b + 1) D k, fun _ => hD.trans_le h4, fun x => ?_⟩
    · refine aux524 (fn163.val (Unary.aux45 (.inl 0)) (Unary.aux45 (.inl 1)) (Unary.aux45 (.inl 2))
        fun p q o => (s ![p, q, o] : GroupRing)) fun x => ?_
      exact congrArg (fun v => (s v : GroupRing)) (funext fun t => by fin_cases t <;> rfl)
    · simp only [finImpSignType.ev, Sum.elim_inl, hD, sub_self, Finsupp.single_zero]
      generalize s _ = σ
      cases σ
      exacts [by simp, by simp [AddMonoidAlgebra.single_neg, AddMonoidAlgebra.one_def], rfl]
  · let sg : F → F → F → SignType := fun g p q =>
      if γ g = 1 then (if l 0 p = 0 then 0 else if l 1 q = 0 then 1 else -1) else 1
    let num : (R → F) → Fin b → F := fun x k => l k.succ.succ (x (.inr k.succ.succ))
    refine ⟨j, fun x => sg (x (.inl 0)) (x (.inr 0)) (x (.inr 1)),
      fun x k => if γ (x (.inl 0)) = 1 then aux24 (b + 1) (num x) k else invFunEncodeLemma_prj (b + 1) D k,
      fn163.val (Unary.aux45 _) (Unary.aux45 _) (Unary.aux45 _) fun g p q => (sg g p q : GroupRing),
      fun k => one_eq_gt_indic (ι := R ⊕ Unit) (Unary.aux45 (.inr ())) (Unary.aux45 (.inl (.inl 0)))
        (unary_eq_gt_aux (a := fun x => num fun t => x (.inl t)) (fun i => (Unary.aux45 _).map (l i.succ.succ)) k)
        fun o g p => o = if γ g = 1 then p else invFunEncodeLemma_prj (b + 1) D k, fun x => ?_, fun x => ?_⟩
    · by_cases hg : γ (x (.inl 0)) = 1 <;> simp only [hg, ite_true, ite_false]
      exacts [(encode_aux_eq_encode b.le_succ _).trans_le (encode_lt_pow_prj _).le, hD.trans_le h4]
    · by_cases hg : γ (x (.inl 0)) = 1 <;> simp only [finImpSignType.ev, Sum.elim_inr, sg, hg, ite_true, ite_false]
      · rw [show (fun k => aux24 (b + 1) (num x) k) = aux24 (b + 1) (num x) from rfl, encode_aux_eq_encode b.le_succ]; rfl
      · rw [show (fun k => invFunEncodeLemma_prj (b + 1) D k) = invFunEncodeLemma_prj (b + 1) D from rfl, hD, sub_self, Finsupp.single_zero]; rfl

theorem existsFintype_pow_mul_add_of_exists {T s α r b D w h₀ : ℕ} {H : ℕ → ℕ} {ι I : Type} {Φ : I → (BoolCube T → ι → F) → GroupRing} (hr : 1 ≤ r)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (h1 : H (r - 1) = H 0) (h2 : ∀ j, H j < 2 ^ w) (h3 : (s + 1) * 2 ^ (b + T) + D < 2 ^ w)
    (h4 : D ≤ 2 ^ b) (h : @ExistsFintypeBoolCube (Val.zeroAdd r b D) _ _ _ s α Φ) :
    ∃ Ψ : I → (BoolCube T → ι → F) → ℤ, @ExistsFintypeBoolCube Val.fn283 _ _ _
      (10 ^ 5 * (s * (b + 1) + r * (T + r + 1) * (w + r + 1) + h₀)) (α + T) (fun i x => (Ψ i x : GroupRing)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * aux25 H r (fn200 (Finsupp.single 0 (H 0)) * Φ i x) := by
  let _ := Val.fn283
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  choose j sg nb c1 c2 x2 falseTrueDef using defStruct_one_eq_gt (r := r) h4
  have hw : 0 < w := Nat.pos_of_ne_zero fun e => by have := h2 0; rw [e, h0] at this; omega
  have hm : 2 ^ T * (s * 2 ^ b) < 2 ^ w := by
    refine lt_of_le_of_lt ?_ h3
    rw [pow_add]; nlinarith [Nat.zero_le (2 ^ b * 2 ^ T)]
  obtain ⟨Ψ, x3, x4⟩ := NSImpImp3.existsFintype_mul_add_one (r := r) (V := Val.zeroAdd (r + 1) b D) h1 h0 hw hm h4 ⟨j, sg, nb, c1, c2, x2⟩ falseTrueDef h
  refine ⟨Ψ, x3.mono ?_ le_rfl fun _ _ => rfl, x4⟩
  have a1 : s * (b + 1 + 1) ≤ 3 * (s * (b + 1)) := by
    rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have a2 : (r + 1) * (T + r + 5) * (w + 1) ≤ 3 * ((r + 1) * (T + (r + 1) + 1) * (w + (r + 1) + 1)) := by
    rw [← mul_assoc, mul_left_comm]
    gcongr <;> omega
  omega

end
end CoreLib.Counting
