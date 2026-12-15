module

public import Arithmetic.CoreLib.Counting.CardAddMulTwistBy
public import Arithmetic.CoreLib.Counting.FintypeZeroIsValidImp

@[expose] public section

namespace CoreLib.Counting.NSElimZeroCard
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G α1 bool N : Type} [Fintype H] [Fintype G] [Fintype α1] [Fintype bool] [Fintype N] {κ σ R l β ld r : ℕ}
  (T : ImpImpImp H G bool ((Bool × Fin β) × N) (Fin ld × N)) (fl : G → Equiv.Perm H) (ε : α1 × N ≃ BoolCube l) (v₀ : H) (i₀ : G)
  (e : Struct67 κ H α1 bool ((Bool × Fin β) × N) (BoolCube l)) (e' : H × Bool × Fin β ≃ Fin r)

def fn105 (x : H → Bool × Fin β → Term l) (b : α1) (p : H × (Bool × Fin β) × N) : F := x p.1 p.2.1 (ε (b, p.2.2))

def fn260 (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1) → Term l) : GroupRing :=
  indic (∀ p, a (.inr (p, 0)) = a (.inr ((false, i₀), 0))) *
    ((if v = v₀ then T.fn21 e (a (.inr ((false, i₀), 0))) else 1) * T.fn144 e v (a (.inr ((false, i₀), 0)))
      (fun b p => a (.inl p.1) (ε (b, p.2))) fun b p => a (.inr (p.1, p.2.1.succ)) (ε (b, p.2.2)))

def mulLe (κ : ℕ) (s : Tri) (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin r → Term l) : GroupRing :=
  indic (∀ p, (fun t => a (.inr (p, t))) = fun t => a (.inr ((false, i₀), t))) *
    (indic (∀ t, a (.inr ((false, i₀), e' (v, t))) = a (.inl t)) *
      if v = v₀ then T.eq44 fl κ s (fn105 ε fun u t => a (.inr ((false, i₀), e' (u, t)))) else 1)

def eqConsEq : ((α1 → (H × G) × Fin ld × N → F) × (H × G → Term l)) ≃ (H × G → Fin (ld + 1) → Term l) where
  toFun u q := Fin.cons (u.2 q) fun t p => u.1 (ε.symm p).1 (q, t, (ε.symm p).2)
  invFun θ := (fun b p => θ p.1 p.2.1.succ (ε (b, p.2.2)), fun q => θ q 0)
  left_inv u := by simp
  right_inv θ := by
    funext q t
    induction t using Fin.cases <;> simp

variable {fl} in
lemma term_prod_elim_eq (h : ImpIffImp fl) (x : H → Bool × Fin β → Term l) :
    ∑ θ : H × G → Fin (ld + 1) → Term l, ∏ v, fn260 T ε v₀ i₀ e v (Sum.elim (x v) fun q => θ (fn271 fl v q.1) q.2) =
      T.eq44 fl κ none (fn105 ε x) := by
  have : Nonempty H := ⟨v₀⟩
  rw [← (eqConsEq ε).sum_comp, Fintype.sum_prod_type, ← T.ring fl e]
  refine sum_congr rfl fun u _ => ?_
  simp only [fn260, eqConsEq, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ,
    Equiv.symm_apply_apply]
  rw [prod_indic_eq_false h i₀ fun v Θ => (if v = v₀ then T.fn21 e Θ else 1) * T.fn144 e v Θ
    (fun b p => x v p.1 (ε (b, p.2))) fun b p => u b (fn271 fl v p.1, p.2)]
  refine sum_congr rfl fun Θ _ => ?_
  rw [prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ _)]
  rfl

variable {fl} in
lemma term_prod_mulLe_elim (h : ImpIffImp fl) (s : Tri) (x : H → Bool × Fin β → Term l) :
    ∑ θ : H × G → Fin r → Term l, ∏ v, mulLe T fl ε v₀ i₀ e' κ s v (Sum.elim (x v) fun q => θ (fn271 fl v q.1) q.2) =
      T.eq44 fl κ s (fn105 ε x) := by
  have : Nonempty H := ⟨v₀⟩
  simp only [mulLe, Sum.elim_inl, Sum.elim_inr]
  rw [prod_indic_eq_false h i₀ fun v (Θ : Fin r → Term l) => indic (∀ t, Θ (e' (v, t)) = x v t) *
    if v = v₀ then T.eq44 fl κ s (fn105 ε fun u t => Θ (e' (u, t))) else 1]
  have key : ∀ Θ : Fin r → Term l, (∀ v t, Θ (e' (v, t)) = x v t) ↔ Θ = fun k => x (e'.symm k).1 (e'.symm k).2 :=
    fun Θ => ⟨fun H => funext fun k => by rw [← H]; simp, fun H v t => by simp [H]⟩
  simp only [prod_mul_distrib, prod_indic_eq_indic, prod_ite_eq', mem_univ, ite_true, key, sum_indic_eq_mul_eq2, Equiv.symm_apply_apply]

variable [Val] {T} (hd : fn163 1 T.boolImpGroupRing) (fn94 : ∀ v, fn163 1 (T.impBoolImp v))
  (hF : Pred4 H G α1 bool ((Bool × Fin β) × N) (Fin ld × N) κ σ R)

lemma eq_gt_one3 {ι : Type} {s : ℕ} {Φ : (ι → F) → GroupRing} (h : fn163 s Φ) (p : Prop) [Decidable p] :
    fn163 s fun x => if p then Φ x else 1 := by
  by_cases hp : p <;> simp only [hp, ite_true, ite_false]
  exacts [h, eq_gt_one2]

include hd fn94 hF
lemma boolCube_mul_card_add (v : H) :
    BoolCubeImpEqGtEq ((2 * card G + 1) * 2 ^ l + 400404 * twistBy (card α1) R σ) (fn260 T ε v₀ i₀ e v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1)) × BoolCube l) := ⟨(.inr ((false, i₀), 0), 0)⟩
  refine aux523 ((card_mul_eq_gt fun p : Bool × G => card_eq_gt_indic_eq (K := BoolCube l) (fun _ => Unary.aux45 _) fun _ => Unary.aux45 _).mul
    ((eq_gt_one3 (card_add_mul_twistBy hd hF e fun _ => Unary.aux45 _) _).mul
      (mul_card_card fn94 hF e v (fun _ => Unary.aux45 _) (fun _ _ => Unary.aux45 _) fun _ _ => Unary.aux45 _))) (le_of_eq ?_)
  simp
  ring

lemma boolCube_mul_card_mul (t₀ : Fin β) (s : Tri) (v : H) :
    BoolCubeImpEqGtEq ((2 * card G * r + 2 * β) * 2 ^ l + 402 * twistBy (card α1) R σ) (mulLe T fl ε v₀ i₀ e' κ s v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin r) × BoolCube l) := ⟨(.inl (false, t₀), 0)⟩
  refine ((card_mul_eq_gt fun p : Bool × G => card_mul_eq_gt fun t : Fin r => card_eq_gt_indic_eq (K := BoolCube l)
      (fun k => Unary.aux45 (Sum.inr (p, t), k)) fun k => Unary.aux45 (Sum.inr ((false, i₀), t), k)).mul
    ((card_mul_eq_gt fun t : Bool × Fin β => card_eq_gt_indic_eq (K := BoolCube l) (fun k => Unary.aux45 (Sum.inr ((false, i₀), e' (v, t)), k))
      fun k => Unary.aux45 (Sum.inl t, k)).mul (eq_gt_one3 (mul_card hd fn94 hF fl s (X := fun a => fn105 ε fun u t k =>
        a (Sum.inr ((false, i₀), e' (u, t)), k)) fun _ _ => Unary.aux45 _) (v = v₀)))).mono (le_of_eq ?_) fun a => ?_
  · simp
    ring
  · simp only [mulLe, funext_iff (β := fun _ : Fin r => Term l)]

include ε v₀ i₀ e in
lemma imp_bool_fin_imp {fl} (h : ImpIffImp fl) (hβ : 0 < β) : ∃ A : NSAux.triImpBool (Term l) H G β ld,
    (∀ (x : H → Bool × Fin β → Term l) s, ∑ θ : H × G → Fin (NSAux.elimAddOne (card H) β ld s) → Term l,
      ∏ v, A s v (Sum.elim (x v) fun q => θ (fn271 fl v q.1) q.2) = T.eq44 fl κ s (fn105 ε x)) ∧
    ∀ s v, BoolCubeImpEqGtEq ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l + 400404 * twistBy (card α1) R σ) (A s v) := by
  let e' : H × Bool × Fin β ≃ Fin (2 * β * card H) := Fintype.equivFinOfCardEq (by simp; ring)
  refine ⟨fun s => match s with
    | none => fn260 T ε v₀ i₀ e
    | some c => mulLe T fl ε v₀ i₀ e' κ (some c), ?_, ?_⟩
  · rintro x (_ | c)
    exacts [term_prod_elim_eq T ε v₀ i₀ e h x, term_prod_mulLe_elim T ε v₀ i₀ e' h _ x]
  · rintro (_ | c) v
    · exact aux523 (boolCube_mul_card_add ε v₀ i₀ e hd fn94 hF v) (by gcongr; nlinarith [Nat.zero_le (card G * (2 * β * card H))])
    · exact aux523 (boolCube_mul_card_mul fl ε v₀ i₀ e' hd fn94 hF ⟨0, hβ⟩ _ v)
        (Nat.add_le_add (Nat.mul_le_mul_right _ (by nlinarith)) (by omega))

end
end CoreLib.Counting.NSElimZeroCard
