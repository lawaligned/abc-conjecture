module

public import Arithmetic.CoreLib.Counting.IndicEqOneIff

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
noncomputable section
attribute [local instance] Val.fn283

def sumMemSingleLemmaBoolCube {l : ℕ} (L : Finset (Fin l)) (s : BoolCube l) : BoolCube l := ∑ i ∈ L, Pi.single i (s i)

lemma sumMem_univ_eq {l : ℕ} (s : BoolCube l) : sumMemSingleLemmaBoolCube univ s = s := univ_sum_single s

lemma mul_card_boolCube_add_of_imp_boolCube {l : ℕ} {Q K : Type} [Fintype Q] [Fintype K] (r : K → BoolCube l × Q) (L : Finset (Fin l)) :
    ∀ {ι : Type} {s : (ι → F) → BoolCube l} {u : (ι → F) → BoolCube l × Q → F} {v : (ι → F) → K → F},
      (∀ i, Unary (s · i)) → (∀ p, Unary (u · p)) → (∀ k, Unary (v · k)) →
      fn163 (129 * #L * card (BoolCube l × Q) + card K) fun x =>
        indic (∀ k, v x k = u x ((r k).1 + sumMemSingleLemmaBoolCube L (s x), (r k).2)) := by
  induction L using Finset.induction_on with
  | empty =>
    intro ι s u v _ hu fn94
    refine (card_mul_eq_gt fun k => one_eq_gt_indic (fn94 k) (hu (r k)) (fn94 k) fun a b _ => a = b).mono (by simp) fun x => ?_
    simp [sumMemSingleLemmaBoolCube]
  | insert i L hi ih =>
    intro ι s u v hs hu fn94
    have eqGt8 : fn163 (card (BoolCube l × Q) * 128) fun x : ι ⊕ BoolCube l × Q → F => indic (∀ p : BoolCube l × Q, x (.inr p) =
        u (fun j => x (.inl j)) (p.1 + Pi.single i (s (fun j => x (.inl j)) i), p.2)) := by
      refine aux524 (card_mul_eq_gt fun p : BoolCube l × Q => eq_gt_indic (.aux45 (.inr p)) ((hs i).eq_gt_eq_gt2 .inl) ((hu p).eq_gt_eq_gt2 .inl)
        ((hu (p.1 + Pi.single i 1, p.2)).eq_gt_eq_gt2 .inl) fun w c a b => w = if c = 1 then b else a) fun x => ?_
      rcases eq_zero_or_eq_one (s (fun j => x (.inl j)) i) with c | c <;> simp [c]
    have Pred41 := ih (ι := ι ⊕ BoolCube l × Q) (u := fun x p => x (.inr p)) (fun i => (hs i).eq_gt_eq_gt2 .inl) (fun _ => .aux45 _)
      fun k => (fn94 k).eq_gt_eq_gt2 .inl
    refine aux523 (card_add_eq_gt (add_eq_gt_indic eqGt8 Pred41) (fun x p => u x (p.1 + Pi.single i (s x i), p.2)) fun x w => ?_) ?_
    · simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff (f := w)]
      refine and_congr_right fun e => ?_
      simp only [e, sumMemSingleLemmaBoolCube, sum_insert hi, add_comm (Pi.single i (s x i) : BoolCube l), add_assoc]
    · rw [card_insert_of_notMem hi]
      exact le_of_eq (by ring)

lemma mul_card_boolCube_add {l : ℕ} {Q K ι : Type} [Fintype Q] [Fintype K] (r : K → BoolCube l × Q) {s : (ι → F) → BoolCube l}
    {u : (ι → F) → BoolCube l × Q → F} {v : (ι → F) → K → F} (hs : ∀ i, Unary (s · i)) (hu : ∀ p, Unary (u · p))
    (fn94 : ∀ k, Unary (v · k)) :
    fn163 (129 * l * card (BoolCube l × Q) + card K) fun x => indic (∀ k, v x k = u x ((r k).1 + s x, (r k).2)) := by
  simpa only [sumMem_univ_eq, card_univ, Fintype.card_fin] using mul_card_boolCube_add_of_imp_boolCube r univ hs hu fn94

lemma eq_gt_indic_eq_of_field_card {l T : ℕ} (τ : BoolCube l → BoolCube T) (Q K : Type) [Fintype Q] [Fintype K] (r : K → BoolCube l × Q) :
    field30 (card (BoolCube l × Q) + ((129 * l * card (BoolCube l × Q) + card (BoolCube l × Q)) +
      (129 * l * card (BoolCube l × Q) + card K))) fun z : BoolCube T → Fin l ⊕ BoolCube l × Q ⊕ K → F =>
      indic (∀ g k, ∀ d, d = (r k).1 + (fun i => z g (.inl i)) →
        z g (.inr (.inr k)) = z (g + τ d) (.inr (.inl (d + fun i => z (g + τ d) (.inl i), (r k).2)))) := by
  have x2 := mul_card_boolCube_add (ι := BoolCube T × ((Fin l ⊕ BoolCube l × Q ⊕ K) ⊕ BoolCube l × Q)) id
    (s := fun w i => w (0, .inl (.inl i))) (u := fun w p => w (0, .inl (.inr (.inl p))))
    (v := fun w p => w (0, .inr p)) (fun _ => .aux45 _) (fun _ => .aux45 _) fun _ => .aux45 _
  have x3 := mul_card_boolCube_add (ι := BoolCube T × ((Fin l ⊕ BoolCube l × Q ⊕ K) ⊕ BoolCube l × Q)) r
    (s := fun w i => w (0, .inl (.inl i))) (u := fun w p => w (τ p.1, .inr p))
    (v := fun w k => w (0, .inl (.inr (.inr k)))) (fun _ => .aux45 _) (fun _ => .aux45 _) fun _ => .aux45 _
  refine field182 (eq_gt_elim_of_field_card (field_eq_gt_prod (add_eq_gt_indic x2 x3))) le_rfl fun z => ?_
  simp only [prod_indic_eq_indic, add_zero, Sum.elim_inl, Sum.elim_inr, id, forall_and, forall_eq]
  refine (Counting.NS181.sum_indic_eq_indic (fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2)))) fun y => ?_).symm
  rw [funext_iff]
  simp only [funext_iff]
  exact and_congr_right fun e => by simp only [e]

theorem eq_gt_indic_inr {T' l T : ℕ} (ε : BoolCube T' × BoolCube l ≃+ BoolCube T) (Q : Type) [Fintype Q] (S : BoolCube l → Prop) :
    ExistsFintypeUnitEq (1000 * (l + 1) * 2 ^ l * card Q) T fun x : BoolCube T → BoolCube l × Q ⊕ Q × {j // S j} → F =>
      indic (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  have hl : l ≤ T := by
    have h : 2 ^ (T' + l) = 2 ^ T := by simpa [pow_add] using Fintype.card_congr ε.toEquiv
    have := Nat.pow_right_injective le_rfl h
    omega
  have hK : card (Q × {j // S j}) ≤ card (BoolCube l × Q) := by
    rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
    exact Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
  refine ⟨Fin l, inferInstance, _, fun _ g => (ε.symm g).2, by simpa using hl,
    field182 (eq_gt_indic_eq_of_field_card (fun d => ε (0, d)) Q (Q × {j // S j}) fun k => (k.2.1, k.1)) ?_ fun _ => rfl,
    fun _ x => indic_eq_indic ?_⟩
  · rw [mul_assoc (1000 * (l + 1)), show 2 ^ l * card Q = card (BoolCube l × Q) by simp]
    nlinarith [Nat.zero_le (l * card (BoolCube l × Q))]
  have two : ∀ a b : BoolCube l, a + (b + a) = b := fun a b => funext fun i => by
    have : ∀ c e : F, c + (e + c) = e := by decide
    exact this _ _
  have le14 : ∀ a b : BoolCube l, b + a + b = a := fun a b => by rw [add_comm, add_comm b a, two]
  rw [ε.surjective.forall]
  simp only [Sum.elim_inl, Sum.elim_inr, forall_eq, Prod.forall, ← map_add, AddEquiv.symm_apply_apply,
    Prod.mk_add_mk, add_zero, two, le14, Subtype.forall]

end
end CoreLib.Counting
