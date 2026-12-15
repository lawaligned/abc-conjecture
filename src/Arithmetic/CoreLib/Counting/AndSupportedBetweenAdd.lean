module

public import Arithmetic.CoreLib.Counting.MulCardAddOneEqGtIndic

@[expose] public section

namespace CoreLib.Counting.NSAux
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable [Val] {ι κ : Type} {D j l s s' : ℕ}

def AndSupportedBetweenAdd (D j s : ℕ) (f : (ι → Term l) → GroupRing) : Prop :=
  BoolCubeImpEqGtEq s f ∧ ∀ a, SupportedBetween j (j + 1) (f a) ∧ nrm D (f a) ≤ 2 ^ (2 * s)

def ExistsOptionEq (g : (ι → Term l) → Term l) : Prop := ∃ r : Option ι, ∀ x, g x = r.elim 0 x

omit [Val] in
lemma ExistsOptionEq.aux45 (i : ι) : ExistsOptionEq fun x : ι → Term l => x i := ⟨some i, fun _ => rfl⟩
omit [Val] in
lemma ExistsOptionEq.opt (o : Option κ) (r : κ → ι) : ExistsOptionEq fun x : ι → Term l => o.elim 0 fun k => x (r k) :=
  ⟨o.map r, fun _ => by cases o <;> rfl⟩

lemma card_add_mul_pow {J : Type} [Fintype J] {Φ : J → (ι → F) → GroupRing} (h : ∀ c, fn163 s (Φ c)) :
    fn163 (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, Φ c x := by
  have x2 := eq_gt_eq_gt11 (mul_pow_card J fun b => indic (∃ c, b = Pi.single c 1)) (Sum.inr : J → ι ⊕ J)
  have gate := card_mul_eq_gt_prod fun c => impGroup2 _ _ _ _ (Unary.aux45 (Sum.inr c : ι ⊕ J)) (eq_gt_eq_gt11 (h c) Sum.inl)
  refine aux524 (elim_of_card_add (x2.mul gate)) fun x => ?_
  refine Fintype.sum_of_injective (fun c => Pi.single c (1 : F)) (fun c c' e => ?_) _ _ (fun b hb => ?_) fun c => ?_
  · by_contra h6
    simpa [h6] using congrFun e c
  · exact mul_eq_zero_of_left (indic_eq_zero fun ⟨c, e⟩ => hb ⟨c, e.symm⟩) _
  · rw [indic_eq_one ⟨c, rfl⟩, one_mul, Fintype.prod_eq_single c fun c' hc => by simp [hc]]
    simp

namespace AndSupportedBetweenAdd
variable {f g : (ι → Term l) → GroupRing}

lemma mono (h : AndSupportedBetweenAdd D j s f) (hs : s ≤ s') : AndSupportedBetweenAdd D j s' f :=
  ⟨aux523 h.1 hs, fun a => ⟨(h.2 a).1, (h.2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩

lemma congr (h : AndSupportedBetweenAdd D j s f) (e : ∀ a, g a = f a) : AndSupportedBetweenAdd D j s g := by rwa [funext e]

lemma comp [Nonempty κ] (h : AndSupportedBetweenAdd D j s f) {t : (κ → Term l) → ι → Term l} (ht : ∀ i, ExistsOptionEq (t · i)) :
    AndSupportedBetweenAdd D j s fun x => f (t x) := by
  refine ⟨fn163.comp h.1 (g := fun x q => t (fun k p => x (k, p)) q.1 q.2) fun q => ?_, fun a => h.2 _⟩
  obtain ⟨r, hr⟩ := ht q.1
  simp only [hr]
  cases r with
  | none => exact Unary.const 0
  | some k => exact Unary.aux45 (k, q.2)

lemma aux5 {J : Type} [Fintype J] {f : J → (ι → Term l) → GroupRing} (h : ∀ c, AndSupportedBetweenAdd D j s (f c)) :
    AndSupportedBetweenAdd D j (card J * s) fun x => ∏ c, f c x := by
  refine ⟨card_mul_eq_gt_prod fun c => (h c).1, fun a => ⟨SupportedBetween.aux5 fun c _ => ((h c).2 a).1, (nrm_prod_mem_le ..).trans ?_⟩⟩
  refine (prod_le_prod₀ (fun c _ => zero_le_nrm ..) fun c _ => ((h c).2 a).2).trans_eq ?_
  rw [prod_const, ← pow_mul, card_univ]
  congr 1; ring

private lemma nrm_sum_le_pow2 {J : Type} [Fintype J] {w : J → GroupRing} {n : ℕ} (tendstoAtTop : card J ≤ 2 ^ n)
    (h : ∀ c, nrm D (w c) ≤ 2 ^ (2 * s)) (hs : n + 2 * s ≤ 2 * s') : nrm D (∑ c, w c) ≤ 2 ^ (2 * s') := by
  refine (nrm_sum_mem_le ..).trans ((sum_le_card_nsmul _ _ _ fun c _ => h c).trans ?_)
  have hJ' : (card J : ℝ) ≤ 2 ^ n := by exact_mod_cast tendstoAtTop
  rw [card_univ, nsmul_eq_mul]
  calc _ ≤ (2 : ℝ) ^ n * 2 ^ (2 * s) := by gcongr
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two hs

lemma aux16 {B : Type} [Fintype B] {f : (ι ⊕ B → Term l) → GroupRing} (h : AndSupportedBetweenAdd D j s f) :
    AndSupportedBetweenAdd D j (card B * 2 ^ l + s) fun x => ∑ b : B → Term l, f (Sum.elim x b) := by
  refine ⟨?_, fun a => ⟨SupportedBetween.aux16 fun b _ => (h.2 _).1,
    nrm_sum_le_pow2 (n := card B * 2 ^ l) (by simp [← pow_mul, mul_comm]) (fun b => (h.2 _).2) (by omega)⟩⟩
  refine aux524 (aux523 (elim_of_card_add (B := B × BoolCube l) (eq_gt_eq_gt11 h.1
    fun y => y.1.elim (fun i => .inl (i, y.2)) fun b => .inr (b, y.2))) (by simp)) fun x => ?_
  refine ((Equiv.curry B (BoolCube l) F).sum_comp _).symm.trans (sum_congr rfl fun u _ => congrArg _ ?_)
  ext (i | i) <;> rfl

lemma add {J : Type} [Fintype J] {f : J → (ι → Term l) → GroupRing} (h : ∀ c, AndSupportedBetweenAdd D j s (f c)) :
    AndSupportedBetweenAdd D j (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, f c x := by
  refine ⟨card_add_mul_pow fun c => (h c).1, fun a => ⟨SupportedBetween.aux16 fun c _ => ((h c).2 a).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with _ | _
  · simp
  have := Nat.mul_le_mul_right (10 * s) (Fintype.card_pos (α := J))
  exact nrm_sum_le_pow2 Nat.lt_two_pow_self.le (fun c => ((h c).2 a).2) (by omega)

lemma eq {J : Type} [Fintype J] (a b : J → ι) :
    AndSupportedBetweenAdd D j (card J * 2 ^ l) fun x : ι → Term l => indic (∀ c, x (a c) = x (b c)) := by
  refine ⟨?_, fun x => ⟨(ExistsSignTypeEq.indic _).f670928, (nrm_indic_le_one _).trans (one_le_pow₀ one_le_two)⟩⟩
  refine aux524 (aux523 (card_mul_eq_gt fun c => card_mul_eq_gt fun p : BoolCube l => one_eq_gt_indic (Unary.aux45 (a c, p)) (Unary.aux45 (b c, p))
    (Unary.aux45 (a c, p)) fun u v _ => u = v) (by simp)) fun x => indic_eq_indic ?_
  simp only [funext_iff]

end AndSupportedBetweenAdd

end
end CoreLib.Counting.NSAux
