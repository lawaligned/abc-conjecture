module

public import Arithmetic.CoreLib.Counting.MulCardAddOneEqGtIndic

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
variable {ι : Type} {s b T : ℕ}

def mulAddPow (s b : ℕ) : ℕ := 24000 * (s + 2 ^ b) * (b + 1) ^ 3

lemma aux464 (J : Type) [Fintype J] {m : ℕ} (hm : 0 < m) :
    ∃ (n : ℕ) (grp : J → Fin n), n * m ≤ card J + m ∧ ∀ i, card {j // grp j = i} ≤ m := by
  have hn : card J ≤ (card J / m + 1) * m := by
    rw [mul_comm]; exact (Nat.lt_mul_div_succ _ hm).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := Fin (card J / m + 1) × Fin m) (by simpa)
  refine ⟨_, fun j => (e j).1, ?_, fun i => ?_⟩
  · have := Nat.div_mul_le_self (card J) m
    rw [add_mul, one_mul]; omega
  · have inj : Function.Injective fun j : {j // (e j).1 = i} => (e j.1).2 := fun j j' h =>
      Subtype.ext (e.injective (Prod.ext (j.2.trans j'.2.symm) h))
    simpa using Fintype.card_le_of_injective _ inj

lemma mulAdd_eq_gt_indic [Val] [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] (tendstoAtTop : card J ≤ s)
    (h1 : card K1 = b) (h2 : card K2 = b + 2) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    (G : (K1 → F) → K2 → F) (ha : ∀ j k, Unary (a · j k)) (ho : ∀ j k, Unary (o · j k)) :
    fn163 (mulAddPow s b) fun x => indic (∀ j, o x j = G (a x j)) := by
  obtain ⟨n, grp, hn, hg⟩ := aux464 J (m := 2 ^ b) (by positivity)
  have one : ∀ i : Fin n, fn163 (24000 * 2 ^ b * (b + 1) ^ 3) fun x =>
      indic (∀ j : {j // grp j = i}, o x j.1 = G (a x j.1)) := fun i => by
    have hi := hg i
    refine aux523 (mul_card_add_pow (J := {j // grp j = i}) (σ := b + 1) (g := fun _ => G)
      (a := fun x j => a x j.1) (o := fun x j => o x j.1)
      (by rw [h1, pow_succ]; omega) (fun j => ha j.1) (fun j => ho j.1) fun _ _ => Unary.const _) ?_
    rw [h1, h2]
    calc _ ≤ 1000 * (2 * 2 ^ b) * (3 * (b + 1)) * (2 * (b + 1)) ^ 2 := by gcongr <;> omega
      _ = _ := by ring
  refine (card_mul_eq_gt one).mono ?_ fun x => indic_eq_indic ⟨fun H j => H _ ⟨j, rfl⟩, fun H _ j => H j.1⟩
  rw [Fintype.card_fin, mulAddPow]
  calc _ = 24000 * (n * 2 ^ b) * (b + 1) ^ 3 := by ring
    _ ≤ _ := by gcongr; omega

structure Val.Eq3 (W V : Val) {K : Type} (dec : (K → F) → SignType × ℤ) (enc : SignType × ℤ → K → F) : Prop where
  struct3 : ∀ t, W.Struct57 (V.var t) dec
  decEncEq : ∀ t v, dec (enc (V.φ t v)) = V.φ t v

section
variable {V W : Val} {K N : Type} {dec : (K → F) → SignType × ℤ} {enc : SignType × ℤ → K → F}

def elimEqGt6 (nm : V.field61 → N → F) (f : @finImpSignType V) (v : @fn294 V → F) : N ⊕ Fin V.a → F :=
  f.elim (fun _ => 0) fun c => Sum.elim (nm c.1) fun k => c.2.2 k (v (.inr k))

def invFunEqGtInlEq [Nonempty V.field61] (nm : V.field61 → N → F) (enc : SignType × ℤ → K → F) (tag : N ⊕ Fin V.a → F) : K → F :=
  enc (V.φ (Function.invFun nm fun k => tag (.inl k)) fun k => tag (.inr k))

def elimEqGt13 (dec : (K → F) → SignType × ℤ) (f : @finImpSignType V) (v : @fn294 V → F) (o : K → F) : GroupRing :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (dec o) else 1

lemma elimEq_dec_invFun_enc [Nonempty V.field61] (h : W.Eq3 V dec enc) {nm : V.field61 → N → F} (hn : nm.Injective)
    (f : @finImpSignType V) (v : @fn294 V → F) : elimEqGt13 dec f v (invFunEqGtInlEq nm enc (elimEqGt6 nm f v)) = @finImpSignType.ev V f v := by
  rcases f with s | c
  · rfl
  · simp only [elimEqGt13, invFunEqGtInlEq, elimEqGt6, finImpSignType.ev, Sum.elim_inr, Sum.elim_inl, h.decEncEq]
    rw [Function.leftInverse_invFun hn c.1]

lemma eq_gt_elimEq_eq_of_unary [Nonempty ι] (nm : V.field61 → N → F) (f : @finImpSignType V) (arg : @fn294 V → ι) (k) :
    Unary fun x : ι → F => elimEqGt6 nm f (fun t => x (arg t)) k := by
  rcases f with s | c
  · exact Unary.const _
  · rcases k with k | k
    exacts [Unary.const _, (Unary.aux45 _).map (c.2.2 k)]

lemma eq_gt_elimEq_dec (h : W.Eq3 V dec enc) (f : @finImpSignType V) (arg : @fn294 V → ι) (o : K → ι) :
    @fn163 W ι 10 fun x => elimEqGt13 dec f (fun t => x (arg t)) fun k => x (o k) := by
  have : Nonempty ι := ⟨arg (.inl 0)⟩
  rcases f with s | c
  · refine (fn163.val (Unary.aux45 (arg (.inl 0))) (Unary.aux45 (arg (.inl 1))) (Unary.aux45 (arg (.inl 2)))
      fun p q r => (s ![p, q, r] : SignType)).mono (by omega) fun x => ?_
    simp only [elimEqGt13, Sum.elim_inl]
    congr 2; funext t; fin_cases t <;> rfl
  · exact impGroup2 _ 1 _ _ ((Unary.aux45 (arg (.inl 0))).map c.2.1) (fn163.eq10 (h.struct3 c.1) fun k => Unary.aux45 (o k))

lemma mul_add_mulAdd_eq [Fintype K] [Fintype N] [Nonempty V.field61] (h : W.Eq3 V dec enc) {nm : V.field61 → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {C : Type} [Fintype C] (hC : card C ≤ s)
    (arg : C → @fn294 V → ι) (rel : C → @finImpSignType V) :
    @fn163 W ι (s * (b + 12) + mulAddPow s b) fun x => ∏ c, @finImpSignType.ev V (rel c) fun t => x (arg c t) := by
  rcases isEmpty_or_nonempty C with _ | ⟨⟨c₀⟩⟩
  · exact aux524 eq_gt_one2 fun x => by simp
  have : Nonempty ι := ⟨arg c₀ (.inl 0)⟩
  have mul_mul_add2 := @mulAdd_eq_gt_indic (ι ⊕ C × K) s b W _ C (N ⊕ Fin V.a) K _ _ _ hC (by simpa using h1) h2
    (fun x c => elimEqGt6 nm (rel c) fun t => x (.inl (arg c t))) (fun x c k => x (.inr (c, k))) (invFunEqGtInlEq nm enc)
    (fun c => eq_gt_elimEq_eq_of_unary (ι := ι ⊕ C × K) nm (rel c) fun t => .inl (arg c t)) fun _ _ => Unary.aux45 _
  have read := card_mul_eq_gt_prod fun c => eq_gt_elimEq_dec (ι := ι ⊕ C × K) h (rel c) (fun t => .inl (arg c t)) fun k => .inr (c, k)
  refine (elim_of_card_add (mul_mul_add2.mul read)).mono ?_ fun x => ?_
  · rw [Fintype.card_prod, h2]
    calc _ = card C * (b + 12) + mulAddPow s b := by ring
      _ ≤ _ := by gcongr
  · simp only [Sum.elim_inl, Sum.elim_inr]
    let code : C × K → F := fun p => invFunEqGtInlEq nm enc (elimEqGt6 nm (rel p.1) fun t => x (arg p.1 t)) p.2
    have h6 : ∀ u : C × K → F, (∀ c, (fun k => u (c, k)) =
        invFunEqGtInlEq nm enc (elimEqGt6 nm (rel c) fun t => x (arg c t))) ↔ u = code := fun u => by
      simp only [funext_iff, Prod.forall, code]
    simp only [h6]
    rw [sum_indic_eq_mul_eq2 code fun u => ∏ c, elimEqGt13 dec (rel c) (fun t => x (arg c t)) fun k => u (c, k)]
    exact prod_congr rfl fun c _ => elimEq_dec_invFun_enc h hn _ _

lemma field_mul_add_mulAdd [Fintype K] [Fintype N] [Nonempty V.field61] (h : W.Eq3 V dec enc) {nm : V.field61 → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {Θ : (BoolCube T → ι → F) → GroupRing}
    (H : @field30 V _ _ s Θ) : @field30 W _ _ (s * (b + 13) + mulAddPow s b) Θ := by
  obtain ⟨A, C, _, _, arg, rel, hA, hC, e⟩ := H
  refine field182 (eq_gt_elim_of_field_card (field_eq_gt_prod (mul_add_mulAdd_eq h hn h1 h2 hC arg rel))) ?_ fun x => e x
  rw [show s * (b + 13) = s + s * (b + 12) by ring]; omega

lemma and_permute [Nonempty V.field61] (h : card V.field61 * 2 ^ V.a ≤ 2 ^ b) :
    V.a ≤ b ∧ ∃ nm : V.field61 → Fin (b - V.a) → F, nm.Injective := by
  have hp : 0 < card V.field61 := Fintype.card_pos
  have ha : V.a ≤ b := (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ hp).trans h)
  have hc : card V.field61 ≤ 2 ^ (b - V.a) := by
    refine Nat.le_of_mul_le_mul_right (h.trans_eq ?_) (by positivity : 0 < 2 ^ V.a)
    rw [← pow_add, Nat.sub_add_cancel ha]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := V.field61) (β := Fin (b - V.a) → F) (by simpa using hc)
  exact ⟨ha, e, e.injective⟩

theorem ExistsFintypeBoolCube.existsFintype_pow_mul_add [Fintype K] (h : W.Eq3 V dec enc) (h1 : card V.field61 * 2 ^ V.a ≤ 2 ^ b)
    (h2 : card K = b + 2) {α : ℕ} {I : Type} {Φ : I → (BoolCube T → ι → F) → GroupRing} (H : @ExistsFintypeBoolCube V _ _ _ s α Φ) :
    @ExistsFintypeBoolCube W _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, e⟩ := H
  refine ⟨D, _, Θ, d, hD, ?_, e⟩
  have size : s * (b + 13) + mulAddPow s b ≤ 10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3 := by
    have hb : b + 1 ≤ (b + 1) ^ 3 := Nat.le_self_pow (by omega) _
    have : s * (b + 13) ≤ (s + 2 ^ b) * (13 * (b + 1) ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    rw [mulAddPow]; nlinarith [Nat.zero_le ((s + 2 ^ b) * (b + 1) ^ 3)]
  rcases isEmpty_or_nonempty V.field61 with hE | _
  · refine field182 (field30.lift' (V := V) (V' := W) (fun t => hE.elim t) hΘ) (le_trans ?_ size) fun _ => rfl
    nlinarith [Nat.zero_le (mulAddPow s b), Nat.zero_le (s * b)]
  · obtain ⟨ha, nm, hn⟩ := and_permute h1
    exact field182 (field_mul_add_mulAdd h hn (by simp; omega) h2 hΘ) size fun _ => rfl
end

def consOneEq (b D : ℕ) (p : SignType × ℤ) : Fin (b + 2) → F :=
  Fin.cons (if p.1 = 0 then 0 else 1) (Fin.cons (if p.1 = 1 then 0 else 1) (invFunEncodeLemma_prj b (p.2 + D).toNat))

lemma consOne_zero_eq_zero {D : ℕ} (hD : 2 * D < 2 ^ b) {p : SignType × ℤ} (hp : |p.2| ≤ D) :
    ((if consOneEq b D p 0 = 0 then 0 else if consOneEq b D p 1 = 0 then 1 else -1 : SignType),
      (encode (fun k : Fin b => consOneEq b D p k.succ.succ) : ℤ) - D) = p := by
  obtain ⟨σ, h⟩ := p
  have hh := abs_le.1 hp
  have e1 : consOneEq b D (σ, h) 1 = if σ = 1 then 0 else 1 := rfl
  refine Prod.ext ?_ ?_
  · rw [e1]; rcases σ with _ | _ | _ <;> simp [consOneEq]
  · simp only [consOneEq, Fin.cons_succ]
    rw [encode_invFun_eq_prj (by simp only at hh; omega)]
    simp only at hh; omega

end
end CoreLib.Counting
