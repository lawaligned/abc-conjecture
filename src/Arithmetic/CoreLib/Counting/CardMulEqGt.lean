module

public import Arithmetic.CoreLib.Counting.ExistsFintypeBoolCube
import Arithmetic.CoreLib.Counting.Lemmas2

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
variable [V₀ : Val]
lemma indic_and_eq_indic_mul_indic (p q : Prop) : (indic (p ∧ q) : GroupRing) = indic p * indic q := (indic_mul_indic_eq_indic_and ..).symm
lemma indic_groupRing_eq_prod {J : Type} [Fintype J] (p : J → Prop) : (indic (∀ j, p j) : GroupRing) = ∏ j, indic (p j) := (prod_indic_eq_indic ..).symm
lemma NS181.sum_indic_eq_indic {A} [Fintype A] {p : A → Prop} {q : Prop} (a : A) (h : ∀ b, p b ↔ b = a ∧ q) :
    ∑ b, (indic (p b) : GroupRing) = indic q := by
  simp only [h, indic_and_eq_indic_mul_indic]
  rw [sum_eq_single a (fun b _ hb => by simp [indic, hb]) (by simp)]; simp [indic]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → GroupRing}
lemma NS181.sum_eq_sum_elim2 {A B : Type} [Fintype A] [Fintype B] (f : (A ⊕ B → F) → GroupRing) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun u => by
    congr 1; funext i; cases i <;> rfl

namespace fn163
lemma mono (h : fn163 s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : fn163 s' Ψ :=
  let ⟨A, C, a, c, d, f, g, i, j⟩ := h
  ⟨A, C, a, c, d, f, g.trans hs, i.trans hs, fun x => e x ▸ j x⟩
lemma comp (h : fn163 s Φ) {g : (κ → F) → ι → F} (hg : ∀ i, Unary fun x => g x i) : fn163 s fun x => Φ (g x) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ e using hg
  refine ⟨A, C, _, _, fun c t => (arg c t).map r id,
    fun c => (rel c).aux36 fun t => Sum.elim φ (fun _ => id) (arg c t), h1, h2, fun x => (h3 _).trans ?_⟩
  simp only [finImpSignType.eq241]
  refine sum_congr rfl fun a _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  cases arg c t
  exacts [e _ _, rfl]
lemma val {f g k : (ι → F) → F} (hf : Unary f) (hg : Unary g) (hk : Unary k) (p : F → F → F → GroupRing)
    (hp : ∀ a b c, ExistsSignTypeEq (p a b c) := by tac_intros) : fn163 1 fun x => p (f x) (g x) (k x) := by
  choose q hq using hp
  refine comp (Φ := fun v : Fin 3 → F => p (v 0) (v 1) (v 2)) (g := fun x => ![f x, g x, k x])
    ⟨Empty, Unit, inferInstance, inferInstance, fun _ => Sum.elim .inl fun _ => .inl 0,
      fun _ => .inl fun v => q (v 0) (v 1) (v 2), by simp, by simp, fun x => ?_⟩
    fun i => by fin_cases i <;> assumption
  simp [finImpSignType.ev, hq]
lemma eq10 [Nonempty ι] {i : ℕ} {ψ : (κ → F) → SignType × ℤ} (h : V₀.Struct57 i ψ) {g : (ι → F) → κ → F}
    (hg : ∀ k, Unary (g · k)) : fn163 1 fun x => Counting.mono i (ψ (g x)) := by
  obtain ⟨t, e, h6, hφ⟩ := h
  choose r φ hr using hg
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨Empty, Unit, inferInstance, inferInstance,
    fun _ => Sum.elim (fun _ => .inl i₀) fun k => .inl (Function.extend e r (fun _ => i₀) k),
    fun _ => .inr (t, fun _ => 1, Function.extend e φ fun _ => id), by simp, by simp, fun x => ?_⟩
  simp [finImpSignType.ev, h6, hφ, e.injective.extend_apply, ← hr]
omit V₀ in
lemma lift' {V V' : Val} (h : V.Le V') (H : @fn163 V _ s Φ) : @fn163 V' _ s Φ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose x2 r e using fun c => finImpSignType.aux345 h (rel c)
  refine ⟨A, C, _, _, fun c t => arg c (r c t), x2, h1, h2, fun x => (h3 x).trans ?_⟩
  exact sum_congr rfl fun a _ => prod_congr rfl fun c _ => (e c _).symm
lemma lift (H : DefStructImp s Φ) : fn163 s Φ := lift' (Val.aux512 V₀) H
lemma one_one {f g k : (ι → F) → F} (hf : Unary f) (hg : Unary g) (hk : Unary k) (p : F → F → F → Prop) :
    fn163 1 fun x => indic (p (f x) (g x) (k x)) := val hf hg hk fun a b c => indic (p a b c)
lemma sum_eq_gt_prod {J : Type} [Fintype J] {s : J → ℕ} {Φ : J → (ι → F) → GroupRing} (h : ∀ j, fn163 (s j) (Φ j)) :
    fn163 (∑ j, s j) fun x => ∏ j, Φ j x := by
  choose A C oneLe7 oneLeField2 arg rel h1 h2 h3 using h
  refine ⟨Σ j, A j, Σ j, C j, inferInstance, inferInstance,
    fun c t => (arg c.1 c.2 t).map id (Sigma.mk c.1), fun c => rel c.1 c.2,
    by simpa using sum_le_sum fun j _ => h1 j, by simpa using sum_le_sum fun j _ => h2 j, fun x => ?_⟩
  simp only [h3, Fintype.prod_sum, Fintype.prod_sigma]
  refine Fintype.sum_equiv (Equiv.piCurry fun j (_ : A j) => F).symm _ _ fun a =>
    prod_congr rfl fun j _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  cases arg j c t <;> rfl
lemma mul (h : fn163 s Φ) (h' : fn163 s' Ψ) : fn163 (s + s') fun x => Φ x * Ψ x :=
  (sum_eq_gt_prod (J := Bool) (s := fun b => cond b s s') (Φ := fun b => cond b Φ Ψ) fun b => by cases b <;> assumption).mono
    (by simp) fun x => by simp
lemma eq_gt_and {p q : (ι → F) → Prop} (h : fn163 s fun x => indic (p x)) (h' : fn163 s' fun x => indic (q x)) :
    fn163 (s + s') fun x => indic (p x ∧ q x) := (h.mul h').mono le_rfl fun _ => (indic_and_eq_indic_mul_indic _ _).symm
lemma all {J : Type} [Fintype J] {p : J → (ι → F) → Prop} (h : ∀ j, fn163 s fun x => indic (p j x)) :
    fn163 (Fintype.card J * s) fun x => indic (∀ j, p j x) := (sum_eq_gt_prod h).mono (by simp) fun _ => (indic_groupRing_eq_prod _).symm
lemma aux16 {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → GroupRing} (h : fn163 s Φ) :
    fn163 (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => Equiv.sumAssoc _ _ _ (arg c t), rel,
    by simpa using h1, by omega, fun x => ?_⟩
  simp only [h3, NS181.sum_eq_sum_elim2]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases arg c t with (_ | _) | _ <;> rfl
lemma elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : fn163 s fun x => indic (p x)) (f : (ι → F) → B → F) (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) :
    fn163 (Fintype.card B + s) fun x => indic (q x) := h.aux16.mono le_rfl fun x => NS181.sum_indic_eq_indic _ (e x)
end fn163

lemma NS181.mul_add_one_eq4 (n : ℕ) : ∀ {ι : Type} {a b : (ι → F) → Fin n → F} {ci co : (ι → F) → F}, (∀ i, Unary fun x => a x i) →
    (∀ i, Unary fun x => b x i) → Unary ci → Unary co →
    fn163 (5 * n + 1) fun x => indic (co x = 1 ↔ encode (a x) < encode (b x) ∨ encode (a x) = encode (b x) ∧ ci x = 1) := by
  induction n with
  | zero => exact fun _ _ hi ho => (fn163.one_one ho hi hi fun o i _ => o = 1 ↔ i = 1).mono le_rfl fun x => by simp [encode_eq_sum_mul_prj]
  | succ n ih =>
    intro ι a b ci co ha hb hi ho
    have v : ∀ t, Unary fun x : ι ⊕ Bool → F => x (.inr t) := fun t => Unary.aux45 _
    refine (((fn163.one_one (v false) ((ha 0).eq_gt_eq_gt2 Sum.inl) ((hb 0).eq_gt_eq_gt2 Sum.inl) fun e p q => e = p + q).eq_gt_and
      (((fn163.one_one (v false) (v true) (hi.eq_gt_eq_gt2 Sum.inl) fun e c i => e = 0 → c = i).eq_gt_and
        (fn163.one_one (v false) (v true) ((hb 0).eq_gt_eq_gt2 Sum.inl) fun e c q => e = 1 → c = q)).eq_gt_and
      (ih (a := fun x i => a (fun j => x (.inl j)) i.succ) (b := fun x i => b (fun j => x (.inl j)) i.succ)
        (fun i => (ha _).eq_gt_eq_gt2 Sum.inl) (fun i => (hb _).eq_gt_eq_gt2 Sum.inl) (v true) (ho.eq_gt_eq_gt2 Sum.inl)))).elim
      (fun x t => cond t (if a x 0 = b x 0 then ci x else b x 0) (a x 0 + b x 0)) fun x u => ?_).mono
      (by simp; omega) fun _ => rfl
    have e : ∀ c : Fin (n + 1) → F, encode c = (c 0).val + 2 * encode fun i => c i.succ := fun c => by
      simp only [encode_eq_sum_mul_prj, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
      congr 1; exact sum_congr rfl fun i _ => by ring
    simp only [Sum.elim_inl, Sum.elim_inr, e (a x), e (b x), funext_iff, Bool.forall_bool, cond]
    generalize (encode fun i => a x i.succ) = A, (encode fun i => b x i.succ) = B, a x 0 = p, b x 0 = q, ci x = i,
      u false = y, u true = z
    have k : ∀ p q i y z : F, y = p + q ∧ (y = 0 → z = i) ∧ (y = 1 → z = q) ↔
      y = p + q ∧ z = if p = q then i else q := by decide
    have h6 : ∀ p q i : F, (if p = q then i else q) = 1 ↔ p.val < q.val ∨ p.val = q.val ∧ i = 1 := by decide
    rw [← and_assoc, k]
    refine and_congr_right fun h => iff_congr Iff.rfl ?_
    have := ZMod.val_lt p; have := ZMod.val_lt q
    rw [h.2, h6]
    by_cases hi : i = 1 <;> simp only [hi, and_true, and_false, or_false] <;> omega

lemma fn163.mul_add_eq_gt_indic_encode_mul [Nonempty ι] {n n'} {a b : (ι → F) → Fin n → F} {a' b' : (ι → F) → Fin n' → F}
    (ha : ∀ i, Unary fun x => a x i) (hb : ∀ i, Unary fun x => b x i) (ha' : ∀ i, Unary fun x => a' x i)
    (hb' : ∀ i, Unary fun x => b' x i) : fn163 (5 * (n + n') + 3) fun x =>
      indic (encode (a x) * 2 ^ n' + encode (a' x) < encode (b x) * 2 ^ n' + encode (b' x)) := by
  refine (((NS181.mul_add_one_eq4 n' (fun i => (ha' i).eq_gt_eq_gt2 Sum.inl) (fun i => (hb' i).eq_gt_eq_gt2 Sum.inl) (Unary.const 0)
    (Unary.aux45 (.inr ()))).eq_gt_and (NS181.mul_add_one_eq4 n (fun i => (ha i).eq_gt_eq_gt2 Sum.inl) (fun i => (hb i).eq_gt_eq_gt2 Sum.inl)
    (Unary.aux45 (.inr ())) (Unary.const 1))).elim (fun x _ => Comp.indic (encode (a' x) < encode (b' x))) fun x u => ?_).mono
    (by simp; omega) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, true_iff, funext_iff, Unique.forall_iff]
  have k : (u () = 1 ↔ encode (a' x) < encode (b' x)) ↔ u () = Comp.indic (encode (a' x) < encode (b' x)) :=
    ⟨fun h => by rw [← h, Comp.indic_eq_one_prj], fun h => by rw [h]; simp [Comp.indic]⟩
  rw [← k]
  refine and_congr_right fun h => ?_
  have := encode_lt_pow_prj (a' x); have := encode_lt_pow_prj (b' x)
  rw [h]
  show encode (a x) < encode (b x) ∨ encode (a x) = encode (b x) ∧ encode (a' x) < encode (b' x) ↔ _
  rcases lt_trichotomy (encode (a x)) (encode (b x)) with l | l | l
  · have := Nat.mul_le_mul_right (2 ^ n') (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega
  · rw [l]; omega
  · have := Nat.mul_le_mul_right (2 ^ n') (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega

lemma indic_eq_one_eq2 (a : F) : indic (a = 1) = a := Comp.indic_eq_one_prj a
lemma prod_rel_eq_gt_of_iff_exists : fn163 s Φ ↔ ∃ (A α1 : Type) (_ : Fintype A) (_ : Fintype α1) (arg : α1 → fn294 → ι ⊕ A)
    (rel : α1 → finImpSignType), card A ≤ s ∧ card α1 ≤ s ∧
    ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t) := Iff.rfl
lemma aux523 (h : fn163 s Φ) (hs : s ≤ s') : fn163 s' Φ := h.mono hs fun _ => rfl
lemma aux524 (h : fn163 s Φ) (e : ∀ x, Ψ x = Φ x) : fn163 s Ψ := h.mono le_rfl fun x => (e x).symm
lemma eq_gt_eq_gt11 (h : fn163 s Φ) (r : ι → κ) : fn163 s fun x => Φ fun i => x (r i) := h.comp fun _ => Unary.aux45 _
lemma one_eq_gt_indic {f g k : (ι → F) → F} (hf : Unary f) (hg : Unary g) (hk : Unary k) (p : F → F → F → Prop) :
    fn163 1 fun x => indic (p (f x) (g x) (k x)) := fn163.one_one hf hg hk p
lemma card_mul_eq_gt_prod {J : Type} [Fintype J] {Φ : J → (ι → F) → GroupRing} (h : ∀ j, fn163 s (Φ j)) :
    fn163 (Fintype.card J * s) fun x => ∏ j, Φ j x := aux523 (fn163.sum_eq_gt_prod h) (by simp)
lemma add_eq_gt_indic {p q : (ι → F) → Prop} (h : fn163 s fun x => indic (p x)) (h' : fn163 s' fun x => indic (q x)) :
    fn163 (s + s') fun x => indic (p x ∧ q x) := fn163.eq_gt_and h h'
lemma card_mul_eq_gt {J : Type} [Fintype J] {p : J → (ι → F) → Prop} (h : ∀ j, fn163 s fun x => indic (p j x)) :
    fn163 (Fintype.card J * s) fun x => indic (∀ j, p j x) := fn163.all h
lemma elim_of_card_add {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → GroupRing} (h : fn163 s Φ) :
    fn163 (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := h.aux16
lemma card_add_eq_gt {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : fn163 s fun x => indic (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) : fn163 (Fintype.card B + s) fun x => indic (q x) :=
  fn163.elim h f e

lemma Struct69.use [Fintype κ] {g : (ι → F) → κ → F} (h : Struct69 s g) {Φ : (ι ⊕ κ → F) → GroupRing} (h' : fn163 s' Φ) :
    fn163 (Fintype.card κ + (s + s')) fun x => Φ (Sum.elim x (g x)) :=
  aux524 (elim_of_card_add ((fn163.lift h).mul h')) fun x => (sum_indic_eq_mul_eq2 (g x) fun b => Φ (Sum.elim x b)).symm

def fn262 {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
def fn48 {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i : ℕ) : V :=
  if h : ∃ j, S j ∧ fn262 S j = i then v h.choose else 0
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma lt_abs (h : S j) : fn262 S j < #{j | S j} :=
  card_lt_card ⟨fun i hi => by simp at hi ⊢; exact hi.1, fun hh => by simpa [h] using @hh j⟩
lemma aux54 (h : S i) (h' : S j) (e : fn262 S i = fn262 S j) : i = j := by
  have k : ∀ i j, S i → Fintype.equivFin J i < Fintype.equivFin J j → fn262 S i < fn262 S j := fun i j h l =>
    card_lt_card ⟨fun a ha => by simp at ha ⊢; exact ⟨ha.1, ha.2.trans l⟩,
      fun hh => by simpa [h, l] using @hh i⟩
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with l | l | l
  exacts [absurd e (k _ _ h l).ne, (Equiv.injective _) l, absurd e (k _ _ h' l).ne']
lemma and_eq4 {n : ℕ} (h : n < #{j | S j}) : ∃ j, S j ∧ fn262 S j = n := by
  have := surj_on_of_inj_on_of_card_le (s := {j | S j}) (t := range #{j | S j}) (fun j _ => fn262 S j)
    (fun a ha => mem_range.2 (lt_abs (by simpa using ha)))
    (fun a b ha hb => aux54 (by simpa using ha) (by simpa using hb)) (by simp) n (mem_range.2 h)
  simpa [eq_comm] using this
lemma eq594 (h : S j) : fn48 S v (fn262 S j) = v j := by
  have : ∃ i, S i ∧ fn262 S i = fn262 S j := ⟨j, h, rfl⟩
  rw [fn48, dif_pos this, aux54 this.choose_spec.1 h this.choose_spec.2]
lemma eq_zero117 {n : ℕ} (h : #{j | S j} ≤ n) : fn48 S v n = 0 :=
  dif_neg fun ⟨_, a, b⟩ => by have := lt_abs a; omega
end

end
end CoreLib.Counting
