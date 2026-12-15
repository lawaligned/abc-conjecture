module

public import Arithmetic.CoreLib.Counting.EqOneElim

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

namespace NSEqGtElim2
open NSAux
variable [Val] {ι J J' R finAbbrevEq P W₀ : Type} [Fintype J] [Fintype J'] [Fintype R] {T s w k i₀ σ : ℕ}

lemma sum_eq_gt_indic {s : J → ℕ} {p : J → (ι → F) → Prop} (h : ∀ j, fn163 (s j) fun x => indic (p j x)) :
    fn163 (∑ j, s j) fun x => indic (∀ j, p j x) := aux524 (fn163.sum_eq_gt_prod h) fun _ => (prod_indic_eq_indic _).symm

lemma field_sum_eq_gt {s : J → ℕ} {Θ : J → (BoolCube T → ι → F) → GroupRing} (h : ∀ j, field30 (s j) (Θ j)) :
    field30 (∑ j, s j) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, field30 (∑ j ∈ S, s j) fun x => ∏ j ∈ S, Θ j x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact field182 (fn186.loc (eq_gt_one2 (s := 0))) (by simp) fun _ => by simp
    | insert j S hj ih => exact field182 (fn186.mul (h j) ih) (by simp [hj]) fun _ => prod_insert hj
  exact key univ

lemma mul_card_add_one2 [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, Unary (a · j)) (ho : Unary o) :
    fn163 (5 * card J + 1) fun x => indic (o x = 1 ↔ ∃ j, a x j = 1) := by
  let e := (Fintype.equivFin J).symm
  refine aux524 (Counting.NS181.mul_add_one_eq4 (card J) (a := fun _ => 0) (fun _ => Unary.const _) (fun i => ha (e i)) (Unary.const 0) ho)
    fun x => indic_eq_indic (iff_congr Iff.rfl ?_)
  have z : encode (0 : Fin (card J) → F) = 0 := by simp [encode_eq_sum_mul_prj]
  simp only [zero_ne_one, and_false, or_false, z, pos_iff_ne_zero]
  rw [← z, injective_encode_eq_prj.ne_iff, Function.ne_iff, e.surjective.exists]
  exact exists_congr fun i => by rcases eq_zero_or_eq_one (a x (e i)) with h | h <;> simp [h]

lemma mul_card_add_one4 [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, Unary (a · j)) (ho : Unary o)
    (tendstoAtTop : card J < 2 ^ w) : fn163 (1006 * (card J + w + 1)) fun x => indic (o x = 1 ↔ σ < wt (a x)) := by
  have le : ∀ x, wt (a x) ≤ card J := fun x => card_le_univ _
  refine aux523 (card_add_eq_gt (B := Fin w) (add_eq_gt_indic (mul_card_add_one_eq_gt_indic (fun j => (ha j).eq_gt_eq_gt2 Sum.inl) fun i => Unary.aux45 (.inr i))
    (Counting.NS181.mul_add_one_eq4 w (fun i => Unary.const (invFunEncodeLemma_prj w (min σ (card J)) i)) (fun i => Unary.aux45 (.inr i)) (Unary.const 0)
      (ho.eq_gt_eq_gt2 Sum.inl))) (fun x => invFunEncodeLemma_prj w (wt (a x))) fun x u => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false,
    encode_invFun_eq_prj ((min_le_right σ _).trans_lt tendstoAtTop)]
  have e : encode u = wt (a x) ↔ u = invFunEncodeLemma_prj w (wt (a x)) := ⟨eq_invFun, fun h => h ▸ encode_invFun_eq_prj ((le x).trans_lt tendstoAtTop)⟩
  rw [← e]
  refine and_congr_right fun h => iff_congr Iff.rfl ?_
  have h' : encode u = wt (a x) := h
  have := le x
  change min σ (card J) < encode u ↔ σ < wt (a x)
  omega

def fn155 (i₀ : ℕ) (j : Fin k × Bool) : ℕ × Bool := (i₀ + j.1, j.2)
abbrev Imp2 (fn225 : R → Option (ℕ × Bool)) (j : ℕ × Bool) := {r // fn225 r = some j}

variable {fn225 : R → Option (ℕ × Bool)}
lemma abs_eq_imp_eq (κ : R → F) (j) : abs3 fn225 κ j = wt fun r : Imp2 fn225 j => κ r := by
  rw [abs3, wt]
  exact (card_bij (fun r _ => r.1) (fun r h => by simpa [r.2] using h) (fun _ _ _ _ => Subtype.ext)
    fun r h => by simpa [and_comm] using h).symm
lemma sum_fin_bool_card : ∑ j : Fin k × Bool, card (Imp2 fn225 (fn155 i₀ j)) ≤ card R := by
  rw [← Fintype.card_sigma]
  refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
  rintro ⟨j, r, h⟩ ⟨j', r', h'⟩ (rfl : r = r')
  have e := Option.some.inj (h.symm.trans h')
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain rfl : j = j' := Prod.ext (Fin.ext (Nat.add_left_cancel e1)) e2
  rfl
lemma abs_eq_zero_or (hl : ∀ r j, fn225 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (j : ℕ × Bool) :
    (∀ κ, abs3 fn225 κ j = 0) ∨ ∃ i : Fin k × Bool, fn155 i₀ i = j := by
  by_cases h : ∃ r, fn225 r = some j
  · obtain ⟨r, h⟩ := h
    have := hl r j h
    exact .inr ⟨(⟨j.1 - i₀, by omega⟩, j.2), Prod.ext (by simp only [fn155]; omega) rfl⟩
  · exact .inl fun κ => card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ q => h ⟨r, q.1⟩)
lemma not_and_iff_exists (hl : ∀ r j, fn225 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : R → F) :
    ¬ And3 σ fn225 κ ↔ ∃ i : Fin k × Bool, σ < abs3 fn225 κ (fn155 i₀ i) := by
  simp only [And3, not_forall, not_le]
  refine ⟨fun ⟨j, h⟩ => ?_, fun ⟨i, h⟩ => ⟨_, h⟩⟩
  obtain e | ⟨i, rfl⟩ := abs_eq_zero_or hl j
  exacts [absurd h (by simp [e]), ⟨i, h⟩]
lemma sum_abs_le_iff (hl : ∀ r j, fn225 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : J → R → F) :
    (∀ j, ∑ q, abs3 fn225 (κ q) j ≤ σ) ↔ ∀ i : Fin k × Bool, ∑ q, abs3 fn225 (κ q) (fn155 i₀ i) ≤ σ := by
  refine ⟨fun h i => h _, fun h j => ?_⟩
  obtain e | ⟨i, rfl⟩ := abs_eq_zero_or hl j
  exacts [by simp [e], h i]

lemma eq_gt_not_and {σ₁ N : ℕ} (hl : ∀ r j, fn225 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (h : 2 * k * σ ≤ σ₁ * N)
    {κ : J → R → F} (hκ : ∀ j, ∑ q, abs3 fn225 (κ q) j ≤ σ) : fn50 (fun q => ¬ And3 σ₁ fn225 (κ q)) ≤ N := by
  refine Nat.le_of_mul_le_mul_left (c := σ₁ + 1) ?_ σ₁.succ_pos
  calc (σ₁ + 1) * fn50 (fun q => ¬ And3 σ₁ fn225 (κ q))
      ≤ ∑ q, ∑ i : Fin k × Bool, abs3 fn225 (κ q) (fn155 i₀ i) := by
        rw [fn50, card_filter, mul_sum]
        refine sum_le_sum fun q _ => ?_
        split_ifs with a
        · simp
        · obtain ⟨i, hi⟩ := (not_and_iff_exists hl _).1 a
          exact (mul_one _).le.trans (hi.succ_le.trans
            (single_le_sum (f := fun i => abs3 fn225 (κ q) (fn155 i₀ i)) (fun _ _ => zero_le) (mem_univ i)))
    _ ≤ ∑ i : Fin k × Bool, σ := by rw [sum_comm]; exact sum_le_sum fun i _ => hκ _
    _ ≤ (σ₁ + 1) * N := by simp; nlinarith

lemma mul_card_add_one8 [Nonempty ι] (hl : ∀ r j, fn225 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hR : card R < 2 ^ w)
    {κ : (ι → F) → R → F} {o : (ι → F) → F} (hκ : ∀ r, Unary (κ · r)) (ho : Unary o) :
    fn163 (3000 * (card R + (k + 1) * (w + 1))) fun x => indic (o x = 1 ↔ ¬ And3 σ fn225 (κ x)) := by
  refine aux523 (card_add_eq_gt (B := Fin k × Bool) (add_eq_gt_indic (sum_eq_gt_indic fun i => mul_card_add_one4 (σ := σ)
    (fun r : Imp2 fn225 (fn155 i₀ i) => (hκ r).eq_gt_eq_gt2 Sum.inl) (Unary.aux45 (.inr i)) ((Fintype.card_subtype_le _).trans_lt hR))
    (mul_card_add_one2 (fun i => Unary.aux45 (.inr i)) (ho.eq_gt_eq_gt2 Sum.inl))) (fun x i => indic (σ < abs3 fn225 (κ x) (fn155 i₀ i)))
    fun x u => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← abs_eq_imp_eq, funext_iff, eq_indic_iff_eq, not_and_iff_exists hl]
    exact and_congr_right fun h => by simp only [h]
  · have := sum_fin_bool_card (fn225 := fn225) (k := k) (i₀ := i₀)
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    nlinarith [Nat.zero_le (k * w)]

lemma eq_gt_indic_sum_boolCube_abs_one {Q : Type} [Fintype Q] (hl : ∀ r j, fn225 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k)
    (hQ : card Q * card R ≤ 2 ^ T) {κ : (ι → F) → Q → R → F} (hκ : ∀ q r, Unary (κ · q r)) :
    field30 (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2)) fun x : BoolCube T → ι → F =>
      indic (∀ j, ∑ q : BoolCube T × Q, abs3 fn225 (κ (x q.1) q.2) j ≤ σ) := by
  refine field182 (field_sum_eq_gt fun i : Fin k × Bool => eq_gt_indic_sum_of_field_pow (J := Q × Imp2 fn225 (fn155 i₀ i))
    (fun p => hκ p.1 p.2) σ ?_) ?_ fun x => ?_
  · rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)).trans hQ
  · have := Nat.mul_le_mul_left (card Q) (sum_fin_bool_card (fn225 := fn225) (k := k) (i₀ := i₀))
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    nlinarith
  · rw [prod_indic_eq_indic, sum_abs_le_iff hl]
    simp only [abs_eq_imp_eq, wt, card_filter, Fintype.sum_prod_type]

def eqEq10 (e : finAbbrevEq ≃ Fin w) (n : ℕ) (t : finAbbrevEq) : F := invFunEncodeLemma_prj w n (e t)
lemma eq_eqEq_iff_encode (e : finAbbrevEq ≃ Fin w) {n : ℕ} (h : n < 2 ^ w) (t : finAbbrevEq → F) :
    t = eqEq10 e n ↔ encode (fun i => t (e.symm i)) = n := by
  refine ⟨fun q => by simpa [q, eqEq10] using encode_invFun_eq_prj h, fun q => funext fun i => ?_⟩
  simpa [eqEq10] using congrFun (eq_invFun q) (e i)
lemma injective_eqEq_eq (e : finAbbrevEq ≃ Fin w) {N : ℕ} (h : N ≤ 2 ^ w) : ∀ a < N, ∀ b < N, eqEq10 e a = eqEq10 e b → a = b :=
  fun a ha b hb q => ((eq_eqEq_iff_encode e (ha.trans_le h) _).1 rfl).symm.trans ((eq_eqEq_iff_encode e (hb.trans_le h) _).1 q)

lemma card_mul [Nonempty ι] [Fintype finAbbrevEq] (e : finAbbrevEq ≃ Fin w) (tendstoAtTop : card J < 2 ^ w) (hJ' : card J' ≤ 2 ^ w)
    {c : (ι → F) → J → Bool ⊕ finAbbrevEq → F} {c' : (ι → F) → J' → Bool ⊕ finAbbrevEq → F} (hc : ∀ j t, Unary (c · j t))
    (hc' : ∀ j t, Unary (c' · j t)) :
    fn163 (10 * (card J + card J' + 1) * (w + 1)) fun x => indic (Pred44 (eqEq10 e) (c x) (c' x)) := by
  have lt : ∀ (S : J → Prop) t, fn82 S t < 2 ^ w := fun S t => (card_le_univ _).trans_lt tendstoAtTop
  have v : ∀ t, Unary fun x : ι ⊕ Fin (card J + 1) × Fin w → F => x (.inr t) := fun t => Unary.aux45 _
  refine (card_mul_add_eq (G := Fin (card J + 1)) (v := fun x g => fn82 (c x · (.inl true) = 1) g) (fun x g => lt _ _)
    (p := fun x n => (∀ j, c x j (.inl false) = 0 ∧
        encode (fun i => c x j (.inr (e.symm i))) = n (Fintype.equivFin J j).castSucc) ∧
      ∀ j, (c' x j (.inl false) = 1 ∧ (fun t => c' x j (.inr t)) = eqEq10 e (equivFinLemmaLt j)) ∧
        (c' x j (.inl true) = 1 ↔ equivFinLemmaLt j < n (.last _)))
    (card_add_one_mul (fun j => (hc j _).eq_gt_eq_gt2 Sum.inl) fun t i => v (t, i))
    (aux524 (add_eq_gt_indic
      (card_mul_eq_gt fun j => add_eq_gt_indic (one_eq_gt_indic ((hc j (.inl false)).eq_gt_eq_gt2 Sum.inl) (.const 0) (.const 0) fun a _ _ => a = 0)
        (card_eq_gt_indic_eq (fun i => (hc j (.inr (e.symm i))).eq_gt_eq_gt2 Sum.inl) fun i => v ((Fintype.equivFin J j).castSucc, i)))
      (card_mul_eq_gt fun j => add_eq_gt_indic
        (add_eq_gt_indic (one_eq_gt_indic ((hc' j (.inl false)).eq_gt_eq_gt2 Sum.inl) (.const 0) (.const 0) fun a _ _ => a = 1)
          (card_eq_gt_indic_eq (fun t => (hc' j (.inr t)).eq_gt_eq_gt2 Sum.inl) fun t => .const (eqEq10 e (equivFinLemmaLt j) t)))
        (Counting.NS181.mul_add_one_eq4 w (fun i => .const (invFunEncodeLemma_prj w (equivFinLemmaLt j) i)) (fun i => v (.last _, i)) (.const 0)
          ((hc' j (.inl true)).eq_gt_eq_gt2 Sum.inl)))) fun x => ?_)).mono ?_ fun x => indic_eq_indic ?_
  · simp only [injective_encode_eq_prj.eq_iff, zero_ne_one, and_false, or_false, encode_invFun_eq_prj ((equivFin_lt_card _).trans_le hJ')]
  · simp only [Fintype.card_fin, Fintype.card_congr e]
    nlinarith [Nat.zero_le (card J * w), Nat.zero_le (card J' * w)]
  · have e1 : ∀ (S : J → Prop) j, fn82 S (Fintype.equivFin J j).castSucc = fn262 S j := fun _ _ => rfl
    have e2 : ∀ S : J → Prop, fn82 S (Fin.last (card J)) = fn50 S := card_eq_abs
    have h6 : ∀ (S : J → Prop) j, fn262 S j < 2 ^ w := fun S j => lt S (Fintype.equivFin J j)
    simp only [e1, e2, ← fun S j => eq_eqEq_iff_encode e (h6 S j) fun t => c x j (.inr t)]
    simp only [Pred44, funext_iff, elimEqGtCondIndic, elimEqGt21, Sum.forall, Bool.forall_bool, Sum.elim_inl, Sum.elim_inr, cond, indic_eq_one_eq2,
      and_true, eq_indic_iff_eq]
    exact and_congr Iff.rfl (forall_congr' fun j => by tauto)

variable [Fintype P] [Fintype W₀] {f3 : (P ⊕ W₀ → F) → GroupRing} {a : (ι → F) → F} {p : (ι → F) → P → F}
  {y : (ι → F) → W₀ → F}
lemma mul_card_add_mul [Nonempty ι] (h : DefStructImp s f3) (ha : Unary a) (hp : ∀ i, Unary (p · i)) (hy : ∀ i, Unary (y · i)) :
    fn163 (10 * card W₀ + 10 * s) fun x => eqOneIndic f3 (a x) (p x) (y x) :=
  mul_add_mul_eq_gt_eq_one ha (card_eq_gt_indic_eq hy fun _ => .const 0) ((fn163.lift h).comp (g := fun x => Sum.elim (p x) (y x)) (Sum.rec hp hy))
lemma mul_add_mul_card_add_card_eq [Nonempty ι] (h : DefStructImp s f3) (ha : Unary a) (hp : ∀ i, Unary (p · i)) (hy : ∀ i, Unary (y · i)) :
    fn163 (10 * s + 10 * (card P + card W₀)) fun x => eqOneElim f3 (a x) (p x) (y x) :=
  mul_add_mul_eq_gt_eq_one ha ((fn163.lift h).comp (g := fun x => Sum.elim (p x) (y x)) (Sum.rec hp hy))
    (add_eq_gt_indic (card_eq_gt_indic_eq hp fun _ => .const 0) (card_eq_gt_indic_eq hy fun _ => .const 0))

end NSEqGtElim2
end
end CoreLib.Counting
