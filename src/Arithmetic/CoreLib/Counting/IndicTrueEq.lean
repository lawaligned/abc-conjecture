module

public import Arithmetic.CoreLib.Counting.InlTrueEqOneAnd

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
variable [Val]
variable {ι κ J finAbbrevEq Kv : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype finAbbrevEq] [Fintype Kv] {s s' : ℕ}
def oneOne (u f : F) : GroupRing := if u = 1 then indic (f = 1) else if f = 1 then -1 else 1
lemma mul_indic_add_mul {α : Type} {P : α → Prop} {f : α → α} {W : α → GroupRing} (e : ∀ a, f (f a) = a) (h : ∀ a, P a → P (f a))
    (w : ∀ a, P a → W (f a) = -W a) (a) : W a * indic (P a) + W (f a) * indic (P (f a)) = 0 := by
  rw [propext (⟨fun o => e a ▸ h _ o, h a⟩ : P (f a) ↔ P a)]
  by_cases q : P a <;> simp [q, w]
lemma sum_mul_indic_eq {A : Type} [Fintype A] {p : A → Prop} {q : Prop} {W : A → GroupRing} (a : A) (w : W a = 1)
    (h : ∀ b, p b ↔ b = a ∧ q) : ∑ b, W b * indic (p b) = indic q := by
  simp only [h, ← indic_mul_indic_eq_indic_and, mul_left_comm (W _), sum_indic_eq_mul_eq2, w, one_mul]
lemma eqGt_eq_sum_elim {k : ℕ} (tendstoAtTop : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → GroupRing)
    (r : J × ((Unit ⊕ finAbbrevEq) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A), card A ≤ card J * (card Kv + 2 * k + 2) ∧
    fn163 (card J * (card Kv + 2 * k + 3)) L ∧ (∀ x, ExistsSignTypeEq (L x)) ∧ ∀ x : J × ((Bool ⊕ finAbbrevEq) ⊕ Kv) → F,
      eqGt12 x = ∑ a, L (Sum.elim x a) * Deduction fun i => Sum.elim x a (r i) := by
  obtain ⟨e, e0⟩ : ∃ e : J ↪ (Fin (k + 1) → F), ∀ j, e j 0 = 0 := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := Fin k → F) (by simpa using tendstoAtTop)
    exact ⟨⟨fun j => Fin.cons 0 (e j), (Fin.cons_right_injective _).comp e.injective⟩, fun _ => rfl⟩
  refine ⟨J × (Kv ⊕ Bool × Fin (k + 1)), inferInstance, _, fun y => y.2.elim (fun t => .inl (y.1, .inl (t.map (fun _ => true) id)))
    fun t => .inr (y.1, t), by simp [mul_add, add_assoc], aux523 (fn163.mul (card_mul_eq_gt_prod fun j => fn163.val (.aux45 (.inr (j, .inr (false, 0))))
      (.aux45 (.inr (j, .inr (true, 0)))) (.aux45 (.inr (j, .inr (true, 0)))) fun u v _ => oneOne 0 (u + v)) (card_mul_eq_gt fun j => add_eq_gt_indic (card_mul_eq_gt fun t => one_eq_gt_indic (.aux45 (.inr (j, .inl t)))
      (.aux45 (.inl (j, .inl (.inl true)))) (.aux45 (.inl (j, .inr t))) fun u a v => u = a * v) (card_mul_eq_gt fun t : Bool × _ =>
      one_eq_gt_indic (.aux45 (.inr (j, .inr t))) (.aux45 (.inl (j, .inl (.inl true)))) (.aux45 (.inl (j, .inl (.inl false)))) fun u a r =>
      (a = 0 → u = 0) ∧ (a = 1 → decide (r = 1) = t.1 → u = e j t.2)))) (by simp; linarith),
    fun _ => (ExistsSignTypeEq.aux5 fun _ => by unfold oneOne; tac_intros).mul (ExistsSignTypeEq.indic _), fun x => ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, Deduction, mul_assoc, indic_mul_indic_eq_indic_and, eqGt12, Sum.forall, Sum.map_inl, Sum.map_inr, id, forall_const, Prod.forall]
  generalize hc : (fun j k => x (j, .inl k)) = c
  simp only [congrFun₂ hc]
  have OneLtOne : ∀ i j, decide (c i (.inl false) = 1) = decide (c j (.inl false) = 1) ↔ c i (.inl false) = c j (.inl false) :=
    fun i j => by generalize c i _ = p, c j _ = q; revert p q; decide
  have ac := fun j => eq_zero_or_eq_one (c j (.inl true))
  by_cases q : ∀ i, c i (.inl true) = 1 → ∃ j, InlTrueEqOneAnd c i j ∧ c i (.inl false) ≠ c j (.inl false)
  · choose! μ hμ using q
    refine (sum_mul_indic_eq (fun y => c y.1 (.inl true) * y.2.elim (fun t => x (y.1, .inr t)) fun t =>
      e (if decide (c y.1 (.inl false) = 1) = t.1 then y.1 else μ y.1) t.2) (by simp [e0, oneOne]) fun a => ⟨?_, ?_⟩).symm
    · rintro ⟨h1, h2⟩
      have m := fun i j (m : InlTrueEqOneAnd c i j) => h2 i j ⟨m.1.trans m.2.1.symm, m.2.2⟩
      have u : ∀ i j, InlTrueEqOneAnd c i j → c i (.inl false) = c j (.inl false) → i = j := fun i j o r => e.injective (funext fun t =>
        (((h1 i).2 _ t).2 o.1 rfl).symm.trans (((m i j o).2 _ t).trans (((h1 j).2 _ t).2 o.2.1 (by rw [r]))))
      refine ⟨funext ?_, fun i o => ⟨_, (hμ i o).1, (hμ i o).2, fun j p => or_iff_not_imp_left.2 fun n =>
        (u _ _ ⟨(hμ i o).1.2.1, p.2.1, fun t => ((hμ i o).1.2.2 t).symm.trans (p.2.2 t)⟩ ?_).symm⟩, fun i j o t => by
        simpa [(h1 _).1, o.1, o.2.1] using (m i j o).1 t⟩
      · rintro ⟨j, t | ⟨b, t⟩⟩
        · exact (h1 j).1 t
        rcases ac j with o | o
        · simp [o, ((h1 j).2 b t).1 o]
        simp only [o, one_mul, Sum.elim_inr]; split_ifs with r
        · exact ((h1 j).2 b t).2 o r
        · exact ((m _ _ (hμ j o).1).2 b t).trans (((h1 _).2 b t).2 (hμ j o).1.2.1 (by have := mt (OneLtOne _ _).1 (hμ j o).2; grind))
      · have := mt (OneLtOne _ _).1 (hμ i o).2; have := mt (OneLtOne _ _).1 (mt (u i j p) (Ne.symm n))
        exact (OneLtOne _ _).1 (by grind)
    · rintro ⟨rfl, h1, h2⟩
      refine ⟨fun j => ⟨fun _ => rfl, fun b t => ⟨fun o => by simp [o], fun o r => by simp [o, r]⟩⟩, fun i j o => ?_⟩
      rcases ac i with r | r
      · simp [← o.1, r]
      have m : InlTrueEqOneAnd c i j := ⟨r, o.1 ▸ r, o.2⟩
      refine ⟨fun t => by simp [o.1, h2 i j m], fun b t => ?_⟩
      obtain ⟨l, l1, field51, addOneMulAddField⟩ := h1 i r
      rcases addOneMulAddField j m with rfl | rfl
      · rfl
      have a1 := (addOneMulAddField _ (hμ i r).1).resolve_left fun p => (hμ i r).2 (by rw [p])
      have a2 := (addOneMulAddField (μ j) ⟨r, (hμ j m.2.1).1.2.1, fun t => (o.2 t).trans ((hμ j m.2.1).1.2.2 t)⟩).resolve_right
        fun p => (hμ j m.2.1).2 (by rw [p])
      have := mt (OneLtOne _ _).1 field51
      simp only [o.1, a1, a2, Sum.elim_inr]; congr 2; grind
  rw [indic_eq_zero fun o => q fun i r => (o.1 i r).imp fun _ o => ⟨o.1, o.2.1⟩]
  push Not at q
  obtain ⟨i, oneLe7, addLePow⟩ := q
  let δ : J × (Kv ⊕ Bool × Fin (k + 1)) → F := fun y => indic (InlTrueEqOneAnd c i y.1 ∧ y.2 = .inr (!decide (c i (.inl false) = 1), 0))
  have field71 : ∀ a, a + δ + δ = a := fun a => by ext; simp [add_assoc, CharTwo.add_self_eq_zero]
  refine (sum_ninvolution (· + δ) (mul_indic_add_mul field71 ?_ fun a ⟨h1, h2⟩ => ?_) (fun a _ o => by
    simpa [δ, InlTrueEqOneAnd, oneLe7] using congrFun o (i, .inr (!decide (c i (.inl false) = 1), 0))) (fun _ => mem_univ _) field71).symm
  swap
  · have u : ∀ j, InlTrueEqOneAnd c i j ↔ j = i := fun j => ⟨fun o => e.injective (funext fun t => (((h1 j).2 _ t).2 o.2.1
      (by rw [addLePow j o])).symm.trans (((h2 i j ⟨o.1.trans o.2.1.symm, o.2.2⟩).2 _ t).symm.trans (((h1 i).2 _ t).2 o.1 rfl))),
      by rintro rfl; exact ⟨oneLe7, oneLe7, fun _ => rfl⟩⟩
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), ← neg_mul]
    refine congrArg₂ _ ?_ (prod_congr rfl fun j hj => by simp [δ, u, (mem_erase.1 hj).1])
    simp only [Pi.add_apply, δ, u]
    cases decide (c i (.inl false) = 1) <;> rcases eq_zero_or_eq_one (a (i, .inr (false, 0))) with p | p <;>
      rcases eq_zero_or_eq_one (a (i, .inr (true, 0))) with q | q <;> simp [p, q, oneOne, CharTwo.add_self_eq_zero]
  refine fun a ⟨h1, h2⟩ => ⟨fun j => ⟨fun t => by simp [δ, (h1 j).1], fun b t => ⟨fun o => ?_, fun o r => ?_⟩⟩, fun j l o => ?_⟩
  · simp [δ, InlTrueEqOneAnd, o, ((h1 j).2 b t).1 o]
  · rw [Pi.add_apply, ((h1 j).2 b t).2 o r, add_eq_left]
    exact indic_eq_zero fun p => by have := (OneLtOne _ _).2 (addLePow j p.1); grind
  · simp only [Pi.add_apply, δ, InlTrueEqOneAnd, o.1, o.2, (h2 j l o).1, (h2 j l o).2, implies_true, and_self]
lemma eqGt_eq_sum_elim_of_exists_fintype {k : ℕ} (tendstoAtTop : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → GroupRing)
    (r : J × ((Unit ⊕ finAbbrevEq) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A), card A ≤ card J * (card Kv + 2 * k + 2) ∧
    fn163 (card J * (card Kv + 2 * k + 3)) L ∧ ∀ x : J × ((Bool ⊕ finAbbrevEq) ⊕ Kv) → F,
      eqGt12 x = ∑ a, L (Sum.elim x a) * Deduction fun i => Sum.elim x a (r i) :=
  let ⟨A, i, L, r, h1, h2, _, h3⟩ := eqGt_eq_sum_elim tendstoAtTop
  ⟨A, i, L, r, h1, h2, h3⟩

lemma mul_card_mul_card {σ : ℕ} (h : card J ≤ 2 ^ σ) :
    fn163 (1000 * card J * (card finAbbrevEq + card Kv + 1) * (σ + 1) ^ 2) (Deduction (J := J) (finAbbrevEq := finAbbrevEq) (Kv := Kv)) :=
  aux524 (fintypeTag2 _ J finAbbrevEq Kv σ (fun x j k => x (j, .inl k)) (fun x j k => x (j, .inr k)) h (fun _ _ => .aux45 _)
    fun _ _ => .aux45 _) fun x => by simp only [Deduction, funext_iff]
variable {N k τ v b : ℕ}
lemma mul_add_one_pow_eqGt_eq_finAbbrev (tendstoAtTop : card J ≤ N) (hN : N ≤ 2 ^ k) (hb : card finAbbrevEq + card Kv + 2 * k + 4 ≤ b) :
    fn163 (1002 * (N * b * (k + 1) ^ 2)) (eqGt12 (J := J) (finAbbrevEq := finAbbrevEq) (Kv := Kv)) := by
  obtain ⟨A, _, L, ρ, a1, a2, a3⟩ := eqGt_eq_sum_elim_of_exists_fintype (J := J) (finAbbrevEq := finAbbrevEq) (Kv := Kv) (k := k) (by omega)
  have := (card J).zero_le
  have := (Nat.mul_le_mul tendstoAtTop (show card Kv + 2 * k + 3 ≤ b by omega)).trans (Nat.le_mul_of_pos_right _ (pow_pos k.succ_pos 2))
  refine aux524 (aux523 (elim_of_card_add (a2.mul (aux523 (s' := 1000 * N * b * (k + 1) ^ 2) (eq_gt_eq_gt11 (mul_card_mul_card (tendstoAtTop.trans hN)) ρ)
    (by gcongr; simp; omega)))) (by linarith)) a3

def indicTrueEq {n h : ℕ} (f3 : Fin h → Kv) (z : Bool × Fin n × Kv → F) : GroupRing :=
  indic (∀ p i, z (true, p, i) = z (false, Tuple.sort (fun q => encode fun b => z (false, q, f3 b)) p, i))
lemma unary_and_mul_add {n h : ℕ} (f3 : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] : ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → GroupRing)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F), (∀ i, Unary (r · i)) ∧
    fn163 (n * (5 * (h + τ) + 3)) L ∧ (∀ x, ExistsSignTypeEq (L x)) ∧
    ∀ z, indicTrueEq (n := n + 1) f3 z = ∑ a, L (Sum.elim z a) * eqGt12 (r (Sum.elim z a)) := by
  refine ⟨_, fun x y => y.2.elim (Sum.elim (fun b => cond (b || y.1.1) 1 0) fun t => cond y.1.1 (x (.inr (y.1.2, t)))
    (invFunEncodeLemma_prj τ y.1.2 t)) fun i => x (.inl (y.1.1, y.1.2, i)), ?_, aux523 (card_mul_eq_gt fun p : Fin n => fn163.mul_add_eq_gt_indic_encode_mul
    (fun b => .aux45 (.inl (true, p.castSucc, f3 b))) (fun b => .aux45 (.inl (true, p.succ, f3 b)))
    (fun b => .aux45 (.inr (p.castSucc, b))) fun b => .aux45 (.inr (p.succ, b))) (by simp), fun _ => ExistsSignTypeEq.indic _, fun z => ?_⟩
  · rintro ⟨⟨_ | _, p⟩, (_ | _) | _⟩ <;> first | exact .aux45 _ | exact .const _
  have h6 : ∀ p : Fin (n + 1), encode (invFunEncodeLemma_prj τ p) = p := fun p => encode_invFun_eq_prj (p.2.trans_le hn)
  have h8 : ∀ p q : Fin (n + 1), (∀ t, invFunEncodeLemma_prj τ p t = invFunEncodeLemma_prj τ q t) ↔ p = q := fun p q =>
    ⟨fun e => Fin.ext (by rw [← h6, funext e, h6]), fun e _ => e ▸ rfl⟩
  have lex : ∀ (f : Fin (n + 1) → ℕ) (σ : Equiv.Perm (Fin (n + 1))), σ = Tuple.sort f ↔ ∀ p : Fin n,
      f (σ p.castSucc) * 2 ^ τ + σ p.castSucc < f (σ p.succ) * 2 ^ τ + σ p.succ := fun f σ => by
    rw [Tuple.eq_sort_iff', Fin.strictMono_iff_lt_succ]
    refine forall_congr' fun p => Prod.Lex.toLex_lt_toLex.trans ?_
    generalize σ p.castSucc = u, σ p.succ = v
    have := u.2; have := v.2
    rcases lt_trichotomy (f u) (f v) with o | o | o
    · simp [o]; nlinarith
    · simp [o]
    · simp [o.ne', o.not_gt]; nlinarith
  simp only [indicTrueEq, eqGt12, indic_mul_indic_eq_indic_and, Sum.elim_inl, Sum.elim_inr, one8, InlTrueEqOneAnd, Bool.true_or, Bool.false_or, cond_true, true_and,
    forall_const]
  refine (Counting.NS181.sum_indic_eq_indic (fun y => invFunEncodeLemma_prj τ (Tuple.sort (fun q => encode fun b => z (false, q, f3 b)) y.1) y.2) fun a =>
    ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩).symm
  · choose σ s1 s2 using fun p => show ∃ q : Fin (n + 1), (∀ t, a (p, t) = invFunEncodeLemma_prj τ q t) ∧ ∀ p', (∀ t, a (p, t) = a (p', t)) → p' = p from by
      obtain ⟨⟨_ | _, q⟩, oneLe10, zeroAddLePow, oneLe⟩ := h2 (true, p)
      exacts [⟨q, oneLe10, fun p' e => by simpa using oneLe (true, p') e⟩, absurd rfl zeroAddLePow]
    have e := fun p => h3 (true, p) (false, σ p) (s1 p)
    rw [← (lex _ (.ofBijective σ (Finite.injective_iff_bijective.1 fun p q o => s2 q p fun t => by rw [s1, s1, o]))).2
      (by simpa only [s1, e, h6, Equiv.ofBijective_apply] using h1)]
    exact ⟨funext fun y => s1 _ _, e⟩
  · generalize hσ : Tuple.sort (α := ℕ) _ = σ at h1 h2
    subst h1
    refine ⟨by simpa only [h2, h6] using (lex _ σ).1 hσ.symm, ?_, ?_⟩
    · rintro ⟨_ | _, p⟩
      · exact ⟨(true, σ.symm p), by simp, by simp, by rintro ⟨_ | _, q⟩ <;> simp +contextual [h8, eq_comm (a := p), σ.eq_symm_apply]⟩
      · exact ⟨(false, σ p), by simp, by simp, by rintro ⟨_ | _, q⟩ <;> simp +contextual [h8, eq_comm (a := q)]⟩
    · rintro ⟨_ | _, p⟩ ⟨_ | _, q⟩ <;> simp +contextual [h8, h2]
lemma unary_and_mul_add_and_indicTrue_eq {n h : ℕ} (f3 : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] : ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → GroupRing)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F), (∀ i, Unary (r · i)) ∧
    fn163 (n * (5 * (h + τ) + 3)) L ∧ ∀ z, indicTrueEq (n := n + 1) f3 z = ∑ a, L (Sum.elim z a) * eqGt12 (r (Sum.elim z a)) :=
  let ⟨L, r, h1, h2, _, h3⟩ := unary_and_mul_add f3 hn
  ⟨L, r, h1, h2, h3⟩

end
end CoreLib.Counting
