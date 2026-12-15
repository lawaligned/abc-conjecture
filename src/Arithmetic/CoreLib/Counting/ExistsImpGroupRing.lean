module

public import Arithmetic.CoreLib.Counting.ExistsAndEqSomeIff
public import Arithmetic.CoreLib.Counting.FintypeZeroFinFintype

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

def ExistsImpGroupRing {ι κ : Type} (abbrevDivNotEq : (ι → F) → Prop) (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  ∃ Φ : (ι ⊕ κ → F) → GroupRing, DefStructImp s Φ ∧ ∀ x, abbrevDivNotEq x → ∀ b, Φ (Sum.elim x b) = indic (b = g x)

variable {ι κ μ : Type} {abbrevDivNotEq : (ι → F) → Prop} {s s' : ℕ} {a : (ι → F) → κ → F} {g : (ι → F) → μ → F}

lemma Struct69.on (h : Struct69 s a) : ExistsImpGroupRing abbrevDivNotEq s a := ⟨_, h, fun _ _ _ => rfl⟩

lemma ExistsImpGroupRing.le {a' : (ι → F) → κ → F} (h : ExistsImpGroupRing abbrevDivNotEq s a) (hs : s ≤ s') (e : ∀ x, abbrevDivNotEq x → a' x = a x) :
    ExistsImpGroupRing abbrevDivNotEq s' a' := by
  obtain ⟨Φ, h1, h2⟩ := h
  exact ⟨Φ, aux523 h1 hs, fun x hx b => by rw [h2 x hx, e x hx]⟩

lemma ExistsImpGroupRing.ext (h : ExistsImpGroupRing abbrevDivNotEq s a) {Ψ : (κ ⊕ μ → F) → GroupRing} (h' : DefStructImp s' Ψ)
    (e : ∀ x, abbrevDivNotEq x → ∀ b, Ψ (Sum.elim (a x) b) = indic (b = g x)) :
    ExistsImpGroupRing abbrevDivNotEq (s + s') fun x => Sum.elim (a x) (g x) := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, (eq_gt_eq_gt11 h1 (Sum.map id .inl)).mul (eq_gt_eq_gt11 h' .inr), fun x hx b => ?_⟩
  have e1 : (fun i => Sum.elim x b (Sum.map id Sum.inl i)) = Sum.elim x fun k => b (.inl k) := by
    funext i; cases i <;> rfl
  have e2 : (fun i => Sum.elim x b (Sum.inr i)) = Sum.elim (fun k => b (.inl k)) fun k => b (.inr k) := by
    funext i; cases i <;> rfl
  rw [e1, e2, h2 x hx]
  by_cases q : (fun k => b (.inl k)) = a x
  · rw [q, e x hx, indic_eq_one rfl, one_mul]
    exact indic_eq_indic (by simp [funext_iff, ← q])
  · rw [indic_eq_zero q, zero_mul, indic_eq_zero fun o => q (by rw [o]; rfl)]

lemma ExistsImpGroupRing.existsImp_abbrevDiv_add_eq (h : ExistsImpGroupRing abbrevDivNotEq s a) {f : (κ → F) → μ → F} (h' : Struct69 s' f) (e : ∀ x, abbrevDivNotEq x → g x = f (a x)) :
    ExistsImpGroupRing abbrevDivNotEq (s + s') fun x => Sum.elim (a x) (g x) :=
  h.ext h' fun x hx b => by rw [e x hx]; rfl

lemma ExistsImpGroupRing.proj [Fintype κ] [Fintype μ] (h : ExistsImpGroupRing abbrevDivNotEq s a) (r : μ → κ) :
    ExistsImpGroupRing abbrevDivNotEq (card κ + (s + card μ)) fun x k => a x (r k) := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, elim_of_card_add ((eq_gt_eq_gt11 h1 (Sum.map .inl id)).mul (card_eq_gt_indic_eq (f := fun x k => x (.inl (.inr k)))
    (g := fun x k => x (.inr (r k))) (fun _ => .aux45 _) fun _ => .aux45 _)), fun x hx b => ?_⟩
  have e1 : ∀ u : κ → F, (fun i => Sum.elim (Sum.elim x b) u (Sum.map Sum.inl id i)) = Sum.elim x u := fun u => by
    funext i; cases i <;> rfl
  simp only [e1, h2 x hx, sum_indic_eq_mul_eq2, Sum.elim_inl, Sum.elim_inr]

lemma ExistsImpGroupRing.mul_mul_add2 {Q D K V Z : Type} [Fintype Q] [Fintype D] [Fintype K] [Fintype V] {N q σ : ℕ} (h : ExistsImpGroupRing abbrevDivNotEq s a)
    (f3 : (κ → F) → Q → K → F) (f4 : (κ → F) → D → K → F) (one14 : (κ → F) → D → V → F)
    (lq : ∀ j k, Unary (f3 · j k)) (ld : ∀ j k, Unary (f4 · j k)) (lv : ∀ j k, Unary (one14 · j k))
    {key : Z → K → F} (h6 : key.Injective) (val : (ι → F) → Z → V → F) (f5 : (ι → F) → Q → Z)
    (h8 : (ι → F) → D → Z) (e1 : ∀ x, abbrevDivNotEq x → ∀ j, f3 (a x) j = key (f5 x j))
    (e2 : ∀ x, abbrevDivNotEq x → ∀ j, f4 (a x) j = key (h8 x j) ∧ one14 (a x) j = val x (h8 x j))
    (h9 : ∀ x, abbrevDivNotEq x → ∀ j, ∃ d, h8 x d = f5 x j) (h1 : card Q + card D ≤ N) (h2 : N ≤ 2 ^ σ)
    (h3 : card K + card V + 1 ≤ q) (h4 : σ + 1 ≤ q) (h5 : 1000 ≤ q) :
    ExistsImpGroupRing abbrevDivNotEq (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Q × V => val x (f5 x p.1) p.2 := by
  refine h.ext (aux523 (fintypeTag2 (κ ⊕ Q × V) (Q ⊕ D) K V σ
    (fun y => Sum.elim (f3 fun i => y (.inl i)) (f4 fun i => y (.inl i)))
    (fun y => Sum.elim (fun j k => y (.inr (j, k))) (one14 fun i => y (.inl i))) (by simpa using h1.trans h2)
    (by rintro (j | j) k; exacts [(lq j k).eq_gt_eq_gt2 _, (ld j k).eq_gt_eq_gt2 _])
    (by rintro (j | j) k; exacts [.aux45 _, (lv j k).eq_gt_eq_gt2 _])) ?_) fun x hx b => indic_eq_indic ?_
  · calc _ ≤ q * N * q * q ^ 2 := by rw [Fintype.card_sum]; gcongr
      _ = _ := by ring
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall, e1 x hx, (e2 x hx _).1, (e2 x hx _).2, h6.eq_iff]
  constructor
  · intro H
    funext ⟨j, k⟩
    obtain ⟨d, hd⟩ := h9 x hx j
    simpa [hd] using congrFun ((H.1 j).2 d hd.symm) k
  · rintro rfl
    exact ⟨fun j => ⟨fun j' o => by simp [o], fun d o => by simp [o]⟩,
      fun d => ⟨fun j o => by simp [o], fun d' o => by simp [o]⟩⟩

lemma ExistsImpGroupRing.sub_sumLog [Fintype μ] (h : ExistsImpGroupRing abbrevDivNotEq s g) (hG : Struct69 s' fun x (_ : Unit) => indic (abbrevDivNotEq x)) :
    Struct69 (1 + (s' + (10 * s + 10 * card μ))) fun x k => indic (abbrevDivNotEq x) * g x k := by
  obtain ⟨Φ, h1, h2⟩ := h
  have z : DefStructImp (card μ) fun y : (ι ⊕ μ) ⊕ Unit → F => indic ((fun k => y (.inl (.inr k))) = 0) :=
    card_eq_gt_indic_eq (fun _ => .aux45 _) fun _ => .const _
  refine aux524 (aux523 (Struct69.use (hG.eq_gt_eq_gt2 (R := ι ⊕ μ) .inl)
    (mul_add_mul_eq_gt_eq_one (.aux45 (.inr ())) (eq_gt_eq_gt11 h1 .inl) z)) (by simp)) fun y => ?_
  have e : (fun i => y i) = Sum.elim (fun i => y (.inl i)) fun k => y (.inr k) := by funext i; cases i <;> rfl
  simp only [Sum.elim_inl, Sum.elim_inr, indic_eq_one_iff]
  by_cases q : abbrevDivNotEq fun i => y (.inl i)
  · rw [ite_eq_left q, e, h2 _ q]; simp [q]
  · rw [ite_eq_right q]; simp [q, Pi.zero_def]

lemma Struct69.struct_mul_card_add {J : Type} [Fintype J] {w : ℕ} (n : ℕ) {act : (ι → F) → J → F} (ha : ∀ j, Unary (act · j))
    (tendstoAtTop : card J < 2 ^ w) : Struct69 (20 * (card J + 1) * (w + 1)) fun x (_ : Unit) => indic (wt (act x) ≤ n) := by
  have v : ∀ t, Unary fun x : (ι ⊕ Unit) ⊕ Fin (card J + 1) × Fin w → F => x (.inr t) := fun t => Unary.aux45 _
  have hc : ∀ (p : J → Prop) t, encode (invFunEncodeLemma_prj w (fn82 p t)) = fn82 p t := fun p t => encode_invFun_eq_prj ((card_le_univ _).trans_lt tendstoAtTop)
  have hn : encode (invFunEncodeLemma_prj w (min n (card J))) = min n (card J) := encode_invFun_eq_prj ((min_le_right ..).trans_lt tendstoAtTop)
  have hw : ∀ x, wt (act x) ≤ n ↔ fn82 (act x · = 1) (card J) ≤ min n (card J) := fun x => by
    rw [card_eq_abs, le_min_iff, and_iff_left (card_le_univ _), wt]; congr!
  refine aux523 (card_add_eq_gt (add_eq_gt_indic (card_add_one_mul (fun j => (ha j).eq_gt_eq_gt2 fun i => .inl (.inl i)) fun t k => v (t, k))
    (Counting.NS181.mul_add_one_eq4 w (fun k => v (.last _, k)) (fun k => Unary.const (invFunEncodeLemma_prj w (min n (card J)) k))
      (Unary.const 1) (Unary.aux45 (.inl (.inr ()))))) (fun x p => invFunEncodeLemma_prj w (fn82 (act (fun i => x (.inl i)) · = 1) p.1) p.2)
    fun x b => ?_) (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, and_true, hn, ← le_iff_lt_or_eq, hw, funext_iff (α := Unit),
    Unique.forall_iff, eq_indic_iff_eq]
  refine ⟨fun h => ⟨funext fun p => congrFun (injective_encode_eq_prj ((h.1 p.1).trans (hc _ _).symm)) p.2,
    by rw [h.2, h.1]; rfl⟩, ?_⟩
  rintro ⟨rfl, h⟩
  exact ⟨fun t => hc _ t, by rw [h]; exact iff_of_eq (congrArg (· ≤ _) (hc _ _).symm)⟩

lemma Struct69.add_one [Fintype ι] {R : Type} [Fintype R] (e : R ↪ ι) {fn225 : R → Option (ℕ × Bool)} {i₀ k w : ℕ} (σ : ℕ)
    (hl : ∀ r j, fn225 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hw : card ι + 2 * k < 2 ^ w) :
    Struct69 (50 * (card ι + 2 * k + 1) * (w + 1)) fun x (_ : Unit) =>
      indic ((∀ p, (¬ ∃ r, e r = p) → x p = 0) ∧ NSAux.And3 σ fn225 fun r => x (e r)) := by
  have hR := Fintype.card_le_of_embedding e
  let h6 := fun j : Fin k × Bool => {r // fn225 r = some (i₀ + j.1, j.2)}
  have hF : ∑ j, card (h6 j) ≤ card R := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
    rintro ⟨⟨j, b⟩, r, h⟩ ⟨⟨j', b'⟩, r', h'⟩ (rfl : r = r')
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans h'))
    obtain rfl : j = j' := Fin.ext (Nat.add_left_cancel h1)
    rfl
  have h1 : Struct69 (∑ j, 20 * (card (h6 j) + 1) * (w + 1)) fun (x : ι → F) (j : Fin k × Bool) =>
      indic (wt (fun r : h6 j => x (e r)) ≤ σ) :=
    aux524 (fn163.sum_eq_gt_prod fun j => eq_gt_eq_gt11 (Struct69.struct_mul_card_add (w := w) σ (act := fun x (r : h6 j) => x (e r)) (fun _ => .aux45 _)
      (by have := Fintype.card_subtype_le fun r => fn225 r = some (i₀ + j.1, j.2); simp only [h6]; omega))
      (Sum.map id fun _ => j)) fun x => by simp [prod_indic_eq_indic, funext_iff]
  have h2 := Struct69.struct_mul_card_add (ι := ι ⊕ Fin k × Bool) (w := w) 0 (J := ι ⊕ Fin k × Bool)
    (act := fun y => Sum.elim (fun p => if ∃ r, e r = p then 0 else y (.inl p)) fun j => y (.inr j) + 1)
    (by rintro (p | j); exacts [(Unary.aux45 _).map fun a => if ∃ r, e r = p then 0 else a, (Unary.aux45 _).map (· + 1)])
    (by simp; omega)
  refine aux524 (aux523 (Struct69.use (h1.eq_gt_eq_gt2 (R := ι ⊕ Unit) .inl)
    (eq_gt_eq_gt11 h2 (Sum.elim (Sum.map .inl id) fun u => .inl (.inr u)))) ?_) fun y => indic_eq_indic ?_
  · rw [← sum_mul, ← mul_sum, sum_add_distrib]
    have := Nat.mul_le_mul_right (w + 1) (hF.trans hR)
    simp only [sum_const, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      smul_eq_mul]
    nlinarith [Nat.zero_le (k * w), Nat.zero_le (card ι * w)]
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, id]
  refine iff_of_eq (congrArg _ (funext fun _ => indic_eq_indic ?_))
  obtain ⟨x, hx⟩ : ∃ x : ι → F, ∀ i, y (.inl i) = x i := ⟨_, fun _ => rfl⟩
  simp only [hx]
  have c : ∀ j : Fin k × Bool, wt (fun r : h6 j => x (e r)) = abs3 fn225 (fun r => x (e r)) (i₀ + j.1, j.2) := fun j => by
    unfold wt abs3
    refine card_bij (fun r _ => r.1) (fun r h => by simpa [r.2] using h) (fun _ _ _ _ => Subtype.ext) fun r h => ?_
    have h := (mem_filter.1 h).2
    exact ⟨⟨r, h.1⟩, by simpa using h.2, rfl⟩
  have mulPowLe2 : ∀ a : F, ¬ a = 1 ↔ a = 0 := by decide
  have mulPow2 : ∀ p : Prop, (indic p : F) + 1 = 0 ↔ p := fun p => by by_cases p <;> simp [*]; decide
  simp only [c]
  simp only [wt, Nat.le_zero, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, mulPowLe2, mulPow2, ite_eq_left_iff]
  refine and_congr Iff.rfl ⟨fun h j => h _, fun h j => ?_⟩
  by_cases q : i₀ ≤ j.1 ∧ j.1 < i₀ + k
  · simpa [Nat.add_sub_cancel' q.1] using h (⟨j.1 - i₀, by omega⟩, j.2)
  · rw [abs3, filter_eq_empty_iff.2 fun r _ o => q (hl r j o.1)]; simp

end
end CoreLib.Counting
