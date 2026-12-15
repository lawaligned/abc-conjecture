module

public import Arithmetic.CoreLib.Counting.FintypeZeroIsValidImp

@[expose] public section

namespace CoreLib.Counting.NSAux
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace NSDef4

section Sec112
variable {I : Type} [Fintype I] {w : I → ℕ} {i i' : I} {k k' s : ℕ}

def offPart (w : I → ℕ) (i : I) : ℕ := ∑ i', if Fintype.equivFin I i' < Fintype.equivFin I i then w i' else 0

lemma offPart_add_eq_sum (w : I → ℕ) (i : I) :
    offPart w i + w i = ∑ i', if Fintype.equivFin I i' ≤ Fintype.equivFin I i then w i' else 0 := by
  have : w i = ∑ i', if i' = i then w i' else 0 := by simp
  rw [this, offPart, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : j = i
  · simp [e]
  · have : Fintype.equivFin I j ≠ Fintype.equivFin I i := fun h => e ((Fintype.equivFin I).injective h)
    simp [e, le_iff_lt_or_eq, this]

lemma offPart_add_le_offPart (h : Fintype.equivFin I i < Fintype.equivFin I i') : offPart w i + w i ≤ offPart w i' := by
  rw [offPart_add_eq_sum, offPart]
  refine sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  exacts [le_rfl, absurd (h1.trans_lt h) h2, zero_le, le_rfl]

lemma offPart_add_le_sum (w : I → ℕ) (i : I) : offPart w i + w i ≤ ∑ i, w i := by
  rw [offPart_add_eq_sum]
  refine sum_le_sum fun j _ => ?_
  split_ifs
  exacts [le_rfl, zero_le]

lemma eq570 (hk : k < w i) (hk' : k' < w i') (h : offPart w i + k = offPart w i' + k') : i = i' := by
  rcases lt_trichotomy (Fintype.equivFin I i) (Fintype.equivFin I i') with e | e | e
  · have := offPart_add_le_offPart (w := w) e; omega
  · exact (Fintype.equivFin I).injective e
  · have := offPart_add_le_offPart (w := w) e; omega

lemma lt_and_offPart_add (hs : s < ∑ i, w i) : ∃ i k, k < w i ∧ offPart w i + k = s := by
  let f : (Σ i, Fin (w i)) → Fin (∑ i, w i) := fun a =>
    ⟨offPart w a.1 + a.2, (Nat.add_lt_add_left a.2.2 _).trans_le (offPart_add_le_sum w a.1)⟩
  have hf : f.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h : offPart w i + k = offPart w i' + k' := congrArg Fin.val h
    obtain rfl := eq570 k.2 k'.2 h
    rw [Fin.ext (Nat.add_left_cancel h)]
  obtain ⟨⟨i, k⟩, h⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩).2 ⟨s, hs⟩
  exact ⟨i, k, k.2, congrArg Fin.val h⟩
end Sec112

variable {𝓦 : FintypeZeroPredImpGroupRing} {V P E I S Λ U C : Type} [Fintype V] [Fintype P] [Fintype I] [Fintype S] [Fintype U] [Fintype C]
  {z M N : ℕ} {en : P → Bool → V}

def eq48 (en : P → Bool → V) (sl : S → Fin z) (θ : S → P → 𝓦.W) (v : V) (s : P × Fin z) : 𝓦.W :=
  if ∃ b, en s.1 b = v then Function.extend sl (fun a => θ a s.1) 0 s.2 else 0

lemma eq580 {sl : S → Fin z} (hi : sl.Injective) (θ : S → P → 𝓦.W) {v : V} {p : P} (h : ∃ b, en p b = v)
    (a : S) : eq48 en sl θ v (p, sl a) = θ a p := by
  simp only [eq48, ite_eq_left h, hi.extend_apply]

lemma indic_not_exists_one {sl : S → Fin z} (hi : sl.Injective) (hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M)
    (Φ : (V → P × Fin z → 𝓦.W) → GroupRing) : ∑ θ : S → P → 𝓦.W, Φ (eq48 en sl θ) =
      ∑ y : V → P × Fin z → 𝓦.W, indic (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) * Φ y *
        indic (ImpEq en (fun _ => M) y) := by
  refine Fintype.sum_of_injective (eq48 (𝓦 := 𝓦) en sl) (fun θ θ' h => funext₂ fun a p => ?_) _ _ (fun y hy => ?_)
    fun θ => ?_
  · rw [← eq580 (en := en) hi θ ⟨true, rfl⟩, h, eq580 hi θ' ⟨true, rfl⟩]
  · by_contra h6
    have mulPowLe2 := aux517 (right_ne_zero_of_mul h6)
    have mulPow2 := aux517 (left_ne_zero_of_mul (left_ne_zero_of_mul h6))
    refine hy ⟨fun a p => y (en p true) (p, sl a), funext₂ fun v ⟨p, s⟩ => ?_⟩
    by_cases hQ : (∃ b, en p b = v) ∧ s < M
    · obtain ⟨a, rfl⟩ := (hr s).2 hQ.2
      rw [eq580 hi _ hQ.1]
      obtain ⟨_ | _, rfl⟩ := hQ.1
      exacts [(mulPowLe2 p _ hQ.2).symm, rfl]
    · rw [mulPow2 v (p, s) hQ, eq48]
      split_ifs with h
      · exact Function.extend_apply' _ _ _ fun e => hQ ⟨h, (hr s).1 e⟩
      · rfl
  · rw [indic_eq_one, indic_eq_one, one_mul, mul_one]
    · intro p s hs
      obtain ⟨a, rfl⟩ := (hr s).2 hs
      rw [eq580 hi _ ⟨false, rfl⟩, eq580 hi _ ⟨true, rfl⟩]
    · intro v s hQ
      rw [eq48]
      split_ifs with h
      · exact Function.extend_apply' _ _ _ fun e => hQ ⟨h, (hr _).1 e⟩
      · rfl

variable [hz : Fact (2 ≤ z)]
def eq22 (z : ℕ) [hz : Fact (2 ≤ z)] (n : ℕ) : Fin z := ⟨n % z, Nat.mod_lt _ (by have := hz.out; omega)⟩
lemma eq583 {n : ℕ} (h : n < z) : (eq22 z n : ℕ) = n := Nat.mod_eq_of_lt h

def eqGtMap (eg : V → E → P) {m : ℕ} (A : V → (Λ ⊕ E × Fin m → 𝓦.W) → GroupRing) (on : Prop) (o : ℕ) (v : V)
    (w : Λ ⊕ P × Fin z → 𝓦.W) : GroupRing :=
  if on then A v fun l => w (l.map id fun q => (eg v q.1, eq22 z (o + q.2))) else 1

lemma pred_fin_eqGt (eg : V → E → P) {m : ℕ} {A : V → (Λ ⊕ E × Fin m → 𝓦.W) → GroupRing} (hA : ∀ v, 𝓦.Pred7 _ (A v)) (on : Prop)
    (o : ℕ) (v : V) : 𝓦.Pred7 (Λ ⊕ P × Fin z) (eqGtMap eg A on o v) := by
  unfold eqGtMap
  by_cases h : on
  · simpa only [h, ite_true] using FintypeZeroPredImpGroupRing.comp (hA v) _
  · simpa only [h, ite_false] using 𝓦.fn274 1 (.inr rfl)

lemma predAnd_card_mul_card (eg : V → E → P) (h6 : ∀ v e, ∃ b, en (eg v e) b = v) (on : I → Prop) (m : I → ℕ)
    (A : ∀ i, V → (Λ ⊕ E × Fin (m i) → 𝓦.W) → GroupRing) (hA : ∀ i v, 𝓦.Pred7 _ (A i v)) {wd : I → ℕ}
    (hw : ∀ i, wd i = if on i then m i else 0) (hM : M = ∑ i, wd i) (h8 : M ≤ z) :
    PredAndSum (card V * (card P * M + o097893 on)) en (fun _ => M)
      (fun x => ∏ i, if on i then
        ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) else 1)
      (id : P × Fin z → P × Fin z) (fun v s => (∃ b, en s.1 b = v) ∧ s.2 < M)
      fun v i => eqGtMap eg (A i) (on i) (offPart wd i) v := by
  refine ⟨fun v i => pred_fin_eqGt eg (hA i) _ _ v,
    sum_le_card_nsmul _ _ _ fun v _ => add_le_add ?_ (o097893_le_o097893 fun i hi => ?_), fun x => ?_⟩
  · rw [o097893_eq_sum_o097893_eq_gt]
    refine sum_le_card_nsmul _ _ _ fun p _ => (o097893_le_o097893 fun s h => h.2).trans ?_
    simp [o097893_eq, Fin.card_filter_val_lt]
  · by_contra h
    exact hi (funext fun w => ite_eq_right h)
  let sl : (Σ i : {i // on i}, Fin (m i)) → Fin z := fun a => eq22 z (offPart wd a.1 + a.2)
  have lt : ∀ a : Σ i : {i // on i}, Fin (m i), a.2 < wd a.1 := fun a => by rw [hw, ite_eq_left a.1.2]; exact a.2.2
  have h9 : ∀ a : Σ i : {i // on i}, Fin (m i), offPart wd a.1 + a.2 < M := fun a =>
    (Nat.add_lt_add_left (lt a) _).trans_le (hM ▸ offPart_add_le_sum wd a.1)
  have val : ∀ a, (sl a : ℕ) = offPart wd a.1 + a.2 := fun a => eq583 ((h9 a).trans_le h8)
  have hi : sl.Injective := fun a a' h => by
    have h := congrArg Fin.val h
    rw [val, val] at h
    have e := Subtype.ext (eq570 (lt a) (lt a') h)
    obtain ⟨i, k⟩ := a
    obtain ⟨i', k'⟩ := a'
    obtain rfl : i = i' := e
    rw [show k = k' from Fin.ext (Nat.add_left_cancel h)]
  have hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M := fun s => by
    refine ⟨fun ⟨a, e⟩ => e ▸ val a ▸ h9 a, fun hs => ?_⟩
    obtain ⟨i, k, hk, e⟩ := lt_and_offPart_add (hM ▸ hs)
    have ho : on i := by
      by_contra ho
      simp [hw, ho] at hk
    rw [hw, ite_eq_left ho] at hk
    exact ⟨⟨⟨i, ho⟩, k, hk⟩, Fin.ext ((val _).trans e)⟩
  simp only [prod_mul_distrib, prod_indic_eq_indic, id]
  rw [← indic_not_exists_one hi hr fun y => ∏ v, ∏ i, eqGtMap eg (A i) (on i) (offPart wd i) v (Sum.elim (x v) (y v))]
  have sub : ∀ T : I → GroupRing, (∏ i, if on i then T i else 1) = ∏ i : {i // on i}, T i := fun T => by
    rw [← prod_filter]; exact prod_subtype _ (by simp) T
  have comm : ∀ i, ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) =
      ∑ θ : Fin (m i) → P → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ q.2 (eg v q.1)) := fun i =>
    Fintype.sum_equiv (Equiv.piComm fun _ _ => 𝓦.W) _ _ fun _ => rfl
  simp only [sub, comm, eqGtMap, ← prod_eq_gt_eq]
  refine sum_congr rfl fun θ _ => ?_
  rw [prod_comm]
  refine prod_congr rfl fun v _ => prod_congr rfl fun i _ => congrArg _ (funext ?_)
  rintro (l | ⟨e, k⟩)
  · rfl
  · exact (eq580 hi θ (h6 v e) ⟨i, k⟩).symm

lemma PredAndSum.guard [Nonempty V] {n : P → ℕ} {g : (V → Λ → 𝓦.W) → GroupRing} {cl : P × Fin z → U} {lv : V → U → Prop}
    {op : V → C → (Λ ⊕ U → 𝓦.W) → GroupRing} (h : PredAndSum N en n g cl lv op) (fn136 : I → Prop) :
    PredAndSum (N + card V * o097893 fn136) en n (fun x => indic (∀ i, ¬ fn136 i) * g x) cl lv
      fun v (c : C ⊕ I) => c.elim (op v) fun i _ => indic (¬ fn136 i) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun x => ?_⟩
  · rintro v (c | i)
    · exact h1 v c
    · exact 𝓦.fn274 _ (by by_cases h : fn136 i; exacts [.inl (indic_eq_zero (not_not.2 h)), .inr (indic_eq_one h)])
  · simp only [o097893_eq_o097893_eq_gt_inl_add, ← add_assoc, sum_add_distrib] at h2 ⊢
    refine add_le_add h2 (sum_le_card_nsmul _ _ _ fun v _ => o097893_le_o097893 fun i hi => ?_)
    by_contra h
    exact hi (funext fun _ => indic_eq_one h)
  · simp only [h3, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_assoc, prod_mul_distrib, prod_indic_eq_indic,
      mul_sum, forall_const]
    exact sum_congr rfl fun y _ => by ring

end NSDef4

end
end CoreLib.Counting.NSAux
