module

public import Arithmetic.CoreLib.Counting.AuxLeCard
public import Arithmetic.CoreLib.Counting.FieldLtCard
public import Arithmetic.CoreLib.Counting.IndicTrueEq

@[expose] public section

namespace CoreLib.Counting.NSLatticeSystem
open Finset NSExistsFinsetLe Classical
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
noncomputable section
attribute [local instance] Val.fn283

variable {J finAbbrevEq Kg : Type} [Fintype J]

def oneInlTrue (d : J → Bool ⊕ finAbbrevEq → F) (π : J → J) (z : J × Bool) : J × Bool :=
  if d z.1 (.inl true) = 1 then (π z.1, z.2) else (z.1, !z.2)
def oneInlTrueEqOne (d : J → Bool ⊕ finAbbrevEq → F) (z : J × Bool) : F :=
  if d z.1 (.inl true) = 1 then d z.1 (.inl false) else cond z.2 1 0
def elimEqGtOneInr (w : ℕ) (d : J → Bool ⊕ finAbbrevEq → F) (z : J × Bool) : finAbbrevEq ⊕ Fin w → F :=
  Sum.elim (fun k => d z.1 (.inr k)) fun i =>
    if d z.1 (.inl true) = 1 then invFunEncodeLemma_prj w (cond z.2 1 0) i else invFunEncodeLemma_prj w (field14 z.1 + 2) i

lemma pred_elimEq_oneInl {w : ℕ} (hw : card J + 2 ≤ 2 ^ w) {d : J → Bool ⊕ finAbbrevEq → F} {π : J → J} (h : EqAndInl d π) :
    Pred34 (elimEqGtOneInr w d) (oneInlTrueEqOne d) (oneInlTrue d π) := by
  have h6 : ∀ a b, a < card J + 2 → b < card J + 2 → ((fun i => invFunEncodeLemma_prj w a i) = (fun i => invFunEncodeLemma_prj w b i) ↔ a = b) :=
    fun a b ha hb => ⟨fun e => by rw [← encode_invFun_eq_prj (ha.trans_le hw), show invFunEncodeLemma_prj w a = invFunEncodeLemma_prj w b from e, encode_invFun_eq_prj (hb.trans_le hw)],
      fun e => by rw [e]⟩
  have small : ∀ b : Bool, cond b 1 0 < 2 := by decide
  rintro ⟨i, a⟩ ⟨j, b⟩
  have := field_lt_card i; have := field_lt_card j; have := small a; have := small b
  simp only [elimEqGtOneInr, oneInlTrueEqOne, oneInlTrue, Sum.elim_eq_iff]
  by_cases hi : d i (.inl true) = 1 <;> by_cases hj : d j (.inl true) = 1 <;>
    simp only [hi, hj, ite_true, ite_false, Prod.mk.injEq] <;> rw [h6 _ _ (by omega) (by omega)]
  · obtain ⟨r, m⟩ := (h i).2.2 hi
    have m := m j
    simp only [InlTrueEqOneAnd, hi, hj, true_and, ← funext_iff] at m
    rw [m]
    refine ⟨fun ⟨⟨e, c⟩, r'⟩ => ⟨e.resolve_left fun q => r' (by rw [q]), ?_⟩, fun ⟨e, c⟩ => ?_⟩
    · revert c; cases a <;> cases b <;> simp
    · exact ⟨⟨.inr e, by rw [c]⟩, e ▸ r⟩
  · exact iff_of_false (fun e => by omega) fun e => hj (((h i).2.2 hi).2 j |>.2 (.inr e.1)).2.1
  · exact iff_of_false (fun e => by omega) fun e => hi (e.1 ▸ hj)
  · rw [add_left_inj, field_imp_injective.eq_iff]
    refine ⟨fun ⟨⟨_, e⟩, c⟩ => ⟨e.symm, ?_⟩, fun ⟨e, c⟩ => ⟨⟨by rw [e], e.symm⟩, ?_⟩⟩
    · revert c; cases a <;> cases b <;> simp
    · subst c; cases a <;> simp

omit [Fintype J] in
lemma pred_fin_eq_gt_succ_eq_gt {X : Type} {w : ℕ} {p : X → Fin (w + 1) → F} {n : X → ℕ} {σ : X → X} (hp : ∀ z, encode (p z) = n z)
    (h : ∀ x y, n x / 2 = n y / 2 ∧ n x % 2 ≠ n y % 2 ↔ y = σ x) :
    Pred34 (fun z (i : Fin w) => p z i.succ) (fun z => p z 0) σ := fun x y => by
  have := ZMod.val_lt (p x 0); have := ZMod.val_lt (p y 0)
  beta_reduce
  rw [← h, ← hp, ← hp, encode_eq_zero_add, encode_eq_zero_add, ← injective_encode_eq_prj.eq_iff, Ne, ← (ZMod.val_injective 2).eq_iff]
  omega

omit [Fintype J] in
lemma mul_le_add_one2 {A C : Finset J} {σ : J × Bool → J × Bool} {s : J × Bool → F} {v : F} (hσ : σ.Injective)
    (hs : ∀ z, s (σ z) = s z + 1) (hC : ∀ j ∈ C, (σ (j, false)).1 ∈ C)
    (h1 : ∀ i ∈ C, ∀ j ∈ C, (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j)
    (hA : ∀ j ∈ A, j ∈ C ∧ s (j, false) = v) : 2 * #A ≤ #C + 1 := by
  have fst : ∀ j, ¬ (σ (j, false)).2 = true → ((σ (j, false)).1, false) = σ (j, false) := fun j h =>
    Prod.ext rfl (Bool.eq_false_iff.2 h).symm
  have a := card_sdiff_add_card_eq_card (show A ⊆ C from fun j h => (hA j h).1)
  have b := card_filter_add_card_filter_not (s := A) fun j => (σ (j, false)).2 = true
  have c : #{j ∈ A | (σ (j, false)).2 = true} ≤ 1 := card_le_one.2 fun i hi j hj =>
    h1 i (hA i (mem_filter.1 hi).1).1 j (hA j (mem_filter.1 hj).1).1 (mem_filter.1 hi).2 (mem_filter.1 hj).2
  have d : #{j ∈ A | ¬ (σ (j, false)).2 = true} ≤ #(C \ A) := by
    refine card_le_card_of_injOn (fun j => (σ (j, false)).1) (fun j hj => ?_) fun i hi j hj e => ?_
    · obtain ⟨h6, h8⟩ := mem_filter.1 hj
      refine mem_sdiff.2 ⟨hC j (hA j h6).1, fun h => ?_⟩
      have := (hA _ h).2
      rw [fst j h8, hs, (hA j h6).2] at this
      simp at this
    · refine congrArg Prod.fst (hσ ?_ : (i, false) = (j, false))
      rw [← fst i (mem_filter.1 hi).2, ← fst j (mem_filter.1 hj).2, show (σ (i, false)).1 = _ from e]
  omega

variable [Fintype finAbbrevEq] [Fintype Kg]

def fn68 (c : J × ((Bool ⊕ finAbbrevEq) ⊕ Kg) → F) (j : J) (i : Fin (card (Bool ⊕ Kg))) : F :=
  c (j, Sum.map .inl id ((Fintype.equivFin _).symm i))
omit [Fintype J] [Fintype finAbbrevEq] in
lemma encode_eq_encode_iff (c : J × ((Bool ⊕ finAbbrevEq) ⊕ Kg) → F) (i j : J) : encode (fn68 c i) = encode (fn68 c j) ↔
    (∀ b, c (i, .inl (.inl b)) = c (j, .inl (.inl b))) ∧ ∀ t, c (i, .inr t) = c (j, .inr t) := by
  rw [injective_encode_eq_prj.eq_iff, funext_iff, (Fintype.equivFin _).surjective.forall]
  simp [fn68]

def condCardZero (z : J × Bool) : ℕ := cond z.2 (card J) 0 + field14 z.1
lemma condCard_bool_imp_injective : (condCardZero : J × Bool → ℕ).Injective := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have := field_lt_card i; have := field_lt_card j
  cases a <;> cases b <;> simp only [condCardZero, cond] at h
  exacts [by rw [field_imp_injective (show field14 i = field14 j by omega)], by omega, by omega, by rw [field_imp_injective (show field14 i = field14 j by omega)]]
lemma condCard_lt_mul_card (z : J × Bool) : condCardZero z < 2 * card J := by
  have := field_lt_card z.1
  unfold condCardZero
  cases z.2 <;> simp only [cond] <;> omega

lemma le_mul_pow_mul_and {n σ : ℕ} (h : n ≤ 2 ^ σ) : 2 * n < 2 ^ (σ + 2) ∧ n + 2 ≤ 2 ^ (σ + 2) := by
  have := Nat.two_pow_pos σ
  rw [pow_add]; omega

lemma latticeSystem_bool_finAbbrev_imp {σ : ℕ} (tendstoAtTop : card J ≤ 2 ^ σ) (π : (J × ((Bool ⊕ finAbbrevEq) ⊕ Kg) → F) → J → J)
    (ν : (J × ((Bool ⊕ finAbbrevEq) ⊕ Kg) → F) → J × Bool → J × Bool)
    (hν : ∀ c x y, aux9 (fun z => encode (fn68 c z.1) * 2 ^ (σ + 2) + condCardZero z) x / 2 =
      aux9 (fun z => encode (fn68 c z.1) * 2 ^ (σ + 2) + condCardZero z) y / 2 ∧
      aux9 (fun z => encode (fn68 c z.1) * 2 ^ (σ + 2) + condCardZero z) x % 2 ≠
      aux9 (fun z => encode (fn68 c z.1) * 2 ^ (σ + 2) + condCardZero z) y % 2 ↔ y = ν c x) :
    LatticeSystem (fun x : J × ((Bool ⊕ finAbbrevEq) ⊕ Kg) ⊕ J → F => EqAndInl (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (5 * 10 ^ 6 * card J * (card finAbbrevEq + card Kg + σ + 1) ^ 3) fun x => (fun j => x (.inr j)) = fun j =>
      fn192 (oneInlTrue (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i))) (ν fun i => x (.inl i)) (j, false) +
        x (.inl (j, .inl (.inl false))) := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨_, eq_gt_one2, fun x _ => by simp [funext_iff]⟩
  let ι := (J × ((Bool ⊕ finAbbrevEq) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2))
  let c := fun (x : ι → F) i => x (.inl (.inl i))
  let d := fun (x : ι → F) j k => x (.inl (.inl (j, .inl k)))
  let u := fun (x : ι → F) z k => x (.inr (z, k))
  have hX : card (J × Bool) < 2 ^ (σ + 2) := by simpa [mul_comm] using (le_mul_pow_mul_and tendstoAtTop).1
  have hd : ∀ z : J × Bool, condCardZero z < 2 ^ (σ + 2) := fun z => (condCard_lt_mul_card z).trans (le_mul_pow_mul_and tendstoAtTop).1
  have f1 : DefStructImp _ fun x => indic (∀ z, u x z (.inl false) = oneInlTrueEqOne (d x) z) := card_mul_eq_gt fun z =>
    one_eq_gt_indic (g := (d · z.1 (.inl true))) (k := (d · z.1 (.inl false))) (.aux45 _) (.aux45 _) (.aux45 _)
      fun o a r => o = if a = 1 then r else cond z.2 1 0
  have f2 := defStruct_mul_card_mul hX condCard_bool_imp_injective hd (k := fun x z => fn68 (c x) z.1) (p := fun x z i => u x z (.inr i))
    (fun _ _ => .aux45 _) fun _ _ => .aux45 _
  have x2 := latticeSystem_eq_gt_pred hX (T := fun x => elimEqGtOneInr (σ + 2) (d x)) (S := fun x z (i : Fin (σ + 1)) => u x z (.inr i.succ))
    (r := fun x z => u x z (.inl false)) (r' := fun x z => u x z (.inr 0)) (o := fun x z => u x z (.inl true))
    (by
      rintro z (k | i)
      exacts [.aux45 _, Unary.map (Φ := (d · z.1 (.inl true))) (.aux45 _) fun a => if a = 1 then _ else _])
    (fun _ _ => .aux45 _) (fun _ => .aux45 _) (fun _ => .aux45 _) (fun _ => .aux45 _)
    (fun x => oneInlTrue (d x) (π (c x))) fun x => ν (c x)
  have h6 : DefStructImp _ fun x : ι → F => indic (∀ j, x (.inl (.inr j)) = u x (j, false) (.inl true) + d x j (.inl false)) :=
    card_mul_eq_gt fun j => one_eq_gt_indic (.aux45 _) (.aux45 _) (.aux45 _) fun o a r => o = a + r
  refine (LatticeSystem.elim ((LatticeSystem.ofData (add_eq_gt_indic f1 f2) fun _ _ => .rfl).eq_gt_and ((x2.mono le_rfl (fun x h => ⟨?_, ?_⟩)
    fun _ _ => .rfl).eq_gt_and (LatticeSystem.ofData h6 fun _ _ => .rfl)))
    (fun x t => t.2.elim (fun b => cond b (fn192 (oneInlTrue (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (ν fun i => x (.inl i)) t.1) (oneInlTrueEqOne (fun j k => x (.inl (j, .inl k))) t.1))
      (invFunEncodeLemma_prj (σ + 2) (aux9 (fun z => encode (fn68 (fun i => x (.inl i)) z.1) * 2 ^ (σ + 2) + condCardZero z) t.1)))
    fun x b h => ?_).mono ?_ (fun _ h => h) fun _ _ => .rfl
  · rw [funext h.2.1]; exact pred_elimEq_oneInl (le_mul_pow_mul_and tendstoAtTop).2 h.1
  · exact pred_fin_eq_gt_succ_eq_gt h.2.2 (hν _)
  swap
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Fintype.card_bool]
    generalize card J = n, card finAbbrevEq = k, card Kg = g
    obtain ⟨β, hβ⟩ : ∃ β, β = k + g + σ + 1 := ⟨_, rfl⟩
    have a1 : 3000 * (n * 2) * (2 + g + 2 * (σ + 2) + 1) * (σ + 2 + 2) ^ 2 ≤
        3000 * (n * 2) * (7 * β) * (4 * β) ^ 2 := by gcongr <;> omega
    have a2 : 20000 * (n * 2) * (k + (σ + 2) + (σ + 1) + (σ + 2) + 1) * (σ + 2 + 2) ^ 2 ≤
        20000 * (n * 2) * (6 * β) * (4 * β) ^ 2 := by gcongr <;> omega
    have a3 : n * (σ + 1) ≤ n * β ^ 3 := Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.le_self_pow three_ne_zero β))
    rw [← hβ]
    nlinarith [Nat.zero_le (n * σ)]
  simp only [c, d, u, Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨funext ?_, funext fun j => by rw [h4, h3]⟩, fun ⟨h1, h2⟩ => ?_⟩
  · rintro ⟨z, (_ | _) | i⟩
    exacts [h1 z, h3 z, congrFun (eq_invFun (h2 z)) i]
  · subst h1
    exact ⟨⟨fun _ => rfl, fun z => encode_invFun_eq_prj ((aux_le_card _ z).trans_lt hX)⟩, fun _ => rfl, congrFun h2⟩

lemma aux26 {σ : ℕ} (tendstoAtTop : card J ≤ 2 ^ σ) : ∃ t : (J × ((Bool ⊕ finAbbrevEq) ⊕ Kg) → F) → J → F,
    Struct69 (10 ^ 8 * card J * (card finAbbrevEq + card Kg + σ + 1) ^ 3) t ∧ ∀ c, one8 (fun j k => c (j, .inl k)) →
      (∀ i j, InlTrueEqOneAnd (fun j k => c (j, .inl k)) i j → t c i = t c j) ∧ ∀ (γ : Kg → F) (ρ v : F),
        2 * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) ∧ t c j = v} ≤
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k} + 1 := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨0, aux524 eq_gt_one2 fun x => by simp [funext_iff], fun c _ => ⟨fun i => isEmptyElim i, by simp⟩⟩
  choose π hπ using fun c : J × ((Bool ⊕ finAbbrevEq) ⊕ Kg) → F => inv2 fun j k => c (j, .inl k)
  choose ν x2 x3 x4 using fun c : J × ((Bool ⊕ finAbbrevEq) ⊕ Kg) → F => eq_of_exists_bool (fun j => encode (fn68 c j)) condCard_bool_imp_injective
    (W := 2 ^ (σ + 2)) (fun z => (condCard_lt_mul_card z).trans (le_mul_pow_mul_and tendstoAtTop).1) fun i j => by
      have := field_lt_card i
      simp only [condCardZero, cond]; omega
  have one14 : DefStructImp _ fun c : J × ((Bool ⊕ finAbbrevEq) ⊕ Kg) → F => indic (one8 fun j k => c (j, .inl k)) :=
    aux524 (eq_gt_eq_gt11 (mul_add_one_pow_eqGt_eq_finAbbrev (Kv := Empty) le_rfl tendstoAtTop le_rfl) fun p => (p.1, p.2.map id Empty.elim)) fun c => by
      simp [eqGt12]
  have eq44 := LatticeSystem.fn20 (g := fun c j => fn192 (oneInlTrue (fun j k => c (j, .inl k)) (π c)) (ν c) (j, false) +
    c (j, .inl (.inl false))) one14 ((latticeSystem_bool_finAbbrev_imp tendstoAtTop π ν x2).mono le_rfl (fun _ h => hπ _ h) fun _ _ => .rfl)
  refine ⟨_, struct67 eq44 ?_, fun c hc => ?_⟩
  · have := Fintype.card_pos (α := J)
    simp only [Fintype.card_empty]
    generalize card J = n, card finAbbrevEq = k, card Kg = g at *
    obtain ⟨β, hβ⟩ : ∃ β, β = k + g + σ + 1 := ⟨_, rfl⟩
    have a1 : n * (k + 0 + 2 * σ + 4) * (σ + 1) ^ 2 ≤ n * (4 * β) * β ^ 2 := by gcongr <;> omega
    have a2 : n * 1 ≤ n * β ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    rw [← hβ]
    nlinarith
  have m1 := pred_elimEq_oneInl (le_mul_pow_mul_and tendstoAtTop).2 (hπ c hc)
  have x5 := pred_fin_eq_gt_succ_eq_gt (w := σ + 1) (fun z => encode_invFun_eq_prj ((aux_le_card _ z).trans_lt
    (by simpa [mul_comm] using (le_mul_pow_mul_and tendstoAtTop).1))) (x2 c)
  have fl := eq_add_one_and m1.eq571 m1.ne12 x5.eq571 x5.ne12
  simp only [ite_eq_left hc]
  refine ⟨fun i j m => ?_, fun γ ρ v => ?_⟩
  · obtain ⟨r, e⟩ := (hπ c hc i).2.2 m.1
    rcases (e j).1 m with rfl | rfl
    · rfl
    have := (fl (i, false)).1
    rw [oneInlTrue, ite_eq_left m.1] at this
    have two : ∀ s a b : F, a ≠ b → s + a = s + 1 + b := by decide
    exact this ▸ two _ _ _ r
  · refine mul_le_add_one2 (v := v - ρ) (Function.Involutive.injective x5.eq571) (fun z => (fl z).2) (fun j h => ?_)
      (fun i a j b => ?_) fun j h => ?_ <;> simp only [mem_filter, mem_univ, true_and] at *
    · have := (encode_eq_encode_iff c _ _).1 (x3 c (j, false))
      simpa only [this.1, this.2] using h
    · refine x4 c i j ((encode_eq_encode_iff c _ _).2 ⟨?_, fun t => (a.2.2 t).trans (b.2.2 t).symm⟩)
      rintro (_ | _)
      exacts [a.2.1.trans b.2.1.symm, a.1.trans b.1.symm]
    · exact ⟨h.1, by rw [← h.2, h.1.2.1, add_sub_cancel_right]⟩

end
end CoreLib.Counting.NSLatticeSystem
