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

def one3 {J P : Type} [Fintype J] (S : J → F) (ν : J → P) (v : J → F) (p : P) : F :=
  ∑ j, indic (S j = 1 ∧ ν j = p) * v j

namespace NSAndImpInj
section
variable {J P P' : Type} [Fintype J] [Fintype P] {S v : J → F} {ν : J → P}

lemma one_eq_zero9 {p : P} (h : ∀ j, S j = 1 → ν j ≠ p) : one3 S ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [indic_eq_zero fun e => h j e.1 e.2, zero_mul]

lemma one_eq_one_eq (h : Set.InjOn ν {j | S j = 1}) {j : J} (hj : S j = 1) : one3 S ν v (ν j) = v j := by
  rw [one3, Fintype.sum_eq_single j fun i hi => by rw [indic_eq_zero fun e => hi (h e.1 hj e.2), zero_mul]]
  simp [hj]

lemma one_eq_one_iff (h : Set.InjOn ν {j | S j = 1}) {p : P} : one3 S ν S p = 1 ↔ ∃ j, S j = 1 ∧ ν j = p := by
  refine ⟨fun e => by_contra fun n => ?_, ?_⟩
  · rw [one_eq_zero9 fun j a b => n ⟨j, a, b⟩] at e
    exact zero_ne_one e
  · rintro ⟨j, hj, rfl⟩
    rw [one_eq_one_eq h hj, hj]

lemma one_eq_one_eq_gt (h : Set.InjOn ν {j | S j = 1}) (ν' : P → P') (p : P') :
    one3 (one3 S ν S) ν' (one3 S ν v) p = one3 S (fun j => ν' (ν j)) v p := by
  have key : ∀ j, ∑ q, indic (one3 S ν S q = 1 ∧ ν' q = p) * (indic (S j = 1 ∧ ν j = q) * v j) =
      indic (S j = 1 ∧ ν' (ν j) = p) * v j := fun j => by
    rw [Fintype.sum_eq_single (ν j) fun q hq => by rw [indic_eq_zero (p := _ ∧ ν j = q) fun e => hq e.2.symm]; simp]
    by_cases hj : S j = 1
    · simp [one_eq_one_eq h hj, hj]
    · simp [hj]
  conv_rhs => rw [one3, ← sum_congr rfl fun j _ => key j, sum_comm]
  exact sum_congr rfl fun q _ => by rw [one3.eq_1 S ν v, mul_sum]

lemma injOn_eq_gt_abs (h : Set.InjOn ν {j | S j = 1}) {ν' : P → P'} (h' : Set.InjOn ν' {p | one3 S ν S p = 1}) :
    Set.InjOn (fun j => ν' (ν j)) {j | S j = 1} := fun i hi j hj e =>
  h hi hj (h' ((one_eq_one_iff h).2 ⟨i, hi, rfl⟩) ((one_eq_one_iff h).2 ⟨j, hj, rfl⟩) e)
end

variable [Val]

def AndImpInjOnAbsEq (s : ℕ) (Kv : Type) {J P : Type} [Fintype J] (And3 : (J → F) → Prop) (ν : (J → F) → J → P) : Prop :=
  (∀ S, And3 S → Set.InjOn (ν S) {j | S j = 1}) ∧
  fn163 s fun x : J ⊕ (J ⊕ P) × Kv → F => indic (And3 (fun j => x (.inl j)) ∧ ∀ p k, x (.inr (.inr p, k)) =
    one3 (fun j => x (.inl j)) (ν fun j => x (.inl j)) (fun j => x (.inr (.inl j, k))) p)

def AndImpInjOn {T : ℕ} (s : ℕ) (Kv : Type) {Q Q' : Type} [Fintype Q] (And3 : (BoolCube T × Q → F) → Prop)
    (ν : (BoolCube T × Q → F) → BoolCube T × Q → BoolCube T × Q') : Prop :=
  (∀ S, And3 S → Set.InjOn (ν S) {p | S p = 1}) ∧
  field30 s fun x : BoolCube T → Q ⊕ (Q ⊕ Q') × Kv → F => indic (And3 (fun p => x p.1 (.inl p.2)) ∧ ∀ g q k,
    x g (.inr (.inr q, k)) = one3 (fun p => x p.1 (.inl p.2)) (ν fun p => x p.1 (.inl p.2))
      (fun p => x p.1 (.inr (.inl p.2, k))) (g, q))

variable {T s s' : ℕ} {Kv Q Q₁ Q₂ : Type} [Fintype Kv] [Fintype Q] [Fintype Q₁]

def shift (ν : (Q → F) → Q → Q₁) (sh : Q₁ → BoolCube T) (S : BoolCube T × Q → F) (p : BoolCube T × Q) : BoolCube T × Q₁ :=
  (p.1 + sh (ν (fun q => S (p.1, q)) p.2), ν (fun q => S (p.1, q)) p.2)

omit [Val] in
lemma one_shift_add_eq (ν : (Q → F) → Q → Q₁) (sh : Q₁ → BoolCube T) (S v : BoolCube T × Q → F) (g : BoolCube T) (p : Q₁) :
    one3 S (shift ν sh S) v (g + sh p, p) =
      one3 (fun q => S (g, q)) (ν fun q => S (g, q)) (fun q => v (g, q)) p := by
  rw [one3, Fintype.sum_prod_type, Fintype.sum_eq_single g fun g' hg => sum_eq_zero fun q _ => ?_]
  · refine sum_congr rfl fun q _ => congrArg (· * _) (indic_eq_indic (and_congr_right fun _ => ?_))
    simp only [shift, Prod.mk.injEq]
    exact ⟨fun e => e.2, fun e => ⟨by rw [e], e⟩⟩
  · rw [indic_eq_zero, zero_mul]
    simp only [shift, Prod.mk.injEq]
    rintro ⟨-, e, rfl⟩
    exact hg (add_right_cancel e)

lemma AndImpInjOnAbsEq.shift {And3 : (Q → F) → Prop} {ν : (Q → F) → Q → Q₁} (h : AndImpInjOnAbsEq s Kv And3 ν) (sh : Q₁ → BoolCube T) :
    AndImpInjOn s Kv (fun S => ∀ g, And3 fun q => S (g, q)) (shift ν sh) := by
  refine ⟨fun S hS p hp p' hp' e => ?_, ?_⟩
  · obtain ⟨g, q⟩ := p
    obtain ⟨g', q'⟩ := p'
    simp only [NSAndImpInj.shift, Prod.mk.injEq] at e
    obtain rfl : g = g' := add_right_cancel (e.2 ▸ e.1)
    exact congrArg _ (h.1 _ (hS g) hp hp' e.2)
  refine field182 (field_eq_gt_prod (eq_gt_eq_gt11 h.2 fun i => (i.elim (fun _ => 0) fun r => r.1.elim (fun _ => 0) sh, i))) le_rfl
    fun x => ?_
  simp only [prod_indic_eq_indic, Sum.elim_inl, Sum.elim_inr, add_zero, forall_and]
  refine indic_eq_indic (and_congr_right fun _ => ⟨fun H g p k => ?_, fun H g p k => ?_⟩)
  · rw [H, one_shift_add_eq]
  · rw [← sub_add_cancel g (sh p), H, one_shift_add_eq]

lemma AndImpInjOn.comp {G : (BoolCube T × Q → F) → Prop} {ν : (BoolCube T × Q → F) → BoolCube T × Q → BoolCube T × Q₁}
    {G' : (BoolCube T × Q₁ → F) → Prop} {ν' : (BoolCube T × Q₁ → F) → BoolCube T × Q₁ → BoolCube T × Q₂}
    (h : AndImpInjOn s (Option Kv) G ν) (h' : AndImpInjOn s' Kv G' ν') :
    AndImpInjOn (card Q₁ * (card Kv + 1) + (s + s')) Kv (fun S => G S ∧ G' (one3 S (ν S) S))
      fun S p => ν' (one3 S (ν S) S) (ν S p) := by
  refine ⟨fun S hS => injOn_eq_gt_abs (h.1 S hS.1) (h'.1 _ hS.2), ?_⟩
  let r₁ : Q ⊕ (Q ⊕ Q₁) × Option Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
    Sum.elim (fun q => .inl (.inl q)) fun r => r.1.elim
      (fun q => r.2.elim (.inl (.inl q)) fun k => .inl (.inr (.inl q, k))) fun p => .inr (p, r.2)
  let r₂ : Q₁ ⊕ (Q₁ ⊕ Q₂) × Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
    Sum.elim (fun p => .inr (p, none)) fun r => r.1.elim
      (fun p => .inr (p, some r.2)) fun p => .inl (.inr (.inr p, r.2))
  refine field182 (eq_gt_elim_of_field_card (field_add_eq_gt (field_eq_gt_eq_gt (f := fun y i => y (r₁ i)) h.2 fun _ => .aux45 _)
    (field_eq_gt_eq_gt (f := fun y i => y (r₂ i)) h'.2 fun _ => .aux45 _))) (by simp) fun x => ?_
  simp only [r₁, r₂, Sum.elim_inl, Sum.elim_inr, indic_mul_indic_eq_indic_and, Option.forall, Option.elim_none, Option.elim_some]
  generalize (fun p : BoolCube T × Q => x p.1 (.inl p.2)) = S
  refine (NS181.sum_indic_eq_indic (fun g b => one3 S (ν S) (b.2.elim S fun k p => x p.1 (.inr (.inl p.2, k))) (g, b.1))
    fun u => ⟨?_, ?_⟩).symm
  · rintro ⟨⟨g₁, m₁⟩, g₂, m₂⟩
    have e : (fun p : BoolCube T × Q₁ => u p.1 (p.2, none)) = one3 S (ν S) S := funext fun p => (m₁ _ _).1
    refine ⟨funext₂ fun g b => ?_, ⟨g₁, e ▸ g₂⟩, fun g q k => ?_⟩
    · rcases b with ⟨p, _ | k⟩
      exacts [(m₁ g p).1, (m₁ g p).2 k]
    · rw [m₂, e, ← one_eq_one_eq_gt (h.1 S g₁)]
      exact congrArg (one3 _ _ · _) (funext fun p => (m₁ _ _).2 k)
  · rintro ⟨rfl, ⟨g₁, g₂⟩, m⟩
    exact ⟨⟨g₁, fun g p => ⟨rfl, fun _ => rfl⟩⟩, g₂, fun g q k => (m g q k).trans (one_eq_one_eq_gt (h.1 S g₁) _ _).symm⟩

lemma AndImpInjOn.mono {G : (BoolCube T × Q → F) → Prop} {ν : (BoolCube T × Q → F) → BoolCube T × Q → BoolCube T × Q₂}
    (h : AndImpInjOn s Kv G ν) (hs : s ≤ s') : AndImpInjOn s' Kv G ν := ⟨h.1, fn186.mono h.2 hs⟩

omit [Val] in
lemma eq_gt_one_shift {D : Type} [Fintype D] {ν : (Q → F) → Q → Q₁} (col : Q₁ → D) (ι : D → BoolCube T) {S : BoolCube T × Q → F}
    (h : Set.InjOn (shift ν (fun p => ι (col p)) S) {p | S p = 1}) (g : BoolCube T) :
    wt (fun p => one3 S (shift ν (fun p => ι (col p)) S) S (g, p)) ≤
      ∑ d, #{q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d} := by
  refine (card_le_card (t := univ.biUnion fun d => image (ν fun q => S (g - ι d, q))
    {q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d}) fun p hp => ?_).trans
    (card_biUnion_le.trans (sum_le_sum fun d _ => card_image_le))
  obtain ⟨⟨g', q⟩, a, e⟩ := (one_eq_one_iff h).1 (mem_filter.1 hp).2
  simp only [shift, Prod.mk.injEq] at e
  obtain rfl : g' = g - ι (col p) := eq_sub_of_add_eq (e.2 ▸ e.1)
  exact mem_biUnion.2 ⟨col p, mem_univ _, mem_image.2 ⟨q, mem_filter.2 ⟨mem_univ _, a, congrArg col e.2⟩, e.2⟩⟩

end NSAndImpInj
end
end CoreLib.Counting
