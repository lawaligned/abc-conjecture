module

public import Arithmetic.CoreLib.Counting.Lemmas7
public import Arithmetic.CoreLib.Counting.PermAbsMemNotMem

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
noncomputable section
attribute [local instance] Val.fn283

namespace NSEqOneAnd
section
variable {J : Type} (E : J → J → Prop) (g : Equiv.Perm J) (A B : J → F)

def EqOneAndEqOne (a : J) : Prop := A a = 1 ∧ B (g a) = 1 ∧ E a (g a)
def addIndicDef (a : J) : F := A a + indic (EqOneAndEqOne E g A B a)
def addIndicSymm (s : J) : F := B s + indic (EqOneAndEqOne E g A B (g.symm s))
def absEqGtNoneAbs : List (Equiv.Perm J) → (J → F) → (J → F) → J → Option J
  | [], _, _, _ => none
  | g :: logBoolDiv, A, B, a => if EqOneAndEqOne E g A B a then some (g a) else absEqGtNoneAbs logBoolDiv (addIndicDef E g A B) (addIndicSymm E g A B) a

variable {E g A B} {logBoolDiv : List (Equiv.Perm J)} {a a' s : J}

lemma addIndic_eq_one_iff_eq_one_and : addIndicDef E g A B a = 1 ↔ A a = 1 ∧ ¬ EqOneAndEqOne E g A B a := by
  by_cases h : EqOneAndEqOne E g A B a
  · simp [addIndicDef, h, h.1]
  · simp [addIndicDef, h]

lemma addIndic_eq_one_iff : addIndicSymm E g A B s = 1 ↔ B s = 1 ∧ ¬ EqOneAndEqOne E g A B (g.symm s) := by
  by_cases h : EqOneAndEqOne E g A B (g.symm s)
  · have : B s = 1 := by simpa using h.2.1
    simp [addIndicSymm, h, this]
  · simp [addIndicSymm, h]

lemma absEq_logBool_eq_some (h : EqOneAndEqOne E g A B a) : absEqGtNoneAbs E (g :: logBoolDiv) A B a = some (g a) := by simp [absEqGtNoneAbs, h]
lemma absEq_logBool_eq_absEq (h : ¬ EqOneAndEqOne E g A B a) : absEqGtNoneAbs E (g :: logBoolDiv) A B a = absEqGtNoneAbs E logBoolDiv (addIndicDef E g A B) (addIndicSymm E g A B) a := by
  simp [absEqGtNoneAbs, h]

lemma eq_one_and_eq_one_and (h : absEqGtNoneAbs E logBoolDiv A B a = some s) : A a = 1 ∧ B s = 1 ∧ E a s := by
  induction logBoolDiv generalizing A B with
  | nil => exact absurd h nofun
  | cons g logBoolDiv ih =>
    by_cases c : EqOneAndEqOne E g A B a
    · obtain rfl := Option.some.inj ((absEq_logBool_eq_some c).symm.trans h)
      exact c
    · obtain ⟨h1, h2, h3⟩ := ih ((absEq_logBool_eq_absEq c).symm.trans h)
      exact ⟨(addIndic_eq_one_iff_eq_one_and.1 h1).1, (addIndic_eq_one_iff.1 h2).1, h3⟩

lemma absEq_logBool_addIndic_eq (h : EqOneAndEqOne E g A B a) : absEqGtNoneAbs E logBoolDiv (addIndicDef E g A B) (addIndicSymm E g A B) a = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ e => (addIndic_eq_one_iff_eq_one_and.1 (eq_one_and_eq_one_and e).1).2 h

lemma eq590 (h : absEqGtNoneAbs E logBoolDiv A B a = some s) (h' : absEqGtNoneAbs E logBoolDiv A B a' = some s) : a = a' := by
  induction logBoolDiv generalizing A B with
  | nil => exact absurd h nofun
  | cons g logBoolDiv ih =>
    have sumImpFinImpProd : ∀ {a a'}, EqOneAndEqOne E g A B a → ¬ EqOneAndEqOne E g A B a' → absEqGtNoneAbs E (g :: logBoolDiv) A B a = some s →
        absEqGtNoneAbs E (g :: logBoolDiv) A B a' ≠ some s := fun c c' h h' => by
      obtain rfl := Option.some.inj ((absEq_logBool_eq_some c).symm.trans h)
      exact (addIndic_eq_one_iff.1 (eq_one_and_eq_one_and ((absEq_logBool_eq_absEq c').symm.trans h')).2.1).2 (by simpa using c)
    by_cases c : EqOneAndEqOne E g A B a <;> by_cases c' : EqOneAndEqOne E g A B a'
    · rw [absEq_logBool_eq_some c] at h
      rw [absEq_logBool_eq_some c', ← h] at h'
      exact (g.injective (Option.some.inj h')).symm
    · exact absurd h' (sumImpFinImpProd c c' h)
    · exact absurd h (sumImpFinImpProd c' c h')
    · exact ih ((absEq_logBool_eq_absEq c).symm.trans h) ((absEq_logBool_eq_absEq c').symm.trans h')

lemma ne13 (ha : A a = 1) (hs : B s = 1) (e : E a s) (h : absEqGtNoneAbs E logBoolDiv A B a = none)
    (h' : ∀ a', absEqGtNoneAbs E logBoolDiv A B a' ≠ some s) : ∀ g ∈ logBoolDiv, g a ≠ s := by
  induction logBoolDiv generalizing A B with
  | nil => exact nofun
  | cons g logBoolDiv ih =>
    have c : ¬ EqOneAndEqOne E g A B a := fun c => absurd ((absEq_logBool_eq_some c).symm.trans h) nofun
    have c' : ¬ EqOneAndEqOne E g A B (g.symm s) := fun c => h' _ ((absEq_logBool_eq_some c).trans (by simp))
    refine List.forall_mem_cons.2 ⟨fun n => c ⟨ha, n ▸ hs, n ▸ e⟩, ih (addIndic_eq_one_iff_eq_one_and.2 ⟨ha, c⟩)
      (addIndic_eq_one_iff.2 ⟨hs, c'⟩) ((absEq_logBool_eq_absEq c).symm.trans h) fun a' n => h' a' ?_⟩
    exact (absEq_logBool_eq_absEq (addIndic_eq_one_iff_eq_one_and.1 (eq_one_and_eq_one_and n).1).2).trans n

lemma indic_absEq_logBool_ne : (indic (absEqGtNoneAbs E (g :: logBoolDiv) A B a ≠ none) : F) =
    indic (EqOneAndEqOne E g A B a) + indic (absEqGtNoneAbs E logBoolDiv (addIndicDef E g A B) (addIndicSymm E g A B) a ≠ none) := by
  by_cases c : EqOneAndEqOne E g A B a
  · simp [absEq_logBool_eq_some c, absEq_logBool_addIndic_eq c, c]
  · simp [absEq_logBool_eq_absEq c, c]

lemma one_eq_gt_one_absEq_logBool_some [Fintype J] (u : J → F) : one3 (fun _ => 1) (absEqGtNoneAbs E (g :: logBoolDiv) A B) u (some s) =
    indic (EqOneAndEqOne E g A B (g.symm s)) * u (g.symm s) +
      one3 (fun _ => 1) (absEqGtNoneAbs E logBoolDiv (addIndicDef E g A B) (addIndicSymm E g A B)) u (some s) := by
  rw [← sum_indic_eq_mul_eq2 (g.symm s) fun a => indic (EqOneAndEqOne E g A B a) * u a, one3, one3, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases c : EqOneAndEqOne E g A B a
  · simp [absEq_logBool_eq_some c, absEq_logBool_addIndic_eq c, c, Equiv.eq_symm_apply]
  · simp [absEq_logBool_eq_absEq c, c]
end

lemma card_add_card_mul {ι κ : Type} [Fintype κ] {s s' : ℕ} {G : (ι → F) → κ → F} {Φ : (ι ⊕ κ → F) → GroupRing}
    (h : ∀ k, fn163 s fun x : ι ⊕ κ → F => indic (x (.inr k) = G (fun i => x (.inl i)) k)) (h' : fn163 s' Φ) :
    fn163 (card κ + (card κ * s + s')) fun x => Φ (Sum.elim x (G x)) :=
  Struct69.use (aux524 (card_mul_eq_gt h) fun _ => indic_eq_indic funext_iff) h'

lemma mul_add_one_eq2 {h6 : Type} (L : Finset h6) : ∀ {ι : Type} {o a b : (ι → F) → F} {f f' : (ι → F) → h6 → F},
    Unary o → Unary a → Unary b → (∀ t, Unary (f · t)) → (∀ t, Unary (f' · t)) →
    fn163 (129 * #L + 1) fun x => indic (o x = indic (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) := by
  induction L using Finset.induction_on with
  | empty =>
    exact fun ho ha hb _ _ => aux524 (one_eq_gt_indic ho ha hb fun o a b => o = indic (a = 1 ∧ b = 1)) fun x => by simp
  | insert t L ht ih =>
    intro ι o a b f f' ho ha hb hf hf'
    have before := ih (ι := ι ⊕ Unit) (.aux45 (.inr ())) (ha.eq_gt_eq_gt2 .inl) (hb.eq_gt_eq_gt2 .inl) (fun t => (hf t).eq_gt_eq_gt2 .inl)
      fun t => (hf' t).eq_gt_eq_gt2 .inl
    have step := eq_gt_indic (ι := ι ⊕ Unit) (ho.eq_gt_eq_gt2 .inl) (.aux45 (.inr ())) ((hf t).eq_gt_eq_gt2 .inl) ((hf' t).eq_gt_eq_gt2 .inl)
      fun o w c c' => o = w * indic (c = c')
    refine (card_add_card_mul (G := fun x _ => indic (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) (fun _ => before) step).mono
      (by simp [ht]; omega) fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, indic_mul_indic_eq_indic_and, forall_mem_insert]
    exact congrArg (fun p => indic (o x = indic p)) (propext (by tauto))

variable {J h6 Kv : Type} [Fintype J] [Fintype h6] [Fintype Kv]

lemma mul_length_add_one (logBoolDiv : List (Equiv.Perm J)) : ∀ {ι : Type} {A B m : (ι → F) → J → F} {f f' : (ι → F) → J → h6 → F}
    {u o : (ι → F) → J → Kv → F}, (∀ a, Unary (A · a)) → (∀ s, Unary (B · s)) → (∀ a, Unary (m · a)) →
    (∀ a t, Unary (f · a t)) → (∀ s t, Unary (f' · s t)) → (∀ a v, Unary (u · a v)) → (∀ s v, Unary (o · s v)) →
    fn163 ((400 * logBoolDiv.length + 1) * (card J * (card h6 + card Kv + 1))) fun x =>
      indic ((∀ a, m x a = indic (absEqGtNoneAbs (fun a s => ∀ t, f x a t = f' x s t) logBoolDiv (A x) (B x) a ≠ none)) ∧
        ∀ s v, o x s v = one3 (fun _ => 1) (absEqGtNoneAbs (fun a s => ∀ t, f x a t = f' x s t) logBoolDiv (A x) (B x))
          (u x · v) (some s)) := by
  induction logBoolDiv with
  | nil =>
    intro ι A B m f f' u o _ _ hm _ _ _ ho
    refine (add_eq_gt_indic (card_mul_eq_gt fun a => one_eq_gt_indic (hm a) (hm a) (hm a) fun c _ _ => c = 0)
      (card_mul_eq_gt fun p : J × Kv => one_eq_gt_indic (ho p.1 p.2) (ho p.1 p.2) (ho p.1 p.2) fun c _ _ => c = 0)).mono ?_ fun x => ?_
    · simp only [Fintype.card_prod, List.length_nil]
      nlinarith [Nat.zero_le (card J * card h6)]
    · simp [absEqGtNoneAbs, one3]
  | cons g logBoolDiv ih =>
    intro ι A B m f f' u o hA hB hm hf hf' hu ho
    have eq23 : ∀ {φ : (ι → F) → F}, Unary φ →
        Unary fun x : (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv → F => φ fun i => x (.inl (.inl i)) :=
      fun h => h.eq_gt_eq_gt2 fun i => Sum.inl (Sum.inl i)
    have hh : ∀ a, Unary fun x : (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv → F => x (.inl (.inr a)) := fun _ => .aux45 _
    have memSupport := ih (ι := (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv) (A := fun x a => x (.inr (.inl (.inl a))))
      (B := fun x s => x (.inr (.inl (.inr s)))) (m := fun x a => x (.inr (.inr (.inl a))))
      (o := fun x s v => x (.inr (.inr (.inr (s, v))))) (fun _ => .aux45 _) (fun _ => .aux45 _) (fun _ => .aux45 _)
      (fun a t => eq23 (hf a t)) (fun s t => eq23 (hf' s t)) (fun a v => eq23 (hu a v)) fun _ _ => .aux45 _
    have update := card_add_card_mul (s := 128) (G := fun x : ι ⊕ J → F => Sum.elim
      (Sum.elim (fun a => A (fun i => x (.inl i)) a + x (.inr a)) fun s =>
        B (fun i => x (.inl i)) s + x (.inr (g.symm s)))
      (Sum.elim (fun a => m (fun i => x (.inl i)) a + x (.inr a)) fun p =>
        o (fun i => x (.inl i)) p.1 p.2 + x (.inr (g.symm p.1)) * u (fun i => x (.inl i)) (g.symm p.1) p.2)) (by
        rintro ((a | s) | a | ⟨s, v⟩)
        · exact aux523 (one_eq_gt_indic (.aux45 _) (eq23 (hA a)) (hh a) fun w c h => w = c + h) (by omega)
        · exact aux523 (one_eq_gt_indic (.aux45 _) (eq23 (hB s)) (hh (g.symm s)) fun w c h => w = c + h) (by omega)
        · exact aux523 (one_eq_gt_indic (.aux45 _) (eq23 (hm a)) (hh a) fun w c h => w = c + h) (by omega)
        · exact eq_gt_indic (.aux45 _) (eq23 (ho s v)) (hh (g.symm s)) (eq23 (hu (g.symm s) v)) fun w c h y => w = c + h * y) memSupport
    have round := card_add_card_mul (G := fun x a => indic (EqOneAndEqOne (fun a s => ∀ t, f x a t = f' x s t) g (A x) (B x) a))
      (fun a => aux524 (mul_add_one_eq2 univ (.aux45 (.inr a)) ((hA a).eq_gt_eq_gt2 .inl) ((hB (g a)).eq_gt_eq_gt2 .inl)
        (fun t => (hf a t).eq_gt_eq_gt2 .inl) fun t => (hf' (g a) t).eq_gt_eq_gt2 .inl) fun x => by simp [EqOneAndEqOne]) update
    refine round.mono ?_ fun x => indic_eq_indic ?_
    · simp only [Fintype.card_sum, Fintype.card_prod, List.length_cons, card_univ]
      nlinarith [Nat.zero_le (card J * card h6), Nat.zero_le (card J * card Kv)]
    have flip : ∀ c h w : F, c + h = w ↔ c = h + w := by decide
    simp only [Sum.elim_inl, Sum.elim_inr, indic_absEq_logBool_ne, one_eq_gt_one_absEq_logBool_some, flip]
    rfl

end NSEqOneAnd

open NSEqOneAnd in
theorem eq_gt_indic_inr_inl_eq_indic : ∃ c, ∀ (J h6 Kv : Type) [Fintype J] [Fintype h6] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option h6 → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : h6 → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
      fn163 (c * q ^ 2 * card J * (card h6 + card Kv + 1)) fun x : Bool × J × Option h6 ⊕ J ⊕ Bool × J × Kv → F =>
        indic ((∀ a, x (.inr (.inl a)) = indic (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = one3 (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := by
  refine ⟨801, fun J h6 Kv _ _ _ q hq => ?_⟩
  obtain ⟨g, hg⟩ := mem_of_exists_fin (J := J) q
  refine ⟨fun k => absEqGtNoneAbs (fun a s => ∀ t, k (false, a, some t) = k (true, s, some t)) (List.ofFn g)
    (fun a => k (false, a, none)) fun s => k (true, s, none), fun k a b s => eq590, fun k a s => eq_one_and_eq_one_and,
    fun k γ => ?_, ?_⟩
  · by_contra le24
    rw [not_or, not_le, not_le] at le24
    obtain ⟨r, a, ha, hs⟩ := hg _ _ le24.1 le24.2
    obtain ⟨-, a1, a2, a3⟩ := mem_filter.1 ha
    obtain ⟨-, s1, s2, x2⟩ := mem_filter.1 hs
    refine ne13 ?_ ?_ ?_ a3 x2 (g r) (List.mem_ofFn.2 ⟨r, rfl⟩) rfl
    exacts [a1, s1, fun t => (a2 t).trans (s2 t).symm]
  · refine aux523 (mul_length_add_one (List.ofFn g) (fun _ => .aux45 _) (fun _ => .aux45 _) (fun _ => .aux45 _) (fun _ _ => .aux45 _)
      (fun _ _ => .aux45 _) (fun _ _ => .aux45 _) fun _ _ => .aux45 _) ?_
    rw [List.length_ofFn, mul_assoc (801 * q ^ 2)]
    exact Nat.mul_le_mul_right _ (by nlinarith)

end
end CoreLib.Counting
