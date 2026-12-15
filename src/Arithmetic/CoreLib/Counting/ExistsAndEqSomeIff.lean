module

public import Arithmetic.CoreLib.Counting.AlgPowAdd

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
attribute [local instance] Val.fn283
set_option maxRecDepth 8000
section
variable {q N a b i j : ℕ}
lemma le_pow_one (h : a ≤ q) : a ≤ q ^ 1 := by simpa
lemma pow_le_pow_mul6 (n) (h : a ≤ q ^ i) : a ^ n ≤ q ^ (i * n) := by rw [pow_mul]; gcongr
lemma le_mul_pow_zero (h : a ≤ N) : a ≤ N * q ^ 0 := by simpa
lemma mul_le_mul_pow3 (h : a ≤ N * q ^ i) (h' : b ≤ q ^ j) : a * b ≤ N * q ^ (i + j) := by
  rw [pow_add, ← mul_assoc]; gcongr
lemma mul_le_mul_pow_add (h : a ≤ N * q ^ i) (h' : b ≤ q ^ j) : b * a ≤ N * q ^ (i + j) := mul_comm a b ▸ mul_le_mul_pow3 h h'
lemma add_le_mul_pow [Fact (2 ≤ q)] (h : a ≤ N * q ^ i) (h' : b ≤ N * q ^ j) : a + b ≤ N * q ^ (i + j + 1) :=
  (add_le_add h h').trans (by rw [← mul_add]; exact Nat.mul_le_mul_left _ (add_le_pow_add3 le_rfl le_rfl))
lemma le_mul_pow4 [Fact (2 ≤ q)] (h : a ≤ N * q ^ i) (h' : i ≤ j) : a ≤ N * q ^ j :=
  h.trans (Nat.mul_le_mul_left _ (pow_le_pow11 h'))
end
syntax "pb" : tactic
macro_rules | `(tactic| pb) => `(tactic| first
  | with_reducible assumption | with_reducible exact le_rfl | exact le_pow_one (by omega)
  | ((with_reducible apply add_le_pow_add3) <;> pb) | ((with_reducible apply mul_le_pow_add5) <;> pb) | ((with_reducible apply pow_le_pow_mul6); pb))
syntax "tac7" : tactic
macro_rules | `(tactic| tac7) => `(tactic| first
  | with_reducible assumption | exact le_mul_pow_zero (by omega) | ((with_reducible apply add_le_mul_pow) <;> tac7)
  | ((with_reducible apply mul_le_mul_pow3); (case h' => pb); tac7) | ((with_reducible apply mul_le_mul_pow_add); (case h' => pb); tac7))
macro "nb" : tactic => `(tactic| (apply le_mul_pow4; (case h => tac7); omega))

variable {ι κ R N N' : Type} {s s' m S : ℕ}
lemma Struct69.le {g g' : (ι → F) → κ → F} (h : Struct69 s g) (hs : s ≤ s') (e : ∀ x, g' x = g x) : Struct69 s' g' := by
  rw [funext e]; exact aux523 h hs
lemma Struct69.eq_gt_eq_gt2 {g : (ι → F) → κ → F} (h : Struct69 s g) (r : ι → R) : Struct69 s fun x => g fun i => x (r i) :=
  eq_gt_eq_gt11 h (Sum.map r id)
lemma Struct69.comp [Fintype κ] {g : (ι → F) → κ → F} {f : (κ → F) → R → F} (h : Struct69 s g) (h' : Struct69 s' f) :
    Struct69 (card κ + (s + s')) fun x => f (g x) :=
  Struct69.use (h.eq_gt_eq_gt2 (R := ι ⊕ R) .inl)
    (eq_gt_eq_gt11 h' (Sum.elim Sum.inr fun r => Sum.inl (Sum.inr r)) :)
lemma Struct69.piProd [Fintype N] {g : N → (ι → F) → κ → F} (h : ∀ j, Struct69 s (g j)) :
    Struct69 (card N * s) fun x (p : N × κ) => g p.1 x p.2 :=
  aux524 (card_mul_eq_gt fun j => eq_gt_eq_gt11 (h j) (Sum.map id (j, ·))) fun x => by simp [funext_iff]
lemma Struct69.fn190 [Fintype κ] {g : (ι → F) → κ → F} (h : ∀ k, Struct69 s fun x (_ : Unit) => g x k) :
    Struct69 (card κ * s) g :=
  aux524 (card_mul_eq_gt fun k => eq_gt_eq_gt11 (h k) (Sum.map id fun _ => k)) fun x => by simp [funext_iff]
lemma Struct69.struct_mul_pow_card [Fintype κ] (r : κ → ι) (g : (κ → F) → F) :
    Struct69 (16 * 2 ^ card κ) fun x (_ : Unit) => g fun k => x (r k) :=
  aux523 (eq_gt_eq_gt11 (mul_pow_card (κ ⊕ Unit) fun y => indic ((fun k => y (.inr k)) = fun _ => g fun k => y (.inl k)))
    (Sum.map r id)) (by simp [pow_succ]; omega)
lemma Struct69.fn48 {J V : Type} [Fintype J] [Fintype V] {σ n : ℕ} (h : card J + n ≤ 2 ^ σ) (act : J → ι)
    (val : J → V → ι) : Struct69 (10 ^ 5 * (card J + n) * (card V + σ + 1) * (σ + 1) ^ 2)
      fun x (p : Fin n × V) => fn48 (fun j => x (act j) = 1) (fun j k => x (val j k)) p.1 p.2 :=
  aux524 (fintypeAct2 _ J V σ n _ _ _ h (fun j => Unary.aux45 (Sum.inl (act j))) (fun j k => Unary.aux45 (.inl (val j k)))
    fun i k => Unary.aux45 (.inr (i, k))) fun x => by simp [funext_iff]

lemma ExistsFintypeImpDecImp.selMat {Λ : Type} [Fintype Λ] {ν : (R → F) → N} {σ : Λ → (R → F) → N'} (h : ExistsFintypeImpDecImp m S ν)
    (h' : ∀ i, ExistsFintypeImpDecImp m S (σ i)) (sl : N → Option Λ) (g : N → Option N' → F) :
    Struct69 ((card Λ + 1) * (2 * (m + S) + 16 * (2 ^ m) ^ 2)) fun ω (_ : Unit) => g (ν ω) ((sl (ν ω)).map (σ · ω)) := by
  obtain ⟨I, _, μ, dec, h1, h2, h3⟩ := h
  refine aux524 (aux523 (card_mul_eq_gt (p := fun (o : Option Λ) x => sl (ν fun i => x (.inl i)) = o →
    x (.inr ()) = g (ν fun i => x (.inl i)) (o.map (σ · fun i => x (.inl i)))) fun o => ?_) (by simp; rfl))
    fun x => by simp [funext_iff, Unique.forall_iff]
  obtain ⟨I', _, μ', x2, x3, h6, x4⟩ : ExistsFintypeImpDecImp m S fun ω => o.map (σ · ω) := by
    cases o with
    | none => exact ⟨Empty, inferInstance, 0, fun _ => none, by simp, fun _ => rfl,
        aux524 eq_gt_one2 fun _ => by simp [funext_iff]⟩
    | some i =>
      obtain ⟨I', _, μ', x2, x3, h6, x4⟩ := h' i
      exact ⟨I', _, μ', fun u => some (x2 u), x3, fun ω => congrArg some (h6 ω), x4⟩
  have := Struct69.use (h3.eq_gt_eq_gt2 (R := R ⊕ Unit) .inl)
    (Struct69.use (x4.eq_gt_eq_gt2 fun i => .inl (.inl i))
    (eq_gt_eq_gt11 (mul_pow_card ((Unit ⊕ I) ⊕ I') fun y => indic (sl (dec fun i => y (.inl (.inr i))) = o →
      y (.inl (.inl ())) = g (dec fun i => y (.inl (.inr i))) (x2 fun i => y (.inr i))))
      (Sum.map (Sum.map .inr id) id)))
  refine aux524 (aux523 this ?_) fun x => by simp only [h2, h6]; rfl
  have := Nat.mul_le_mul (pow_le_pow12 h1) (pow_le_pow12 x3)
  simp [pow_add, mul_assoc, sq]; omega

def existsAndEq {J : Type} [Fintype J] (S : J → Prop) (i : ℕ) : Option J :=
  if h : ∃ j, S j ∧ fn262 S j = i then some h.choose else none
lemma eq_existsAnd_elim_zero {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i) :
    fn48 S v i = (existsAndEq S i).elim 0 v := by unfold fn48 existsAndEq; split_ifs <;> rfl
lemma existsAnd_eq_some_iff {J : Type} [Fintype J] {S : J → Prop} {i j} : existsAndEq S i = some j ↔ S j ∧ fn262 S j = i := by
  unfold existsAndEq; split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
      fun e => congrArg _ (aux54 h.choose_spec.1 e.1 (h.choose_spec.2.trans e.2.symm))⟩
  · simpa using fun a b => h ⟨j, a, b⟩
lemma none_eq_zero {A K : Type} [Fintype A] [Fintype K] (h : card A < 2 ^ card K) :
    ∃ e : Option A ↪ (K → F), e none = 0 := by
  obtain ⟨e⟩ : Nonempty (Option A ↪ (K → F)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨⟨fun o => e o - e none, fun a b h => by simpa using h⟩, sub_self _⟩
lemma prod_elim_one_eq {S C : Type} [Fintype S] [Fintype C] (o : S → Option C) (f : C → GroupRing)
    (h : ∀ c, f c ≠ 1 → ∃! s, o s = some c) : ∏ s, (o s).elim 1 f = ∏ c, f c := by
  rw [prod_congr rfl (g := fun s => ∏ c, if o s = some c then f c else 1) fun s _ => by cases o s <;> simp, prod_comm]
  refine prod_congr rfl fun c _ => ?_
  by_cases q : f c = 1
  · simp [q]
  obtain ⟨s, a, b⟩ := h c q
  rw [Fintype.prod_eq_single s fun t e => if_neg fun r => e (b t r), if_pos a]
lemma sum_indic_mul_eq {A B : Type} [Fintype A] [Fintype B] {p : A → Prop} {q : B → Prop} {f : A → GroupRing} {g : B → GroupRing} (φ : A → B)
    (h1 : ∀ a, p a → q (φ a) ∧ g (φ a) = f a) (h2 : ∀ a b, p a → p b → φ a = φ b → a = b)
    (h3 : ∀ b, q b → ∃ a, p a ∧ φ a = b) : ∑ a, indic (p a) * f a = ∑ b, indic (q b) * g b := by
  simp only [indic_eq_one_prj, ite_mul, one_mul, zero_mul, ← sum_filter]
  exact sum_bij (fun a _ => φ a) (fun a h => by simpa using (h1 a (by simpa using h)).1)
    (fun a h b h' => h2 a b (by simpa using h) (by simpa using h')) (fun b h => by simpa using h3 b (by simpa using h))
    fun a h => (h1 a (by simpa using h)).2.symm

def fn50 {J : Type} [Fintype J] (S : J → Prop) : ℕ := #{j | S j}
lemma existsAnd_eq_none_iff {J : Type} [Fintype J] {S : J → Prop} {i} : existsAndEq S i = none ↔ fn50 S ≤ i := by
  rw [← not_lt, Option.eq_none_iff_forall_ne_some]
  exact ⟨fun h hi => let ⟨j, a⟩ := and_eq4 hi; h j (existsAnd_eq_some_iff.2 a),
    fun h j a => h ((existsAnd_eq_some_iff.1 a).2 ▸ lt_abs (existsAnd_eq_some_iff.1 a).1)⟩
lemma indic_eq_one_eq (p : Prop) : ((indic p : F) = 1) = p := propext (eq_indic_iff_eq.1 rfl)

end
end CoreLib.Counting
