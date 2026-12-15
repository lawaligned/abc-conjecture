module

public import Arithmetic.CoreLib.Counting.CutOutInWeight

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open Fintype (card)
noncomputable section
open W (F)

lemma indic_eq_one_iff2 (p : Prop) : (indic p : F) = 1 ↔ p := by
  by_cases h : p <;> simp [h]

lemma eq_indic_eq_some (a : Bool → F) (h : ¬ (a false = 1 ∧ a true = 1)) :
    ∃! s : Tri, ∀ c, a c = indic (s = some c) := by
  have two : ∀ x : F, x = 0 ∨ x = 1 := by decide
  refine existsUnique_of_exists_of_unique ?_ fun s t hs ht => ?_
  · rcases two (a false) with h0 | h0 <;> rcases two (a true) with h1 | h1
    · exact ⟨none, by simp [h0, h1]⟩
    · exact ⟨some true, by simp [h0, h1]⟩
    · exact ⟨some false, by simp [h0, h1]⟩
    · exact absurd ⟨h0, h1⟩ h
  · refine Option.ext fun c => ?_
    rw [← indic_eq_one_iff2 (s = some c), ← indic_eq_one_iff2 (t = some c), ← hs, ← ht]

variable {V B : Type} [Fintype V]

lemma tri_indic_absEq_mul (σ : ℕ) (a : V → Bool → F) (h : ∀ v, ¬ (a v false = 1 ∧ a v true = 1)) :
    ∑ st : V → Tri, (indic (AbsEqSome σ st) * indic (∀ v c, a v c = indic (st v = some c)) : GroupRing) =
      indic (∀ c, #{v | a v c = 1} ≤ σ) := by
  choose s hs hu using fun v => eq_indic_eq_some (a v) (h v)
  have e : ∀ st : V → Tri, (∀ v c, a v c = indic (st v = some c)) ↔ st = s :=
    fun st => ⟨fun H => funext fun v => hu v _ (H v), fun H v => H ▸ hs v⟩
  simp only [e, mul_comm (indic (AbsEqSome σ _))]
  rw [sum_indic_eq_mul_eq2 s fun st => indic (AbsEqSome σ st)]
  refine indic_eq_indic (forall_congr' fun c => ?_)
  simp only [hs _ c, indic_eq_one_iff2]

lemma indic_abs_inl_eq [Fintype B] (σ : ℕ) (g : V → Tri → GroupRing) (g' : V → (Bool ⊕ B → F) → GroupRing)
    (hg : ∀ v s, g v s = ∑ b : Bool ⊕ B → F, indic (∀ c, b (.inl c) = indic (s = some c)) * g' v b)
    (hz : ∀ v b, b (.inl false) = 1 → b (.inl true) = 1 → g' v b = 0) :
    ∑ st : V → Tri, indic (AbsEqSome σ st) * ∏ v, g v (st v) =
      ∑ β : V → Bool ⊕ B → F, indic (∀ c, #{v | β v (.inl c) = 1} ≤ σ) * ∏ v, g' v (β v) := by
  simp only [hg, ← sum_prod_eq_prod, prod_mul_distrib, prod_indic_eq_indic, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun β _ => ?_
  rw [← sum_mul]
  by_cases h : ∀ v, ¬ (β v (.inl false) = 1 ∧ β v (.inl true) = 1)
  · rw [tri_indic_absEq_mul σ (fun v c => β v (.inl c)) h]
  · push Not at h
    obtain ⟨v, h0, h1⟩ := h
    rw [prod_eq_zero (mem_univ v) (hz v _ h0 h1), mul_zero, mul_zero]

lemma eq_gt_inl_eq {Q R U C : Type} [Fintype Q] [Fintype R] [Fintype U] [Fintype C]
    (G : (Q → R → F) → (Q × U → C → F) → GroupRing) :
    ∑ ω : Q → R ⊕ U × C → F, G (fun q r => ω q (.inl r)) (fun v b => ω v.1 (.inr (v.2, b))) = ∑ κ, ∑ β, G κ β := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    ⟨fun ω => (fun q r => ω q (.inl r), fun v b => ω v.1 (.inr (v.2, b))),
      fun p q => Sum.elim (p.1 q) fun r => p.2 (q, r.1) r.2, fun ω => ?_, fun _ => rfl⟩ _ _ fun _ => rfl
  funext q r
  cases r <;> rfl

end
end CoreLib.Counting
