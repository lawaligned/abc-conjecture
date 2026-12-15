module

public import Arithmetic.CoreLib.Counting.SLeImp

@[expose] public section

namespace CoreLib.Counting.Place2
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.fn283

variable {J J' : Type} [Fintype J] {n b T : ℕ}

lemma eq587 {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} (h : EqSomeImpEqSome Ψ) (c : O → C → F) {o : O}
    {p : G × J} (e : fn33 Ψ o = some p) : fn240 Ψ c p = c o := funext fun _ => eqEq_eq13 h.fn33 e
lemma eq_some3 {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} {c : O → C → F} {p : G × J} {t : C}
    (e : fn240 Ψ c p t = 1) : ∃ o, fn33 Ψ o = some p := eq_some2 e

lemma S''LeImp.mul_eq_eq_mod_eq_prj {R : Type} {e : J ≃ Fin n} {k : J → R} (h : S''LeImp e k) (r : R) (m j : ℕ) :
    m * fn50 (fun s => k s = r ∧ (e s : ℕ) % m = j) ≤ fn50 (k · = r) + m := by
  have hi : Function.Injective fun s => (e s : ℕ) := Fin.val_injective.comp e.injective
  have := Comp.mul_eq_eq_mod_eq_prj (q := m) (j := j) (({s | k s = r} : Finset J).image fun s => (e s : ℕ)) (by
    simp only [mem_image, mem_filter, mem_univ, true_and]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s'', hs'', rfl⟩ i l l'
    have hi : i < n := l'.trans_lt (e s'').2
    exact ⟨e.symm ⟨i, hi⟩, (h s _ s'' (by simpa [Fin.le_def] using l) (by simpa [Fin.le_def] using l')
      (hs.trans hs''.symm)).trans hs, by simp⟩)
  rwa [filter_image, card_image_of_injective _ hi, card_image_of_injective _ hi, filter_filter, abs_eq3, abs_eq3,
    mul_comm] at this

def shift (e : J ≃ Fin n) (m : ℕ) (ι : ℕ → BoolCube T) : J ⊕ J' → BoolCube T := Sum.elim (fun s => ι (e s % m)) 0

lemma mul_eq_gt_aux (e : J ≃ Fin n) {m : ℕ} (hm : 0 < m) (ι : ℕ → BoolCube T) (c : BoolCube T × J → Option (Fin b) → F)
    (k : BoolCube T → J → Option (Fin b) → F) (φ : BoolCube T → J → Option (J ⊕ J'))
    (hφ : ∀ g, Eq10 (k g) (fun a => c (g, a)) (φ g)) (hk : ∀ g, S''LeImp e (k g)) (γ : Fin b → F) (g : BoolCube T) :
    m * fn50 (fun s => fn240 (aux31 (shift e m ι) φ) c (g, s) = actOn γ) ≤
      ∑ j ∈ range m, fn50 (k (g - ι j) · = actOn γ) + m * m := by
  have h1 : fn50 (fun s => fn240 (aux31 (shift e m ι) φ) c (g, s) = actOn γ) ≤
      ∑ j ∈ range m, fn50 fun s => k (g - ι j) s = actOn γ ∧ (e s : ℕ) % m = j := by
    simp only [← abs_eq3]
    refine (card_le_card fun s hs => ?_).trans card_biUnion_le
    have hs := (mem_filter.1 hs).2
    obtain ⟨o, ho⟩ := eq_some3 (eq_actOn_iff_none.1 hs).1
    rw [eq587 (EqSomeImpEqSome.aux31 fun g => (hφ g).inj) c ho] at hs
    obtain ⟨e1, e2⟩ := aux_eq_some_iff.1 (eq_some_iff_eq.1 ho)
    refine mem_biUnion.2 ⟨e s % m, mem_range.2 (Nat.mod_lt _ hm), mem_filter.2 ⟨mem_univ _, ?_, rfl⟩⟩
    rw [show g - ι (e s % m) = o.1 from (eq_sub_of_add_eq e2).symm, ← ((hφ o.1).key _ _ e1).1, hs]
  refine (Nat.mul_le_mul_left m h1).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun j _ => (hk (g - ι j)).mul_eq_eq_mod_eq_prj (actOn γ) m j).trans (by simp [sum_add_distrib])

lemma le_add22 {G : Type} [Fintype G] [AddCommGroup G] {m₁ m₂ p : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (ι₁ ι₂ : ℕ → G)
    (hι : ∀ i < m₁, ∀ j < m₂, ∀ i' < m₁, ∀ j' < m₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j')
    (a₀ a₁ a₂ : G → ℕ) (e₀ : ∑ g, a₀ g ≤ p * (m₁ * m₂))
    (e₁ : ∀ g, m₁ * a₁ g ≤ ∑ i ∈ range m₁, a₀ (g - ι₁ i) + m₁ * m₁)
    (e₂ : ∀ g, m₂ * a₂ g ≤ ∑ j ∈ range m₂, a₁ (g - ι₂ j) + m₂ * m₂) (g : G) : a₂ g ≤ p + m₁ + m₂ := by
  have h3 : ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) ≤ ∑ g, a₀ g := by
    rw [← sum_product', ← sum_image (g := fun x : ℕ × ℕ => g - ι₂ x.1 - ι₁ x.2) fun x hx y hy e => ?_]
    · exact sum_le_sum_of_subset (subset_univ _)
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [sub_sub, sub_right_inj, add_comm (ι₂ _)] at e
    exact Prod.ext (hι _ hx.2 _ hx.1 _ hy.2 _ hy.1 e).2 (hι _ hx.2 _ hx.1 _ hy.2 _ hy.1 e).1
  have h4 := sum_le_sum fun j (_ : j ∈ range m₂) => e₁ (g - ι₂ j)
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum] at h4
  refine Nat.le_of_mul_le_mul_left (c := m₁ * m₂) ?_ (Nat.mul_pos h₁ h₂)
  nlinarith [Nat.mul_le_mul_left m₁ (e₂ g)]

lemma eq_and_eq_of_exists {T₁ T₂ : ℕ} (h : T₁ + T₂ = T) : ∃ ι₁ ι₂ : ℕ → BoolCube T, ∀ i < 2 ^ T₁, ∀ j < 2 ^ T₂, ∀ i' < 2 ^ T₁,
    ∀ j' < 2 ^ T₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j' := by
  subst h
  refine ⟨fun i => Fin.append (invFunEncodeLemma_prj T₁ i) 0, fun j => Fin.append 0 (invFunEncodeLemma_prj T₂ j), fun i hi j hj i' hi' j' hj' e => ⟨?_, ?_⟩⟩
  · rw [← encode_invFun_eq_prj hi, ← encode_invFun_eq_prj hi']
    exact congrArg encode (funext fun t => by simpa using congrFun e (t.castAdd T₂))
  · rw [← encode_invFun_eq_prj hj, ← encode_invFun_eq_prj hj']
    exact congrArg encode (funext fun t => by simpa using congrFun e (t.natAdd T₁))

end
end CoreLib.Counting.Place2
