module

public import Arithmetic.CoreLib.Counting.MulCardAddOneEqGtIndic

@[expose] public section

namespace CoreLib.Counting.boolImpGrid
open Finset NSExistsFinsetLe Classical
open W (F)
open Comp (Unary)
open Fintype (card)
noncomputable section
variable [Val] {ι J B : Type} {D i s s' : ℕ} {Φ Ψ : (ι → F) → GroupRing}

omit [Val] in
lemma sum_eq_gt_zero (f : (Unit → F) → GroupRing) : ∑ b, f b = f (fun _ => 0) + f fun _ => 1 := by
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  exact Fin.sum_univ_two _

lemma mul_add_eq_gt_indic_not {p : (ι → F) → Prop} (h : fn163 s fun x => indic (p x)) : fn163 (10 * s + 11) fun x => indic (¬ p x) := by
  have v : Unary fun x : ι ⊕ Unit → F => x (.inr ()) := .aux45 _
  refine (elim_of_card_add (mul_add_mul_eq_gt_eq_one v (eq_gt_one2 (s := 0)) ((fn163.val v v v fun _ _ _ => -1).mul (eq_gt_eq_gt11 h .inl)))).mono
    (by simp; omega) fun x => ?_
  rw [sum_eq_gt_zero]
  by_cases q : p x <;> simp [q]

lemma indic_one_ne_imp [Fintype J] (f : J → GroupRing) :
    ∑ e : J → F, indic (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) * indic (¬ ∀ j, e j = 0) *
      ∏ j, (if e j = 1 then f j else 1) = ∑ j, f j := by
  have one : ∀ p : Prop, (indic p : F) = 1 ↔ p := fun p => by by_cases q : p <;> simp [q]
  refine (Fintype.sum_of_injective (fun j k => (indic (k = j) : F)) (fun j j' h => ?_) _ _ (fun e he => ?_)
    fun j => ?_).symm
  · exact (one _).1 ((congrFun h j).symm.trans (indic_eq_one rfl))
  · by_contra h6
    have h1 := aux517 (left_ne_zero_of_mul (left_ne_zero_of_mul h6))
    obtain ⟨j, hj⟩ := not_forall.1 (aux517 (right_ne_zero_of_mul (left_ne_zero_of_mul h6)))
    have hj := (eq_zero_or_eq_one _).resolve_left hj
    refine he ⟨j, funext fun k => ?_⟩
    beta_reduce
    by_cases q : k = j
    · rw [indic_eq_one q, q, hj]
    · rw [indic_eq_zero q, h1 (j, k) (Ne.symm q) hj]
  · rw [indic_eq_one, indic_eq_one, one_mul, one_mul]
    · simp only [one, prod_ite_eq', mem_univ, ite_true]
    · exact fun h => one_ne_zero ((indic_eq_one rfl).symm.trans (h j))
    · exact fun q h1 h2 => indic_eq_zero fun h3 => h1 (((one _).1 h2).trans h3.symm)

lemma card_mul_card_add [Fintype J] {Φ : J → (ι → F) → GroupRing} (h : ∀ j, fn163 s (Φ j)) :
    fn163 (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  have v : ∀ j, Unary fun x : ι ⊕ J → F => x (.inr j) := fun j => .aux45 _
  refine (elim_of_card_add (((card_mul_eq_gt fun q : J × J => one_eq_gt_indic (v q.1) (v q.2) (v q.2) fun a b _ => q.1 ≠ q.2 → a = 1 → b = 0).mul
    (mul_add_eq_gt_indic_not (card_mul_eq_gt fun j => one_eq_gt_indic (v j) (v j) (v j) fun a _ _ => a = 0))).mul
    (card_mul_eq_gt_prod fun j => impGroup2 _ _ _ _ (v j) (eq_gt_eq_gt11 (h j) .inl)))).mono (le_of_eq (by simp; ring)) fun x => ?_
  exact indic_one_ne_imp fun j => Φ j x

def AndSupportedBetweenAddOneAnd (D i s : ℕ) (Φ : (ι → F) → GroupRing) : Prop :=
  fn163 s Φ ∧ ∀ y, SupportedBetween i (i + 1) (Φ y) ∧ nrm D (Φ y) ≤ 2 ^ (2 * s)

namespace AndSupportedBetweenAddOneAnd
lemma mono (h : AndSupportedBetweenAddOneAnd D i s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : AndSupportedBetweenAddOneAnd D i s' Ψ :=
  ⟨h.1.mono hs e, fun y => e y ▸ ⟨(h.2 y).1, (h.2 y).2.trans (by gcongr; norm_num)⟩⟩
lemma andSupported_eq_gt_indic {p : (ι → F) → Prop} (h : fn163 s fun x => indic (p x)) : AndSupportedBetweenAddOneAnd D i s fun x => indic (p x) :=
  ⟨h, fun _ => ⟨(ExistsSignTypeEq.indic _).f670928, (nrm_indic_le_one _).trans (one_le_pow₀ one_le_two)⟩⟩
lemma comp {κ : Type} (h : AndSupportedBetweenAddOneAnd D i s Φ) {g : (κ → F) → ι → F} (hg : ∀ j, Unary fun x => g x j) :
    AndSupportedBetweenAddOneAnd D i s fun x => Φ (g x) := ⟨h.1.comp hg, fun _ => h.2 _⟩
lemma mul (h : AndSupportedBetweenAddOneAnd D i s Φ) (h' : AndSupportedBetweenAddOneAnd D i s' Ψ) : AndSupportedBetweenAddOneAnd D i (s + s') fun x => Φ x * Ψ x :=
  ⟨h.1.mul h'.1, fun y => ⟨(h.2 y).1.mul (h'.2 y).1, nrm_mul_le_nrm.trans (by
    rw [mul_add, pow_add]
    exact mul_le_mul (h.2 y).2 (h'.2 y).2 (zero_le_nrm ..) (by positivity))⟩⟩
omit [Val] in
private lemma nrm_sum_le_pow2 [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {f : J → GroupRing} (h : ∀ j, nrm D (f j) ≤ 2 ^ s)
    (hs : n + s ≤ s') : nrm D (∑ j, f j) ≤ 2 ^ s' :=
  calc nrm D (∑ j, f j) ≤ card J * 2 ^ s := (nrm_sum_mem_le ..).trans
        ((sum_le_card_nsmul _ _ _ fun j _ => h j).trans_eq (by simp))
    _ ≤ 2 ^ n * 2 ^ s := by gcongr; exact_mod_cast hn
    _ ≤ 2 ^ s' := by rw [← pow_add]; gcongr; norm_num
lemma aux16 [Fintype B] {Φ : (ι ⊕ B → F) → GroupRing} (h : AndSupportedBetweenAddOneAnd D i s Φ) :
    AndSupportedBetweenAddOneAnd D i (card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) :=
  ⟨h.1.aux16, fun _ => ⟨SupportedBetween.aux16 fun _ _ => (h.2 _).1,
    nrm_sum_le_pow2 (n := card B) (by simp) (fun _ => (h.2 _).2) (by omega)⟩⟩
lemma eqGtEqGt2 [Fintype J] {Φ : J → (ι → F) → GroupRing} (h : ∀ j, AndSupportedBetweenAddOneAnd D i s (Φ j)) :
    AndSupportedBetweenAddOneAnd D i (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  refine ⟨card_mul_card_add fun j => (h j).1, fun _ => ⟨SupportedBetween.aux16 fun j _ => ((h j).2 _).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with q | q
  · simp
  · exact nrm_sum_le_pow2 (n := card J) Nat.lt_two_pow_self.le (fun j => ((h j).2 _).2)
      (by nlinarith [Fintype.card_pos (α := J)])
end AndSupportedBetweenAddOneAnd

end
end CoreLib.Counting.boolImpGrid
