module

public import Arithmetic.CoreLib.Counting.NonemptyFin

@[expose] public section

namespace CoreLib.Counting.HeightTransfer
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J}

namespace Fin2
variable (C : Fin2 π)
def eq14 (p : J × Bool) : J × Bool := (C.σ p.2 p.1, p.2)
abbrev Struct41 := {p : J × Bool // ¬ C.OneLtOne p.2 p.1}
lemma eq_iff_one_eq_one (p : J × Bool) : C.eq14 p = p ↔ C.σ p.2 p.1 = p.1 := by simp [eq14, Prod.ext_iff]
lemma eq596 (p : J × Bool) : C.eq14 (C.eq14 p) = p := by simp [eq14, C.inv]
lemma eq_and_eq_imp_not_oneLt_one (p : J × Bool) : C.eq14 (C.eq14 p) = p ∧ (C.eq14 p = p → ¬ C.OneLtOne p.2 p.1) ∧
    (C.eq14 p ≠ p → (¬ C.OneLtOne (C.eq14 p).2 (C.eq14 p).1 ↔ ¬ ¬ C.OneLtOne p.2 p.1)) :=
  ⟨C.eq596 p, fun h t => C.ne14 t ((C.eq_iff_one_eq_one p).1 h), fun h => not_congr (C.oneLt_iff_not_oneLt (mt (C.eq_iff_one_eq_one p).2 h))⟩
def rep (p : J × Bool) : C.Struct41 :=
  if h : C.OneLtOne p.2 p.1 then ⟨C.eq14 p, fun t => (C.oneLt_iff_not_oneLt (C.ne14 h)).1 t h⟩ else ⟨p, h⟩
lemma rep_one_eq (r : C.Struct41) : C.rep r.1 = r := dif_neg r.2
lemma rep_eq_rep (p : J × Bool) : C.rep (C.eq14 p) = C.rep p := by
  have := C.eq_and_eq_imp_not_oneLt_one p
  unfold rep
  split_ifs <;> simp only [Subtype.mk.injEq] <;> grind
lemma rep_one_eq_or (p : J × Bool) : (C.rep p).1 = p ∨ (C.rep p).1 = C.eq14 p := by
  unfold rep; split_ifs <;> simp

lemma eq_gt_rep {V : Type} [Fintype V] (G : (J × Bool → V) → GroupRing) :
    ∑ m : J × Bool → V, indic (∀ p, m p = m (C.eq14 p)) * G m = ∑ μ : C.Struct41 → V, G fun p => μ (C.rep p) := by
  refine (Fintype.sum_of_injective (fun (μ : C.Struct41 → V) p => μ (C.rep p)) (fun μ μ' e => funext fun r => ?_) _ _
    (fun m n => ?_) fun μ => ?_).symm
  · simpa [C.rep_one_eq] using congrFun e r
  · refine mul_eq_zero_of_left (indic_eq_zero fun e => n ⟨fun r => m r, funext fun p => ?_⟩) _
    rcases C.rep_one_eq_or p with t | t <;> simp only [t, ← e]
  · rw [indic_eq_one fun p => by simp only [C.rep_eq_rep], one_mul]
end Fin2

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (finBool R w ⊕ Bool × L → F) → GroupRing) (c : J → Option (Bool × Fin τ) → F)

def eq44 (x : J × Bool × L → F) (y : (J × fn290 R) × boolOptionBoolFin R τ w → F) : GroupRing :=
  ∏ j, fn140 e₁ e₂ e₃ A (Fintype.equivFin J j)
    (Sum.elim (Sum.elim (c j) fun p => x (j, p)) fun p => y ((j, p.1), p.2))
def def4 (x : J × Bool × L → F) (v : J × L → F) (p : J × Bool) (q : Bool × L) : F :=
  if q.1 = p.2 then x (p.1, q) else v (p.1, q.2)
def Fin2.eqGtOneDefPointOf (C : Fin2 π) (m : J × Bool → finBool R w → F) : (J × fn290 R) × boolOptionBoolFin R τ w → F :=
  fn142 e₁ e₂ e₃ c (C.u k) fun j q => m (j, q.1) q.2
def Fin2.pointOf (C : Fin2 π) (X : J × Bool → Bool × L → F) (r : J × Bool) (μ : finBool R w → F) : GroupRing :=
  if C.eq14 r = r then indic (μ = 0 ∧ ∀ i, X r (false, i) = X r (true, i))
  else ∏ b, A b (Sum.elim μ (X (cond b (C.eq14 r) r)))

def ElimNeZero : Prop := ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → ∀ j i, a j = 0 → θ (j, i) = 0

variable {A c}
lemma inr_eq_zero2 (h2 : ElimNeZero A) {g g' m x} (h : eqOneTrue A g g' m x ≠ 0) (j i) (t : m (.inl j) ≠ 1) :
    m (.inr (j, i)) = 0 := by
  rw [eqOneTrue, ← Sum.elim_comp_inl_inr m] at h
  have t : m (.inl j) = 0 := (eq_zero_or_eq_one _).resolve_right t
  split_ifs at h
  exacts [h2 _ _ _ _ h j i t, h2 _ _ _ _ h j i t, congrFun (aux517 h).1 (.inr (j, i))]

lemma eqOne_equivFin_eq_gt (hk : card J ≤ 2 ^ k) (h : Struct22 c π) (C : Fin2 π) (y : (J × fn290 R) × boolOptionBoolFin R τ w → F)
    (m : J → Bool × finBool R w → F) : (∀ j, EqOneAndPredTrue e₁ e₂ e₃ (Fintype.equivFin J j) (c j) (fun p => y ((j, p.1), p.2))
      (C.u k j) (m j)) ↔ y = fn142 e₁ e₂ e₃ c (C.u k) m := by
  refine ⟨fun n => funext fun p => (n p.1.1).1 (p.1.2, p.2), fun e j => ⟨fun p => congrFun e _, ?_, fun t p => ?_⟩⟩
  · simpa [funext (C.eq_cond_inv hk _ _)] using (C.fn225 C.a).2 rfl (π⁻¹ j)
  · simp [Fin2.u, (Equiv.symm_apply_eq π).2 (h.idle j t).symm]

theorem fn68 (hk : card J ≤ 2 ^ k) (h2 : ElimNeZero A) (h : Struct22 c π) (C : Fin2 π) (x y) :
    eq44 e₁ e₂ e₃ A c x y * eqGt12 y = ∑ v, ∑ m : J × Bool → finBool R w → F, indic (∀ p, m p = m (C.eq14 p)) *
      (indic (y = C.eqGtOneDefPointOf e₁ e₂ e₃ c m) *
        ∏ p, eqOneTrue A (indic (C.OneLtOne p.2 p.1)) (indic (C.OneLtOne p.2 (C.σ p.2 p.1))) (m p) (def4 x v p)) := by
  simp only [eq44, fn140, ← sum_prod_eq_prod, sum_mul]
  rw [Fintype.sum_eq_single (C.u k), ← eq_gt_eq_sum]
  swap
  · intro u hu
    refine sum_eq_zero fun v _ => sum_eq_zero fun m _ => by_contra fun n => hu ?_
    simp only [mul_eq_zero, not_or, fn144, prod_mul_distrib, prod_indic_eq_indic] at n
    have ok := aux517 n.1.1
    obtain rfl : y = fn142 e₁ e₂ e₃ c u m := funext fun p => (ok p.1.1).1 (p.1.2, p.2)
    exact eq586 e₁ e₂ e₃ h C (fun j => (ok j).2.1) (fun j => (ok j).2.2) n.2
  refine sum_congr rfl fun v _ => (eq_gt_one _).trans (sum_congr rfl fun m _ => ?_)
  simp only [fn144, prod_mul_distrib, prod_indic_eq_indic, Sum.elim_inl, Sum.elim_inr, eqOne_equivFin_eq_gt e₁ e₂ e₃ hk h C, C.some_eq_indic_oneLt hk,
    Fintype.prod_prod_type, Bool.cond_true, Bool.cond_false]
  rw [mul_comm]
  change eqGt12 y * (indic (y = C.eqGtOneDefPointOf e₁ e₂ e₃ c m) * ∏ j, ∏ s, eqOneTrue A _ _ (m (j, s)) (def4 x v (j, s))) = _
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  obtain rfl := aux517 (left_ne_zero_of_mul z)
  refine (eqGt_eq_indic_eq e₁ e₂ e₃ hk h C _ fun s y j i t => inr_eq_zero2 h2 (prod_ne_zero_iff.1 (prod_ne_zero_iff.1
    (right_ne_zero_of_mul z) y (mem_univ _)) s (mem_univ _)) j i t).trans (indic_eq_indic ?_)
  exact ⟨fun H p => funext (H p.2 p.1), fun H s y => congrFun (H (y, s))⟩

lemma prod_bool_eqOne_indic (C : Fin2 π) (μ : C.Struct41 → finBool R w → F) (X : J × Bool → Bool × L → F) :
    ∏ p : J × Bool, eqOneTrue A (indic (C.OneLtOne p.2 p.1)) (indic (C.OneLtOne p.2 (C.σ p.2 p.1))) (μ (C.rep p)) (X p) =
      ∏ r : C.Struct41, C.pointOf A X r (μ r) := by
  rw [prod_pair C.eq_and_eq_imp_not_oneLt_one]
  refine prod_congr (by ext; simp) fun r _ => ?_
  rw [C.rep_eq_rep, C.rep_one_eq, Fin2.pointOf]
  by_cases n : C.eq14 r = r
  · simp [eqOneTrue, n, (C.eq_iff_one_eq_one _).1 n, r.2, funext_iff (α := L)]
  · have := (C.oneLt_iff_not_oneLt (mt (C.eq_iff_one_eq_one _).2 n)).2 r.2
    simp only [n, ite_false, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
    simp [eqOneTrue, Fin2.eq14, r.2, this, mul_comm]

theorem eqGt_eq_gt_rep (hk : card J ≤ 2 ^ k) (h2 : ElimNeZero A) (h : Struct22 c π) (C : Fin2 π) (x)
    (G : ((J × fn290 R) × boolOptionBoolFin R τ w → F) → GroupRing) : ∑ y, G y * (eq44 e₁ e₂ e₃ A c x y * eqGt12 y) =
      ∑ v, ∑ μ : C.Struct41 → finBool R w → F, G (C.eqGtOneDefPointOf e₁ e₂ e₃ c fun p => μ (C.rep p)) *
        ∏ r : C.Struct41, C.pointOf A (def4 x v) r (μ r) := by
  simp only [fn68 e₁ e₂ e₃ hk h2 h C, C.eq_gt_rep, prod_bool_eqOne_indic, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun v _ => sum_comm.trans (sum_congr rfl fun μ _ => ?_))
  simp only [mul_left_comm (G _), sum_indic_eq_mul_eq2]

lemma eq_and_eq_eqGt (hk : card J ≤ 2 ^ k) (h2 : ElimNeZero A) (h : Struct22 c π) (C : Fin2 π) {x y}
    (n : eq44 e₁ e₂ e₃ A c x y * eqGt12 y ≠ 0) :
    ∃ m : J × Bool → finBool R w → F, (∀ p, m p = m (C.eq14 p)) ∧ y = C.eqGtOneDefPointOf e₁ e₂ e₃ c m := by
  rw [fn68 e₁ e₂ e₃ hk h2 h C] at n
  obtain ⟨v, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨m, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  exact ⟨m, aux517 (left_ne_zero_of_mul n), aux517 (left_ne_zero_of_mul (right_ne_zero_of_mul n))⟩

lemma indic_false_eq_true (C : Fin2 π) (x : J × Bool × L → F) :
    (indic (∀ y i, x (y, false, i) = x (π y, true, i)) : GroupRing) =
      ∑ v, indic (∀ p i, def4 x v p (false, i) = def4 x v (C.eq14 p) (true, i)) := by
  simp only [Prod.forall, Bool.forall_bool, forall_and, def4, Fin2.eq14, ← C.comp, ite_true, ite_false,
    Bool.false_eq_true, Bool.true_eq_false]
  exact (sum_indic_eq_indic2 (fun v h y i => (h.1 y i).trans (h.2 _ i)) fun h => ⟨fun p => x (C.σ false p.1, false, p.2),
    ⟨fun y i => by simp [C.inv], fun y i => by simpa [C.inv] using h (C.σ false y) i⟩, fun v h =>
    funext fun p => by simpa [C.inv] using (h.1 (C.σ false p.1) p.2).symm⟩).symm

end
end CoreLib.Counting.HeightTransfer
