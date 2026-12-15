module

public import Arithmetic.CoreLib.Counting.EqAddFinAbbrev
public import Arithmetic.CoreLib.Counting.EqGtInlAddEqGtInr

@[expose] public section

namespace CoreLib.Counting.NSBoolImpGrid
open Finset NSExistsFinsetLe Classical
open W (F)
open Comp (Unary)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i : ℕ} {p : AbbrevTriEq} {J finAbbrevEq : Type} [Fintype J] [Fintype finAbbrevEq] (A : boolImpGrid x w)

def BoolImpGrid (D i : ℕ) (p : AbbrevTriEq) : Prop := ∀ (y : Bool → Grid x w → F) t,
  Struct6 D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st => ∑ a, indic (InlEqIndic a st) * ∑ m, ∑ θ, ∑ σ,
    ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))
abbrev fn236 (b : Bool) : eqAddFinAbbrev x w ⊕ Struct49 x w := .inl (.inl (.inl (.inl b)))
def indicMulIndic (c : J → Bool ⊕ finAbbrevEq → F) (y : J → Grid x w → F) (t : J → Bool × Grid x w → F) (v : J → eqAddFinAbbrev x w ⊕ Struct49 x w → F) : GroupRing :=
  indic (one8 c) * (indic (∀ j, v j = v (eq14 c j)) *
    ∏ j, eq12 A (c j) (fun k => v j (.inl k)) (fun k => v j (.inr k)) (y j) (t j))

variable {A}
lemma sum_indic_eq_sum {R : Type} {a : Bool ⊕ R → F} (h : fn94 a ≤ 1) (k : Bool → ℕ) :
    ∑ st : Tri, indic ((fun c => if st = some c then 1 else 0) = k) * indic (InlEqIndic a st) =
      (indic ((fun c => if a (.inl c) = 1 then 1 else 0) = k) : GroupRing) := by
  obtain ⟨s, hs⟩ : ∃ s : Tri, ∀ c, a (.inl c) = 1 ↔ s = some c := by
    simp only [fn94, eq_sum_eq_one, Fintype.sum_bool] at h
    by_cases h0 : a (.inl false) = 1 <;> by_cases h1 : a (.inl true) = 1
    · simp [h0, h1] at h
    exacts [⟨some false, by simp [h0, h1]⟩, ⟨some true, by simp [h0, h1]⟩, ⟨none, by simp [h0, h1]⟩]
  have e : ∀ st, InlEqIndic a st ↔ st = s := fun st => by
    refine ⟨fun o => ?_, fun o c => by rw [o, ← indic_eq_indic (hs c), indic_eq_one_eq2]⟩
    have o' : ∀ c, s = some c ↔ st = some c := fun c => by rw [← hs, o c, indic_eq_one_iff]
    rcases st with _ | b
    · rcases s with _ | b
      exacts [rfl, (o' b).1 rfl]
    · exact ((o' b).2 rfl).symm
  simp only [e, hs, mul_comm _ (indic (_ = s)), sum_indic_eq_mul_eq2]

lemma one_one3 (h0 : Eq17 A) (h1 : NeZeroImp A) (h2 : BoolImpGrid A D i p) (y y' : Grid x w → F) (t t' : Bool × Grid x w → F) :
    Exists2 D i p 1 0 (fun _ : Unit => indic (y = y') * indicFalseEq t * indicFalseEq t')
      (fun _ (v : eqAddFinAbbrev x w ⊕ Struct49 x w → F) =>
        A false (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y fun k => v (.inr k)) t)) *
        (A true (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y' fun k => v (.inr k)) t')) * indicFalseEq t'))
      fun _ v c => if v (fn236 c) = 1 then 1 else 0 := by
  refine (exists_add_eq_gt (m' := 0) (Exists2.one_one fun _ : Unit => h2 (cond · y' y) t) (fun _ => indicFalseEq t') (fun _ => (ExistsSignTypeEq.indic _).f670928)
    fun _ => by simpa [indicFalseEq] using nrm_indic_le_one _).congr (fun _ => by simp only [indicFalseEq, ← indic_mul_indic_eq_indic_and, cond]; ring) fun _ k => ?_
  simp only [sum_eq_sum_elim3, Sum.elim_inl, Sum.elim_inr, mul_sum, Fintype.prod_bool, cond, h0 _ _ t' t]
  simp only [sum_comm (s := (univ : Finset Tri))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => sum_congr rfl fun m _ => sum_congr rfl fun θ _ =>
    sum_congr rfl fun σ _ => ?_
  by_cases z : A false (Sum.elim (Sum.elim (Sum.elim (Sum.elim a a') m) θ) (Sum.elim (Sum.elim y σ) t)) = 0
  · simp only [z, mul_zero, zero_mul, sum_const_zero]
  refine (congrArg (· * _) (sum_indic_eq_sum (h1 _ _ _ _ _ _ _ z).2.2.2.1 k).symm).trans ?_
  rw [sum_mul]
  exact sum_congr rfl fun st _ => by ring

lemma exists_one_zero_unit (t : Bool × Grid x w → F) : Exists2 D i p 1 0 (fun _ : Unit => indicFalseEq t)
    (fun _ (v : eqAddFinAbbrev x w ⊕ Struct49 x w → F) => indic ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) * indicFalseEq t)
    fun _ v c => if v (fn236 c) = 1 then 1 else 0 := by
  refine ((Exists2.const (f := fun _ : Unit => indicFalseEq t) (m := 0) (fun _ => (ExistsSignTypeEq.indic _).f670928)
    fun _ => by simpa [indicFalseEq] using nrm_indic_le_one _).mono zero_le_one le_rfl).congr (fun _ => rfl) fun _ k => ?_
  have e : ∀ v : eqAddFinAbbrev x w ⊕ Struct49 x w → F, ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) ↔ v = 0 := fun v => by
    simp [funext_iff]
  simp only [e, mul_left_comm _ (indic (_ = (0 : eqAddFinAbbrev x w ⊕ Struct49 x w → F))), sum_indic_eq_mul_eq2]
  simp

lemma exists_card_zero_unit (h0 : Eq17 A) (h1 : NeZeroImp A) (h2 : BoolImpGrid A D i p) (c : J → Bool ⊕ finAbbrevEq → F) (y : J → Grid x w → F)
    (t : J → Bool × Grid x w → F) :
    Exists2 D i p (card J) 0 (fun _ : Unit => indic (one8 c ∧ ∀ i j, InlTrueEqOneAnd c i j → ∀ k, y i k = y j k) * ∏ j, indicFalseEq (t j))
      (fun _ => indicMulIndic A c y t) fun _ v b => wt fun j => v j (fn236 b) * c j (.inl false) := by
  by_cases fn94 : one8 c
  swap
  · exact exists7 (fun _ => by simp [fn94]) fun _ _ => by simp [indicMulIndic, fn94]
  have h := eqAnd c fn94
  let f := fun j (v : eqAddFinAbbrev x w ⊕ Struct49 x w → F) => eq12 A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j)
  let g := fun j => indic (c j (.inl true) = 1 → ∀ k, y j k = y (eq14 c j) k) * indicFalseEq (t j)
  have one : ∀ j : {j // Struct41 c j}, Exists2 D i p 1 0 (fun _ : Unit => g j * if eq14 c j = j then 1 else g (eq14 c j))
      (fun _ v => f j v * if eq14 c j = j then 1 else f (eq14 c j) v)
      fun _ v b => if v (fn236 b) = 1 then 1 else 0 := fun ⟨j, a⟩ => by
    by_cases n : eq14 c j = j
    · simpa only [f, g, eq12, n, inl_true_ne_one h n, ite_true, ite_false, mul_one, false_imp_iff, indic_true_eq_one, one_mul]
        using exists_one_zero_unit (t j)
    · have k := inl_true_eq_one_and_inl_false h n a
      refine (one_one3 h0 h1 h2 (y j) (y (eq14 c j)) (t j) (t (eq14 c j))).congr (fun _ => ?_) fun _ _ => ?_
      · simp only [g, n, k, ite_false, true_imp_iff, (h j).1, ← funext_iff (f := y _)]
        by_cases e : y j = y (eq14 c j) <;> simp [e]
      · simp only [f, eq12, n, k, ite_true, ite_false]
  refine exists6 (n := fun _ v b => ∑ j : {j // Struct41 c j}, if v j (fn236 b) = 1 then 1 else 0)
    (((Exists2.aux5 one).mono (by simpa using Fintype.card_subtype_le _) (by simp)).congr (fun _ => ?_) fun _ k => ?_)
    fun _ v z => funext fun b => ?_
  · rw [indic_eq_indic (and_iff_right fn94), eq_of_inlTrue_imp h, ← prod_indic_eq_indic, ← prod_mul_distrib, prod_pair (eq_and_eq_imp h)]
  · simp only [indicMulIndic, fn94, indic_true_eq_one, one_mul]
    exact mul_prod_div_mul (eq_and_eq_imp h) (fun v : {j // Struct41 c j} → eqAddFinAbbrev x w ⊕ Struct49 x w → F =>
      indic ((fun b => ∑ j, if v j (fn236 b) = 1 then 1 else 0) = k)) f
  · have z := fun j => (fn191 h1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul (right_ne_zero_of_mul z)) j
      (mem_univ _))).1.1
    rw [← sum_subtype (univ.filter (Struct41 c)) (by simp) fun j => if v j (fn236 b) = 1 then 1 else 0, sum_filter,
      eq_sum_eq_one]
    refine sum_congr rfl fun j _ => ?_
    by_cases a : v j (fn236 b) = 1
    · have := not_not.1 fun o => ne_one_iff_eq.2 (congrFun (z j o) (.inl (.inl b))) a
      simp [a, Struct41, this]
    · simp [ne_one_iff_eq.1 a]

end
end CoreLib.Counting.NSBoolImpGrid
