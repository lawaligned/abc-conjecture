module

public import Arithmetic.CoreLib.Counting.SupportedBetween
public import Support.NSExistsFinsetLe.CentralizerRangeEq
public import Support.Comp.InvFunEncodeLemma

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
noncomputable section
variable {K X V W ι α : Type} [CommRing K]

def indic (p : Prop) : K := if p then 1 else 0
lemma indic_eq_one_prj (p : Prop) [Decidable p] : (indic p : K) = if p then 1 else 0 := by
  unfold indic; congr
@[simp] lemma indic_true_eq_one : (indic True : K) = 1 := by simp [indic]
@[simp] lemma indic_false_eq_zero : (indic False : K) = 0 := by simp [indic]
lemma indic_mul_indic_eq_indic_and (p q : Prop) : (indic p * indic q : K) = indic (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [*]
lemma indic_eq_zero {p : Prop} (h : ¬ p) : (indic p : K) = 0 := by simp [h]
lemma indic_eq_one {p : Prop} (h : p) : (indic p : K) = 1 := by simp [h]
lemma indic_eq_indic {p q : Prop} (h : p ↔ q) : (indic p : K) = indic q := by rw [propext h]
lemma aux517 {p : Prop} (h : (indic p : K) ≠ 0) : p := by by_contra hp; simp [hp] at h
variable [Fintype X] [Fintype V] [Fintype W]
lemma prod_indic_eq_indic (p : X → Prop) : (∏ i, indic (p i) : K) = indic (∀ i, p i) := by
  simp only [indic_eq_one_prj, prod_boole]; congr 1; simp
@[simp] lemma sum_indic_eq_indic (a : X) (f : X → K) : ∑ i, indic (a = i) * f i = f a := by simp [indic_eq_one_prj]
@[simp] lemma sum_indic_eq_mul_eq2 (a : X) (f : X → K) : ∑ i, indic (i = a) * f i = f a := by simp [indic_eq_one_prj]
lemma sum_indic_eq_indic2 [Fintype α] {Q : α → Prop} {p : Prop} (h1 : ∀ a, Q a → p)
    (h2 : p → ∃! a, Q a) : ∑ a, (indic (Q a) : K) = indic p := by
  by_cases hp : p
  · obtain ⟨a, ha, hu⟩ := h2 hp
    rw [Fintype.sum_eq_single a fun b hb => by simp [mt (hu b) hb]]; simp [*]
  · simp [hp, fun a => mt (h1 a) hp]
lemma sum_prod_eq_prod {X : V → Type} [∀ v, Fintype (X v)] (F : ∀ v, X v → K) :
    ∑ y : ∀ v, X v, ∏ v, F v (y v) = ∏ v, ∑ y, F v y := (Fintype.prod_sum F).symm
lemma prod_eq_gt_eq {U : ι → Type} [Fintype ι] [∀ i, Fintype (U i)] (F : ∀ i, (U i → W) → K) :
    ∑ u : (Σ i, U i) → W, ∏ i, F i (fun j => u ⟨i, j⟩) = ∏ i, ∑ u, F i u := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piCurry fun _ _ => W) _ _ fun _ => rfl
lemma sum_eq_eq {U U' : Type} [Fintype U] [Fintype U'] (F : (U ⊕ U' → W) → K) :
    ∑ u, F u = ∑ u, ∑ v, F (Sum.elim u v) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ W).symm _ _ fun _ => rfl).symm
lemma indic_not_exists_eq {Y A : Type} [Fintype Y] [Fintype A] (d : A) (pl : X → Y) (hp : pl.Injective)
    (F : (X → A) → K) :
    ∑ a : Y → A, indic (∀ y, (¬ ∃ x, pl x = y) → a y = d) * F (fun x => a (pl x)) = ∑ a, F a := by
  refine (Fintype.sum_of_injective (fun a => Function.extend pl a fun _ => d) (fun a b h => ?_)
    _ _ (fun a ha => ?_) fun a => ?_).symm
  · ext x; simpa [hp.extend_apply] using congrFun h (pl x)
  · by_contra h6
    refine ha ⟨fun x => a (pl x), funext fun y => ?_⟩
    by_cases hy : ∃ x, pl x = y
    · obtain ⟨x, rfl⟩ := hy; exact hp.extend_apply ..
    · exact (Function.extend_apply' _ _ _ hy).trans (aux517 (left_ne_zero_of_mul h6) y hy).symm
  · rw [indic_eq_indic (iff_true_intro fun y hy => Function.extend_apply' _ _ _ hy)]
    simp [hp.extend_apply]
lemma eq_gt_one {S Λ : Type} [Fintype S] [Fintype Λ] (F : (X → S × Λ → W) → K) :
    ∑ a, F a = ∑ a : X × S → Λ → W, F fun x l => a (x, l.1) l.2 :=
  Fintype.sum_equiv ⟨fun a y l => a y.1 (y.2, l), fun a x l => a (x, l.1) l.2, fun _ => rfl,
    fun _ => rfl⟩ _ _ fun _ => rfl
lemma eq_gt_eq_sum {A B : Type} [Fintype A] [Fintype B] (f : (A → B → V) → K) :
    ∑ u : A × B → V, f (fun a b => u (a, b)) = ∑ u, f u := (Equiv.curry A B V).sum_comp f

def ExistsSignTypeEq (w : K) : Prop := ∃ s : SignType, w = s
lemma ExistsSignTypeEq.indic (p : Prop) : ExistsSignTypeEq (indic p : K) := by
  by_cases h : p
  exacts [⟨1, by simp [h]⟩, ⟨0, by simp [h]⟩]
lemma ExistsSignTypeEq.one_one : ExistsSignTypeEq (1 : K) := ⟨1, by simp⟩
lemma ExistsSignTypeEq.trivObj : ExistsSignTypeEq (0 : K) := ⟨0, by simp⟩
lemma ExistsSignTypeEq.existsSign_sub_one : ExistsSignTypeEq (-1 : K) := ⟨-1, by simp⟩
lemma ExistsSignTypeEq.coe (s : SignType) : ExistsSignTypeEq (s : K) := ⟨s, rfl⟩
lemma ExistsSignTypeEq.mul {a b : K} (h : ExistsSignTypeEq a) (h' : ExistsSignTypeEq b) : ExistsSignTypeEq (a * b) :=
  let ⟨s, e⟩ := h; let ⟨t, e'⟩ := h'; ⟨s * t, by simp [e, e']⟩
lemma ExistsSignTypeEq.aux5 {f : X → K} (h : ∀ i, ExistsSignTypeEq (f i)) : ExistsSignTypeEq (∏ i, f i) :=
  Finset.prod_induction _ _ (fun _ _ => ExistsSignTypeEq.mul) ExistsSignTypeEq.one_one fun i _ => h i
lemma ExistsSignTypeEq.aux220 {p : Prop} {_ : Decidable p} {a b : K} (h : ExistsSignTypeEq a) (h' : ExistsSignTypeEq b) : ExistsSignTypeEq (if p then a else b) := by
  split_ifs <;> assumption
macro "tac_intros" : tactic => `(tactic| (intros; repeat' first
  | exact ExistsSignTypeEq.indic _ | exact ExistsSignTypeEq.one_one | exact ExistsSignTypeEq.trivObj | exact ExistsSignTypeEq.existsSign_sub_one | exact ExistsSignTypeEq.coe _ | assumption
  | apply ExistsSignTypeEq.aux220 | apply ExistsSignTypeEq.mul))
end
end CoreLib.Counting
