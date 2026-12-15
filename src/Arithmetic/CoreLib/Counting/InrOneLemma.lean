module

public import Arithmetic.CoreLib.Counting.InlEqIndic
public import Arithmetic.CoreLib.Counting.AndSupportedBetweenAddOneAnd

@[expose] public section

namespace CoreLib.Counting.boolImpGrid
open Finset NSExistsFinsetLe Classical
open W (F)
open Comp (Unary)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {R J K M A ι Λ : Type} {D i w s : ℕ}

lemma indic_eq_one_iff3 {p : Prop} : (indic p : F) = 1 ↔ p := by by_cases q : p <;> simp [q]
lemma indic_eq_zero_iff {p : Prop} : (indic p : F) = 0 ↔ ¬ p := by by_cases q : p <;> simp [q]

def elimEqGtIndicEq (t : Tri) (e : J → R) : Bool ⊕ R → F := Sum.elim (fun c => indic (t = some c)) fun r => indic (∃ j, e j = r)

lemma inlEq_elimEq_iff_eq {t t' : Tri} {e : J → R} : InlEqIndic (elimEqGtIndicEq t e) t' ↔ t = t' := by
  refine ⟨fun h => ?_, fun h c => h ▸ rfl⟩
  have k : ∀ c, t = some c ↔ t' = some c := fun c => by
    rw [← indic_eq_one_iff3 (p := t = some c), ← indic_eq_one_iff3 (p := t' = some c), ← h c]; rfl
  rcases t with _ | c
  · rcases t' with _ | c
    exacts [rfl, (k c).2 rfl]
  · exact ((k c).1 rfl).symm
lemma eq595 {J' : Type} {t t' : Tri} {e : J → R} {e' : J' → R} (h : elimEqGtIndicEq t e = elimEqGtIndicEq t' e') : t = t' :=
  (inlEq_elimEq_iff_eq (e := e)).1 (by rw [h]; exact inlEq_elimEq_iff_eq.2 rfl)
lemma elimEq_none_eq_zero (e : J → R) : fn94 (elimEqGtIndicEq none e) = 0 := by simp [fn94, wt, elimEqGtIndicEq]
lemma elimEq_some_eq_one (b : Bool) (e : J → R) : fn94 (elimEqGtIndicEq (some b) e) = 1 := by
  simp [fn94, wt, elimEqGtIndicEq, indic_eq_one_iff3, filter_eq]
lemma elimEq_eq_elimEq_add [Fintype R] [Fintype J] (t : Tri) {e : J → R} (he : e.Injective) :
    wt (elimEqGtIndicEq t e) = fn94 (elimEqGtIndicEq t e) + card J := by
  have : #{r | ∃ j, e j = r} = card J := by
    rw [← card_univ, ← card_image_of_injective univ he]; congr 1; ext; simp
  rw [fn94, wt, wt, ← this, card_filter, card_filter, card_filter, Fintype.sum_sum_type]
  simp only [elimEqGtIndicEq, Sum.elim_inr, indic_eq_one_iff3]

def Pred25 (a : Bool ⊕ R → F) (θ : (Bool ⊕ R) × Fin w → F) : Prop := ∀ q, a q.1 = 0 ∨ q.1.isLeft → θ q = 0

lemma andSupported_add_card_mul [Fintype R] {a : (ι → F) → Bool ⊕ R → F} {θ : (ι → F) → (Bool ⊕ R) × Fin w → F} (ha : ∀ k, Unary (a · k))
    (hθ : ∀ k, Unary (θ · k)) : AndSupportedBetweenAddOneAnd D i ((2 + card R) * w) fun z => indic (Pred25 (a z) (θ z)) :=
  .andSupported_eq_gt_indic ((card_mul_eq_gt fun q => one_eq_gt_indic (ha q.1) (hθ q) (hθ q) fun a b _ => a = 0 ∨ q.1.isLeft → b = 0).mono (by simp)
    fun _ => rfl)

def inrOneLemma (e : J → R) (θ : (Bool ⊕ R) × Fin w → F) (q : J × Fin w) : F := θ (.inr (e q.1), q.2)

lemma sum_indic_pred_elimEq [Fintype R] [Fintype J] (t : Tri) {e : J → R} (he : e.Injective) (H : (J × Fin w → F) → GroupRing) :
    ∑ θ, indic (Pred25 (elimEqGtIndicEq t e) θ) * H (inrOneLemma e θ) = ∑ z, H z := by
  rw [← indic_not_exists_eq 0 (fun q : J × Fin w => ((.inr (e q.1), q.2) : (Bool ⊕ R) × Fin w))
    fun q q' h => Prod.ext (he (by simpa using congrArg Prod.fst h)) (Prod.ext_iff.1 h).2]
  refine sum_congr rfl fun θ _ => congrArg (· * _) (indic_eq_indic (forall_congr' ?_))
  rintro ⟨c | r, k⟩ <;> simp [elimEqGtIndicEq, indic_eq_zero_iff]

def zero4 [Fintype M] (maskOneDef : M → K → F) (a : K → F) (B : M → GroupRing) : GroupRing := ∑ m, indic (a = maskOneDef m) * B m

section
variable [Fintype M] {maskOneDef : M → K → F} {a : K → F} {B : M → GroupRing}
lemma zero_maskOne_eq (h : maskOneDef.Injective) (m : M) : zero4 maskOneDef (maskOneDef m) B = B m := by
  simp only [zero4, h.eq_iff, sum_indic_eq_indic]
lemma eq_maskOne (h : zero4 maskOneDef a B ≠ 0) : ∃ m, a = maskOneDef m :=
  (exists_ne_zero_of_sum_ne_zero h).imp fun _ k => aux517 (left_ne_zero_of_mul k.2)
lemma andSupported_card_mul_card [Fintype K] {a : (ι → F) → K → F} {B : (ι → F) → M → GroupRing} (ha : ∀ k, Unary (a · k))
    (h : ∀ m, AndSupportedBetweenAddOneAnd D i s (B · m)) :
    AndSupportedBetweenAddOneAnd D i (card M * (card M + 11 + 10 * (card K + s)) + 11) fun z => zero4 maskOneDef (a z) (B z) :=
  .eqGtEqGt2 fun m => (AndSupportedBetweenAddOneAnd.andSupported_eq_gt_indic ((card_mul_eq_gt fun k => one_eq_gt_indic (ha k) (ha k) (ha k) fun u _ _ => u = maskOneDef m k).mono (by simp)
    fun _ => indic_eq_indic funext_iff.symm)).mul (h m)
lemma sum_eq_sum_maskOne [Fintype K] (h : maskOneDef.Injective) {f : (K → F) → GroupRing} (hf : ∀ a, f a ≠ 0 → ∃ m, a = maskOneDef m) :
    ∑ a, f a = ∑ m, f (maskOneDef m) :=
  (Fintype.sum_of_injective maskOneDef h _ _ (fun a ha => by_contra fun k => ha ((hf a k).imp fun _ => Eq.symm))
    fun _ => rfl).symm
end

lemma sum_indic_eq_sum {n : ℕ} (t : Tri) (f : Fin n → GroupRing) (g : Bool → GroupRing) :
    ∑ c, indic (none = t) * f c + ∑ b, indic (some b = t) * g b = t.elim (∑ c, f c) g := by
  rcases t with _ | _ | _ <;> simp

section
variable {sd : Λ → Bool} {b : ℝ}
lemma cutOutInWeight_add_card_eq [Fintype A] {T : (A → F) → (Λ → F) → GroupRing} (h : ∀ u, CutOutInWeight sd b (T u)) :
    CutOutInWeight sd (b + card A) fun x => ∑ u, T u x := CutOutInWeight.eq33 (by simp) h
lemma cutOutInWeight_zero_eq_gt (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (T : (A → F) → GroupRing) :
    CutOutInWeight sd 0 fun x => T fun a => x (r a) := .loc2 p fun _ _ h => congrArg T (funext fun a => h _ (hr a))
lemma cutOutInWeight_zero_eq_gt_eq_gt_eq {A' : Type} (r : A → Λ) (r' : A' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (hr' : ∀ a, sd (r' a) = p)
    (T : (A → F) → (A' → F) → GroupRing) : CutOutInWeight sd 0 fun x => T (fun a => x (r a)) fun a => x (r' a) :=
  .loc2 p fun _ _ h => congrArg₂ T (funext fun a => h _ (hr a)) (funext fun a => h _ (hr' a))
lemma cutOutInWeight_zero_eq_gt2 {A' A'' : Type} (r : A → Λ) (r' : A' → Λ) (r'' : A'' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p)
    (hr' : ∀ a, sd (r' a) = p) (h6 : ∀ a, sd (r'' a) = p) (T : (A → F) → (A' → F) → (A'' → F) → GroupRing) :
    CutOutInWeight sd 0 fun x => T (fun a => x (r a)) (fun a => x (r' a)) fun a => x (r'' a) :=
  .loc2 p fun _ _ h => congr (congrArg₂ T (funext fun a => h _ (hr a)) (funext fun a => h _ (hr' a)))
    (funext fun a => h _ (h6 a))
lemma cutOutInWeight_card_eq_gt [Fintype A] (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) {T : (A → F) → (Λ → F) → GroupRing}
    (h : ∀ u, CutOutInWeight sd 0 (T u)) : CutOutInWeight sd (card A) fun x => T (fun a => x (r a)) x :=
  ((cutOutInWeight_add_card_eq fun u => (cutOutInWeight_zero_eq_gt r p hr fun v => indic (u = v)).mul (h u)).mono (by simp)).congr fun x =>
    (sum_indic_eq_mul_eq2 _ (T · x)).symm
end

end
end CoreLib.Counting.boolImpGrid
