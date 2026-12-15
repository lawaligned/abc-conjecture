module

public import Arithmetic.CoreLib.Counting.Lemmas3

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
variable [Val]

def InlEqIndic {R : Type} (a : Bool ⊕ R → F) (s : Tri) : Prop := ∀ c, a (.inl c) = indic (s = some c)
def fn94 {R : Type} (a : Bool ⊕ R → F) : ℕ := wt fun c => a (.inl c)

def ExistsBoolImpBoolFin (D i : ℕ) (p : AbbrevTriEq) (x x' w s : ℕ) : Prop :=
  ∃ A : Bool → (((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × Grid x' w → F) → GroupRing,
  (∀ b, fn163 s (A b)) ∧ (∀ b y, SupportedBetween i (i + 1) (A b y) ∧ nrm D (A b y) ≤ 2 ^ (2 * s)) ∧
  (∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → (∀ j k, a j = 0 → θ (j, k) = 0) ∧ fn94 a ≤ 1) ∧
  (∀ y : Bool × Bool × Grid x' w → F, Struct6 D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, indic (InlEqIndic a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))) ∧
  ∀ a, CutOutInWeight (fun q : Bool × Bool × Grid x' w => q.2.1) (2 * (x' * w) + 4 * w - wt a * w + (2 * x + 2) * w * fn94 a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))

abbrev Struct49 (x w : ℕ) := Bool × Σ c : Fin (x + 2), Grid c w
def ExistsBoolImp2 (D i : ℕ) (p : AbbrevTriEq) (x w s : ℕ) : Prop :=
  ∃ A : Bool → ((((Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2)) ⊕ (Bool ⊕ Fin (x + 1)) × Fin w) ⊕
    (Grid x w ⊕ Struct49 x w) ⊕ Bool × Grid x w → F) → GroupRing,
  (∀ b, fn163 s (A b)) ∧ (∀ b y, SupportedBetween i (i + 1) (A b y) ∧ nrm D (A b y) ≤ 2 ^ (2 * s)) ∧
  (∀ u y t t', A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))) ∧
  (∀ b a m θ y σ t, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
    (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
    (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ fn94 a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * fn94 a) ∧
  (∀ (y : Bool → Grid x w → F) t, Struct6 D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st =>
    ∑ a, indic (InlEqIndic a st) * ∑ m, ∑ θ, ∑ σ,
      ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))) ∧
  ∀ h a m, CutOutInWeight (Sum.elim (fun q : Bool × (Grid x w ⊕ Struct49 x w) => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h)
      fun q : Bool × Grid x w => q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))

end
end CoreLib.Counting
