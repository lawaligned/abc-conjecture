module

public import Arithmetic.CoreLib.Counting.FinOptionFin
public import Arithmetic.CoreLib.Counting.MulCardAddOneEqGtIndic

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

abbrev Grid (x w : ℕ) := Fin x × Fin w
def condZeroOne (v : Fin 4) (b : Bool) : Fin 4 := cond b (![2, 3, 3, 2] v) (![0, 0, 1, 1] v)

def elimSumFin {x w : ℕ} (A : Fin (x + 1) → Fin 4 → (Fin w ⊕ Grid x w ⊕ Bool × Grid (x + 1) w → F) → GroupRing)
    (G : Bool → (Fin 4 × Grid x w → F) → GroupRing) (X : Fin 4 × Grid x w → F) (s : Tri) : GroupRing :=
  s.elim (∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → Grid (x + 1) w → F,
    ∏ v, A c v (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (condZeroOne v p.1) p.2))) fun b => G b X

def ExistsFinAdd [Val] (D i : ℕ) (p : AbbrevTriEq) (x w s : ℕ) : Prop :=
  ∃ (A : Fin (x + 1) → Fin 4 → (Fin w ⊕ Grid x w ⊕ Bool × Grid (x + 1) w → F) → GroupRing)
    (G : Bool → (Fin 4 × Grid x w → F) → GroupRing), (∀ c v, fn163 s (A c v)) ∧ (∀ b, fn163 s (G b)) ∧
    (∀ c v y, SupportedBetween i (i + 1) (A c v y) ∧ nrm D (A c v y) ≤ 2 ^ (2 * s)) ∧
    (∀ b y, nrm D (G b y) ≤ 2 ^ (2 * s)) ∧
    (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → (∀ k, y (.inl k) = y' (.inl k)) → c = c') ∧
    (∀ c v y, A c v y ≠ 0 → ∀ b j, (j.1.1 < c.1 ↔ b = true) → y (.inr (.inr (b, j))) = 0) ∧
    ∀ X, Struct6 D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j)) (elimSumFin A G X)

def mulDivAdd (K x C C' β w : ℕ) : AbbrevTriEq := ⟨C * w / 32, (C + β) * x * w, C' * w / 32, K * w * dimOf w⟩

def AbsLeAddMulAnd (x K C C' β n : ℕ) (φ : (Fin (8 * n + 8) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + β) * n : ℕ)) ∧ ∀ (V : Val) (D i w x' : ℕ), V.Struct57 i φ → (C + C' + β) * n ≤ D →
    n ∣ w → 48 * n ≤ w → x' ≤ x → ExistsFinAdd D i (mulDivAdd K x C C' β w) x' w (K * w * dimOf w)

end
end CoreLib.Counting
