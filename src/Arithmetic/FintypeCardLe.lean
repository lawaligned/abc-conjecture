import Arithmetic.NSFactPrimeField.CoeffZeroNeZero
import Arithmetic.ComputableEqGt

section

namespace Arithmetic2
open NSFactPrimeField

def mulPowMulAddDef (s : ℕ) (f3 kf : ℕ → ℕ) (d t : ℕ) : ℕ := mulPowMulAddOne d (mulAddMulPowAdd d t) s (eq24 s d t) (f3 (eq24 s d t)) (kf (eq24 s d t))

def FintypeCardLe2 (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → IntCriterion ι κ φ n s k (B k) (B k)
def FactPrimeTheoremMono (s : ℕ) (f3 kf : ℕ → ℕ) : Prop := ∀ l, FactPrimeFieldInfiniteCharP s l (f3 l) (kf l)

theorem IntCriterion.mono {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : IntCriterion ι κ φ n s k J₀ Q) (tendstoAtTop : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : IntCriterion ι κ φ n s k J₁ Q₁ := by
  intro J z ρ u g τ γ M h1 h2 h3 h4 h5 x2
  have h6 : ∀ {f : MvPolynomial ι ℤ}, SmallPoly k Q₁ J f → SmallPoly k Q J f := fun hf =>
    ⟨hf.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (zero_le_logPlus2 _)).trans (hf.2 a)⟩
  exact h J z ρ u g τ γ M ((Nat.cast_le.2 tendstoAtTop).trans h1) h2 (fun i => ⟨h6 (h3 i).1, (h3 i).2⟩)
    (fun j hj => ⟨fun f => ⟨h6 ((h4 j hj).1 f).1, ((h4 j hj).1 f).2⟩, (h4 j hj).2⟩) h5 x2

end Arithmetic2
