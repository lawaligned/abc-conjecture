import Arithmetic.ExplicitBounds.Zero.FieldNumberFieldField
import Arithmetic.ExplicitBounds.NSAddLePow.ExistsFinImpMvPolynomialFin

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V MvPolynomial _root_.AbcStatement2 Arithmetic2.V.EffectiveForm NS393.NSAddLePow
open Fintype (card)

structure FintypeImpFin (σ : Type) (r : ℕ) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  c : γ → ℚ
  s : ℕ
  e : Fin s ↪ σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ
  ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ

attribute [instance] FintypeImpFin.fintype

namespace FintypeImpFin
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : FintypeImpFin σ r)

def Pred13 (g : ℕ) : Prop := card 𝓛.γ ≤ g ∧ (∀ i, Bounded2 g (𝓛.R i)) ∧ ∀ i, Bounded2 g (𝓛.ρ i)

def height2 : ℝ := 1 + ∑ k, ht (𝓛.c k)

def SumFieldPderiv (x v : σ ⊕ Fin r → ℚ) : Prop :=
  ∀ i, ∑ l, field3 𝓛.c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure Pred7 (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) :
    Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, field3 𝓛.c x (𝓛.ρ i) = 0
  aevalEqGtEq : aeval x (eqGt fun i => NSAlgOfSize.NSAndJumpOne.subst 𝓛.c (𝓛.ρ i)) ≠ 0
  etale : Not_memAevalEq (Finset.univ.map 𝓛.e)
      (fun i => NSAlgOfSize.NSAndJumpOne.subst 𝓛.c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, 𝓛.SumFieldPderiv x (V i)
  inlEqOneZero : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  sumFieldAnd : ∀ k, 𝓛.SumFieldPderiv x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, field3 𝓛.c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k
        (.inl l) = 0

def Pred14 {r' : ℕ} (x : σ ⊕ Fin r → ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
    (Λ : ℝ) : Prop :=
  (∀ b, 𝓛.SumFieldPderiv x (ν b)) ∧ (∀ z : σ → ℚ, ∃ y y', ∀ i, z i =
    (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧ ∃ m₀ m₁ : ℕ, 0 < m₀ ∧ 0 < m₁ ∧
      Real.log (m₀ * m₁) ≤ Λ ∧ ∀ w, ∃ B : Fin 𝓛.s → σ ⊕ Fin r, (A.submatrix id B).det ≠ 0 ∧ ∀ b y,
        (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) → ∀ l,
            NSFieldCharZero2.elimAbsEq w (m₀ * ((ν b + Matrix.vecMul y A) l / x l)) ≤ w.elim (m₀ * m₁ : ℝ)
                fun _ => 1

def ExistsFintypeImpMatrixFin (x : σ ⊕ Fin r → ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (g : ℕ)
    (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → ℚ) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ),
    card γ' ≤ g ∧ (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧
        (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) ∧ 𝓛.Pred14 x A ν Λ
end FintypeImpFin

variable (a : ℕ) (G : ℕ → ℕ)

def FintypeDecidableEqFintypeImpFinImp : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : FintypeImpFin σ r)
    (K k δ l y g Q : ℕ)
  (x : σ ⊕ Fin r → ℚ) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, (NSAlgOfSize.NSAndJumpOne.subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10
      * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.Pred13 g → 𝓛.Pred7 x V A →
      𝓛.ExistsFintypeImpMatrixFin x A g Λ →
  (Q + 2) ^ G g * (𝓛.height2 + Λ) ≤ J → ∑ l, Height.logHeight₁ (x l) ≤ K * J →
    ExistsFinsetPrimes x V (J / k) → ExistsMvPolynomialNeZeroAnd (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

end ExplicitBounds2.NS393.Zero4
