import Arithmetic.ExplicitBounds.Zero.FieldNumberFieldField
import Arithmetic.ExplicitBounds.Zero.MonotoneAndAddPow

section

noncomputable section
namespace ExplicitBounds2.NS393.NSFieldAlgebraMv
open Arithmetic2 MvPolynomial Arithmetic2.V.EffectiveForm NS393.Zero4
open Fintype (card)

def fn9 {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (x : ι → K) (t : Fin s → K) :
    ι ⊕ Option (Fin s) → MvPolynomial ι K :=
  Sum.elim X fun o => o.elim (∑ l, C (x l) * X l) fun i => C (t i)

def elimEqGt2 {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (μ : ι → ℕ) (x : ι → K)
    (t : Fin s → K) :
    ι ⊕ Option (Fin s) → K :=
  Sum.elim (fun l => (μ l : K)) fun o => o.elim (∑ l, (μ l : K) * x l) t

variable (a : ℕ) (G : ℕ → ℕ)

def FieldCharZeroFieldAlgebraFintype : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [CharZero F] [Field K]
    [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
  (∀ i, Bounded2 g (ρ i)) → Not_memAevalEq (Finset.univ.map e)
      (fun i => NSAlgOfSize.NSAndJumpOne.subst c (ρ i)) x →
    ∃ P : MvPolynomial (γ ⊕ (ι ⊕ Option (Fin s))) ℤ, Bounded2 (G g) P ∧ NSAlgOfSize.NSAndJumpOne.subst
        c P ≠ 0 ∧
      aeval (fn9 x (x ∘ e)) (NSAlgOfSize.NSAndJumpOne.subst c P) = 0

def FieldCharZeroField : Prop := ∀ (s : ℕ) (F K ι : Type) [Field F] [CharZero F] [Field K]
    [Algebra F K] [Fintype ι]
  (W : MvPolynomial (ι ⊕ Option (Fin s)) F) (x : ι → K) (t : Fin s → K), W ≠ 0 →
      AlgebraicIndependent F t →
  aeval (fn9 x t) W = 0 → ∃ (V : MvPolynomial (ι ⊕ Option (Fin s)) F) (μ : ι → ℕ), V ∣ W ∧
    (∃ α, V.coeff α = 1) ∧ (∀ l, μ l ≤ W.totalDegree) ∧ aeval (elimEqGt2 μ x t) V = 0 ∧
    aeval (elimEqGt2 μ x t) (pderiv (.inr none) V) ≠ 0 ∧
    ∀ l, x l * aeval (elimEqGt2 μ x t) (pderiv (.inr none) V) =
        -aeval (elimEqGt2 μ x t) (pderiv (.inl l) V)

def FieldAlgebraMvPolynomial : Prop := ∀ (s : ℕ) (F K : Type) [Field F] [Field K] [Algebra F K]
  (W : MvPolynomial (Option (Fin s)) F) (ϑ : K) (t : Fin s → K), W ≠ 0 → AlgebraicIndependent F t →
  aeval (fun o : Option (Fin s) => o.elim ϑ t) W = 0 → ∃ V :
    MvPolynomial (Option (Fin s)) F, V ∣ W ∧ (∃ α, V.coeff α = 1) ∧
        aeval (fun o : Option (Fin s) => o.elim ϑ t) V = 0 ∧ 0 < V.degreeOf none ∧
    ∀ b : Polynomial (MvPolynomial (Fin s) F), b.natDegree < V.degreeOf none →
      b.eval₂ (aeval t).toRingHom ϑ = 0 → b = 0

def ImpFieldCharImp : Prop := ∀ a G, MonotoneAndAddPow a G → FieldCharZeroAlgebra a G → FieldCharZeroFieldAlgebraFintype a G^[2]

end ExplicitBounds2.NS393.NSFieldAlgebraMv
