import Arithmetic.V.EffectiveForm.Tangent
import Arithmetic.NSExistsComputableAnd.ExistsFintypeDecidableDef
import Arithmetic.ExplicitBounds.NSDominates.InfiniteInfinitePlaceLe
import Arithmetic.V.EffectiveForm.AlgOfSize

noncomputable section

namespace ExplicitBounds2.NSAddCardAdd

open Arithmetic2.V.EffectiveForm AbcStatement2 _root_.NumberField Height MvPolynomial Module

def FintypeFintypeImp (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
      Arithmetic2.V.EffectiveForm.Tangent ρ x v → Exceptional (e g) (x ∘ .inl) ∨
        ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
          (∀ w, Arithmetic2.V.EffectiveForm.eqGtDiv x v (a w) ≠ 0) → (∀ w, Arithmetic2.V.EffectiveForm.eqGtDiv x v (b w) ≠ 0) →
          Arithmetic2.V.sumInfinitePlaceMult (Arithmetic2.V.EffectiveForm.eqGtDiv x v) (fun I s => x (I s)) a b ≤
            (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
              C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def LeImpField15 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F),
    Exceptional (e g) x ∨
      logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
        (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
          Arithmetic2.V.NS414.logNorm w) + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def LeImpFinAddOne (e K : ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded2 (e g) H ∧
        eval (Fin.init a) H = 0) ∨
      ∀ i, |(a i : ℝ)| ≤ K g * (naturalRadical2 (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ)

def MvPolynomialOptionFin (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N →
    Bounded2 g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 →
      aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded2 (e g) H ∧
          aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def PairFinImp4 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (𝒞 : Arithmetic2.V.NS414.FinImpFin P m k f) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    Arithmetic2.V.EffectiveForm.AddLeAnd g P T → Arithmetic2.V.EffectiveForm.AddDenLe g 𝒞 → (∀ i, Bounded2 g (p i)) →
    (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y →
      Exceptional (e g) (y ∘ T) ∨
        logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.sumHeightOneSpectrumExists y +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
            C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end ExplicitBounds2.NSAddCardAdd
