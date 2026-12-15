import Arithmetic.ExplicitBounds.NSFieldCharZero.FieldCharZeroIntermediateFieldFieldChar
import Arithmetic.ExplicitBounds.NSAddCardAdd.AddCardAdd
import Arithmetic.ExplicitBounds.MvPolynomialFinPolynomial.ElimEqGt
import Arithmetic.V.EffectiveForm.Tangent

noncomputable section

namespace ExplicitBounds2.NSAddCardAdd.Field

open _root_.AbcStatement2 NumberField Height MvPolynomial Module
open Fintype (card)
open ExplicitBounds2.MvPolynomialFinPolynomial (DegreeLtDegree kerAevalMvPolynomial)

structure IndepAlgebraicIndependentBase (g : ℕ) (X : FieldCharZeroIntermediateField) {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = Arithmetic2.V.EffectiveForm.gen c
  top : Arithmetic2.V.EffectiveForm.gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, Arithmetic2.V.EffectiveForm.AlgOfSize g y (c j)) ∧ (∀ l, Arithmetic2.V.EffectiveForm.AlgOfSize g y (w l)) ∧
    ∀ i, Arithmetic2.V.EffectiveForm.AlgOfSize g y (X.T i)

def _root_.Arithmetic2.V.EffectiveForm.Field.CardLeAnd (g : ℕ) {τ K : Type} [Field K] (y : τ → K) (S : Finset K) : Prop :=
  S.card ≤ g ∧ ∀ x ∈ S, Arithmetic2.V.EffectiveForm.AlgOfSize g y x

variable (G : ℕ → ℕ)

def FintypeFieldCharZero : Prop :=
  ∀ (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
    (x : ι → F), Arithmetic2.V.EffectiveForm.Not_memAevalEq T ρ x → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K),
      Arithmetic2.V.EffectiveForm.gen w = ⊤ ∧ Arithmetic2.V.EffectiveForm.Specialises w x ∧ (∀ i ∉ T, aeval w (ρ i) = 0) ∧
        AlgebraicIndependent ℚ fun t : T => w t

def FintypeFieldFinset : Prop :=
  ∀ (ι K F : Type) [Fintype ι] [Field K] [Field F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
    (w : ι → K) (x : ι → F), Arithmetic2.V.EffectiveForm.Specialises w x → (∀ i ∉ T, aeval w (ρ i) = 0) →
      Arithmetic2.V.EffectiveForm.Not_memAevalEq T ρ x → Arithmetic2.V.EffectiveForm.Not_memAevalEq T ρ w

def _root_.Arithmetic2.V.EffectiveForm.Field.FintypeDecidableEqFintype4 : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    [CharZero F] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : FintypeFinsetImp σ) (x : σ ⊕ ν → F)
    (v : σ → σ ⊕ ν → F) (c : S.γ → F),
    card (σ ⊕ ν) ≤ g → (∀ i, Arithmetic2.V.EffectiveForm.Bounded2 g (ρ i)) → S.CardLeAndBounded2And g →
        Arithmetic2.V.EffectiveForm.Tangent ρ x v →
        S.NotMemAndNotMem c (x ∘ .inl) →
      ∃ (X : FieldCharZeroIntermediateField) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (T : Fin X.s ≃ S.T),
        (∀ i, X.T i = x' (.inl (T i))) ∧
          IndepAlgebraicIndependentBase (G g) X (S.elimEqGtEqGt c' (x' ∘ .inl)) c' x' ∧
          Arithmetic2.V.EffectiveForm.Specialises (Sum.elim c' x') (Sum.elim c x) ∧ ∀ i, aeval x' (ρ i) = 0

def FintypeDecidableEqFintype6 : Prop :=
  ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K] [CharZero K]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K), Arithmetic2.V.EffectiveForm.gen x = ⊤ →
      (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
        AlgebraicIndependent ℚ (x ∘ .inl) →
          ∃ field2 : Basis σ K (Derivation ℚ K K), Arithmetic2.V.EffectiveForm.Tangent ρ x fun s l => field2 s (x l)

def _root_.Arithmetic2.V.EffectiveForm.Field.FieldCharFintypeImp6 : Prop :=
  ∀ (E : Arithmetic2.V.EffectiveForm.FieldCharZeroFintype) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (𝒢 : Finset E.K),
    E.fn2 g w → Arithmetic2.V.EffectiveForm.gen w = ⊤ → Arithmetic2.V.EffectiveForm.Field.CardLeAnd g E.y 𝒢 →
      ∃ h : MvPolynomial ι ℤ, Arithmetic2.V.EffectiveForm.Bounded2 (G g) h ∧ aeval w h ≠ 0 ∧
      ∀ (F : Type) [Field F] (w' : ι → F), Arithmetic2.V.EffectiveForm.Specialises w w' → aeval w' h ≠ 0 →
        ∃ z : Arithmetic2.V.Def E.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧ ∀ l, w l ∈ z.A ∧ z.val (w l) = w' l

def FieldCharFintypeImpFinsetImp : Prop :=
  ∀ (E : Arithmetic2.V.EffectiveForm.FieldCharZeroFintype) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (S : Finset E.K),
    E.fn2 g w → Arithmetic2.V.EffectiveForm.Field.CardLeAnd g E.y S → (∀ f ∈ S, f ∈ Arithmetic2.V.EffectiveForm.gen w) → ∃ 𝒢 : Finset E.K,
        Arithmetic2.V.EffectiveForm.Field.CardLeAnd (G g) E.y 𝒢 ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : Arithmetic2.V.Def E.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
        ∀ f ∈ S, ht (z.val f) ≤ G g * (1 + ∑ l, ht (z.val (w l)))

def FieldCharFintypeImpDerivationIndepAlgebraic : Prop :=
  ∀ (g : ℕ) (X : FieldCharZeroIntermediateField) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (D : Derivation ℚ X.K X.K),
      IndepAlgebraicIndependentBase g X y c w →
      (∀ j, Arithmetic2.V.EffectiveForm.AlgOfSize g y (D (c j))) → (∀ i, Arithmetic2.V.EffectiveForm.AlgOfSize g y (D (X.T i))) →
        ∀ x, Arithmetic2.V.EffectiveForm.AlgOfSize g y x → Arithmetic2.V.EffectiveForm.AlgOfSize (G g) y (D x)

def FieldCharFintypeImp2 : Prop :=
  ∀ (g : ℕ) (X : FieldCharZeroIntermediateField) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), IndepAlgebraicIndependentBase g X y c w →
      ∃ (ϑ : X.K) (W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), Arithmetic2.V.EffectiveForm.AlgOfSize (G g) y ϑ ∧
        Arithmetic2.V.EffectiveForm.NatDegreeLeAndBounded2Coeff (G g) W ∧ W.Monic ∧ field8 c X.T ϑ W = 0 ∧
        field8 c X.T ϑ (Polynomial.derivative W) ≠ 0 ∧
        DegreeLtDegree c X.T ϑ W ∧
        ∀ g' ≥ g, ∀ x : X.K, Arithmetic2.V.EffectiveForm.AlgOfSize g' y x → ∃ q a,
          Arithmetic2.V.EffectiveForm.Bounded2 (G g') q ∧ Arithmetic2.V.EffectiveForm.NatDegreeLeAndBounded2Coeff (G g') a ∧
          field3 c X.T q ≠ 0 ∧ field3 c X.T q * x = field8 c X.T ϑ a

def FieldCharFintypeImp5 : Prop :=
  ∀ (g : ℕ) (X : FieldCharZeroIntermediateField) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), IndepAlgebraicIndependentBase g X y c w →
      ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
        (∀ i, Arithmetic2.V.EffectiveForm.AlgOfSize g y (η i) ∧ Arithmetic2.V.EffectiveForm.AlgOfSize g y (η' i)) →
        eqGtDivDet X.D η ≠ 0 → eqGtDivDet X.D η' ≠ 0 → (∀ i ≠ i₀, η' i = η i) →
          ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, Arithmetic2.V.EffectiveForm.Bounded2 (G g) P ∧
            field3 c (fun o => o.elim (η' i₀) η) P = 0 ∧
            field3 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
            field3 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
            eqGtDivDet X.D η' * η' i₀ * field3 c
                (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
              -(eqGtDivDet X.D η * η i₀ *
                field3 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def FieldCharZeroLtImpFintype : Prop :=
  ∀ (X : FieldCharZeroIntermediateField), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
    (∀ β, eqGtDivDet X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K)
      (root : B') (par : B' → B') (rk : B' → ℕ) (pos : B' → Fin X.s),
      card B' ≤ 1 + (X.s + 1) * card B ∧ (∀ β i, η β i = X.T i ∨ ∃ β' i', η β i = ξ β' i') ∧
        η root = X.T ∧ eqGtDivDet X.D X.T * ∏ i, X.T i = 1 ∧
        (∀ β, eqGtDivDet X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
        (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
        ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def FieldCharFintypeImp : Prop :=
  ∀ (g : ℕ) (X : FieldCharZeroIntermediateField) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), IndepAlgebraicIndependentBase g X y c w → 0 < X.s →
    ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K), card B ≤ g →
      (∀ β i, Arithmetic2.V.EffectiveForm.AlgOfSize g y (ξ β i)) → (∀ β, eqGtDivDet X.D (ξ β) ≠ 0) →
        ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : NSEq.MvPolynomialFinPolynomial γ X.s Φ B')
          (ϑ : X.K) (v : Φ → X.K), AddCardAdd (G g) 𝓜 ∧ Arithmetic2.V.EffectiveForm.AlgOfSize (G g) y ϑ ∧
          (∀ f, Arithmetic2.V.EffectiveForm.AlgOfSize (G g) y (v f)) ∧ CommRingImpFin 𝓜 (kerAevalMvPolynomial c) ∧
          ExistsCommRingImp 𝓜 (kerAevalMvPolynomial c) ∧ field3 c X.T 𝓜.dl ≠ 0 ∧
          field8 c X.T ϑ 𝓜.W = 0 ∧
          (∀ f, field3 c X.T 𝓜.dl * v f = field8 c X.T ϑ (𝓜.el f)) ∧
          (∀ β', v (𝓜.field27 β') * eqGtDivDet X.D (v ∘ 𝓜.fr β') = 1) ∧
          ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def FieldCharFintypeImpIndepAlgebraicImp : Prop :=
  ∀ (g : ℕ) (X : FieldCharZeroIntermediateField) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), IndepAlgebraicIndependentBase g X y c w → 0 < X.s →
    ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K), card B ≤ g →
      (∀ β i, Arithmetic2.V.EffectiveForm.AlgOfSize g y (ξ β i)) → (∀ β, eqGtDivDet X.D (ξ β) ≠ 0) →
        ∃ 𝒢 : Finset X.K, Arithmetic2.V.EffectiveForm.Field.CardLeAnd (G g) y 𝒢 ∧
          ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ →
          C ≤ g₁ → ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ),
            g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r → ∀ (z : Arithmetic2.V.Def X.K F) (J : ℝ),
              (∀ f ∈ 𝒢, f ∈ z.A) →
              G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g₂ * ht (z.val (c j)) ≤ J) →
              (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
                δ * finrank ℚ F * J ≤
                  Arithmetic2.V.sumInfinitePlaceMult
                      (fun β => z.val (eqGtDivDet X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
                  ExplicitBounds2.ExistsMvPolynomialNeZeroAnd (G g₁) (r * J) fun i => z.val (X.T i)

def FieldCharFintypeImpEqGen : Prop :=
  ∀ (X : FieldCharZeroIntermediateField) (γ : Type) [Fintype γ] (c : γ → X.K), X.κ = Arithmetic2.V.EffectiveForm.gen c →
    ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG →
    ∀ (ι : K₀ →+* X.K) (n : ℕ) (field2 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀),
      X.T = ι ∘ T₀ → ∃ (k m : ℕ) (e : Fin k ⊕ Fin X.s ≃ Fin n)
        (δ : Fin k → Derivation ℚ X.K X.K) (ψ : X.K) (j : Fin m → γ), ψ ≠ 0 ∧
        IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T) ∧
        (∀ a, NSFieldCharZero3.MemDefIntermediateField X.κ (δ a) ∧ (∀ i, δ a (X.T i) = 0) ∧
          ∀ b, δ a (c (j b)) = 0 ∨ δ a (c (j b)) = 1) ∧
        ∀ u : Fin n → K₀,
          NSFieldCharZero3.eqGtDivDet (Sum.elim δ X.D) (ι ∘ u ∘ e) = ψ * ι (NSFieldCharZero3.eqGtDivDet field2 u)

def FieldCharFintypeImpAlgOfSizeImp : Prop :=
  ∀ (E : Arithmetic2.V.EffectiveForm.FieldCharZeroFintype) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K)
    (ρ : E.K), E.fn2 g c → E.fn2 g y → Arithmetic2.V.EffectiveForm.AlgOfSize g E.y ρ →
      IsIntegral (Algebra.adjoin (Arithmetic2.V.EffectiveForm.gen c) (Set.range y)) ρ →
        ∃ S : Finset E.K, Arithmetic2.V.EffectiveForm.Field.CardLeAnd (G g) E.y S ∧ (∀ a ∈ S, a ∈ Arithmetic2.V.EffectiveForm.gen c) ∧
          ∀ (F : Type) [Field F] (z : Arithmetic2.V.Def E.K F), (∀ a ∈ S, a ∈ z.A) → (∀ i, y i ∈ z.A) →
            ρ ∈ z.A → ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ a ∈ S, w (z.val a) ≤ μ) →
              (∀ i, w (z.val (y i)) ≤ 1) →
                w (z.val ρ) ≤ G g * μ ∧ (IsNonarchimedean w → w (z.val ρ) ≤ μ)

def FieldCharFintypeImp3 : Prop :=
  ∀ (g : ℕ) (X : FieldCharZeroIntermediateField) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
    (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), IndepAlgebraicIndependentBase g X y c w →
    ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG →
    ∀ (ι : K₀ →+* X.K) (n : ℕ) (field2 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀),
      X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
        (∀ a i, Arithmetic2.V.EffectiveForm.AlgOfSize g y (ι (u a i))) →
        (∀ a, eqGtDivDet field2 (u a) ≠ 0 ∧ Arithmetic2.V.EffectiveForm.AlgOfSize g y (ι (eqGtDivDet field2 (u a)))) →
          ∃ (ψ : X.K) (S 𝒢 : Finset X.K), Arithmetic2.V.EffectiveForm.Field.CardLeAnd (G g) y 𝒢 ∧
            (∀ a ∈ S, a ∈ X.κ) ∧ S ⊆ 𝒢 ∧
            ∀ (F : Type) [Field F] (z : Arithmetic2.V.Def X.K F), (∀ f ∈ 𝒢, f ∈ z.A) → z.val ψ ≠ 0 ∧
              ∀ (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m → (∀ a ∈ S, w (z.val a) ≤ m) →
                ∀ a, ∃ e : Fin X.s → Fin n, z.val (eqGtDivDet X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
                  w (z.val ψ * z.val (ι (eqGtDivDet field2 (u a)))) ≤
                    G g * m * w (z.val (eqGtDivDet X.D (ι ∘ u a ∘ e))) ∧
                  (IsNonarchimedean w →
                    w (z.val ψ * z.val (ι (eqGtDivDet field2 (u a)))) ≤
                      m * w (z.val (eqGtDivDet X.D (ι ∘ u a ∘ e))))

def FieldCharFintypeImp4 : Prop :=
  ∀ (g : ℕ) (X : FieldCharZeroIntermediateField) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
    (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), IndepAlgebraicIndependentBase g X y c w →
    ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG →
    ∀ (ι : K₀ →+* X.K) (n : ℕ) (field2 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀),
      X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
        (∀ a i, Arithmetic2.V.EffectiveForm.AlgOfSize g y (ι (u a i))) →
        (∀ a, eqGtDivDet field2 (u a) ≠ 0 ∧ Arithmetic2.V.EffectiveForm.AlgOfSize g y (ι (eqGtDivDet field2 (u a)))) →
          ∃ 𝒢 : Finset X.K, Arithmetic2.V.EffectiveForm.Field.CardLeAnd (G g) y 𝒢 ∧
            ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' →
              1 ≤ g' * r → ∀ (z : Arithmetic2.V.Def X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
                G g' * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
                (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b,
                  finrank ℚ F * J ≤ (g + 1) * Arithmetic2.V.sumInfinitePlaceMult
                      (fun β => z.val (ι (eqGtDivDet field2 (u β))))
                    (fun β i => z.val (ι (u β i))) a b →
                    ExplicitBounds2.ExistsMvPolynomialNeZeroAnd (G g) (r * J) fun i => z.val (X.T i)

end ExplicitBounds2.NSAddCardAdd.Field
