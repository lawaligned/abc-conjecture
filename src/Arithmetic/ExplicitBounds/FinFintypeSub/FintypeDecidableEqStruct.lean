import Arithmetic.ExplicitBounds.FinFintypeSub.MulAddMulAddFinFintype

section

noncomputable section
namespace ExplicitBounds2.NS393.FinFintypeSub
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm NS393.Zero4 NS393.NSAddLePow
open Fintype (card)

def ImpFintypeFieldImpMvPolynomial : Prop := MvPolynomialLeImp →
    ∀ (g e : ℕ) (τ Ψ K : Type) [Fintype Ψ] [Field K] (w : τ → K)
  (q : Ψ → K) (P Q : MvPolynomial (τ ⊕ Ψ) ℤ), (∀ f, QuotOfSize e w (q f)) → Bounded2 g P →
      Bounded2 g Q →
  aeval (Sum.elim w q) Q ≠ 0 →
    QuotOfSize (2 * (g + 1) * (card Ψ * e + 1)) w (aeval (Sum.elim w q) P / aeval (Sum.elim w q) Q)

def ImpFintypeField : Prop := MvPolynomialLeImp →
    ∀ (g e : ℕ) (τ Ψ K S : Type) [Fintype Ψ] [Field K] [CommRing S]
  (y : τ → K) (w : τ → S) (num den : Ψ → MvPolynomial τ ℤ) (q : Ψ → K) (q' : Ψ → S),
  (∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f)) →
      (∀ f, aeval y (den f) ≠ 0 ∧ aeval y (den f) * q f = aeval y (num f)) →
  (∀ f, IsUnit (aeval w (den f)) ∧ aeval w (den f) * q' f = aeval w (num f)) →
  MvPolynomialBounded2Imp (2 * (g + 1) * (card Ψ * e + 1)) y w → MvPolynomialBounded2Imp g (Sum.elim y q) (Sum.elim w q')

def ImpFintypeImp2 : Prop := MvPolynomialLeImp → ∀ (g : ℕ) (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Field K]
    (w : τ → K)
  (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (y : ι → K),
      (∀ i j, Bounded2 g (M i j)) →
  (∀ i, Bounded2 g (b i)) → (∀ u : ι → K, (∀ i, ∑ j, aeval w (M i j) * u j = 0) → u = 0) →
  (∀ i, ∑ j, aeval w (M i j) * y j = aeval w (b i)) → ∀ j,
      QuotOfSize ((card ι + 1) * (g + card ι + 1)) w (y j)

def FintypeDecidableEqFintypeImp2 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : FintypeImpFin σ r)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ), 𝓛.Pred13 g →
      𝓛.Pred7 x V A →
  ∀ l, (∀ i, QuotOfSize (addOneMulAddDef (card σ + r) g) (Sum.elim 𝓛.c x) (V i l)) ∧
    ∀ k, QuotOfSize (addOneMulAddDef (card σ + r) g) (Sum.elim 𝓛.c x) (A k l)

def FintypeDecidableEqStruct : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ)
    (κ : Struct7 σ s s' r)
  (S S' : Type) [CommRing S] [CommRing S'] (f : S →+* S') (z : ImpFinImpFinImp (σ ⊕ Fin r) s s' r' S),
  (∀ i, κ.leadDefEq (z.map f) i = f (κ.leadDefEq z i)) ∧ κ.eqEq16 (z.map f) = f (κ.eqEq16 z) ∧
    (∀ i, κ.fn22 (z.map f) i = Prod.map f (Prod.map f id) (κ.fn22 z i)) ∧
    κ.mul2 (z.map f) D W l' = Prod.map f (Prod.map f id) (κ.mul2 z D W l')

def MvPolynomialImpFintype : Prop := MvPolynomialLeImp → ∀ (σ : Type) [Fintype σ] [DecidableEq σ]
    (s s' r r' D W l' : ℕ)
  (κ : Struct7 σ s s' r), s' ≤ card σ → κ.Eq14 W →
  let z := eqGtInlEqGt (σ ⊕ Fin r) s s' r'
  let b := addMulAdd4 (card σ + r) W D l'
  (∀ i, Bounded2 b (κ.leadDefEq z i)) ∧ Bounded2 b (κ.eqEq16 z) ∧
    (∀ i, Bounded2 b (κ.fn22 z i).1 ∧ Bounded2 b (κ.fn22 z i).2.1) ∧
    Bounded2 b (κ.mul2 z D W l').1 ∧ Bounded2 b (κ.mul2 z D W l').2.1

def FintypeDecidableEqStructAbsFinite : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ),
  {κ : Struct7 σ s s' r | κ.Eq14 W}.Finite ∧
    Set.ncard {κ : Struct7 σ s s' r | κ.Eq14 W} ≤ mulAddOne3 (card σ + r) s' W

def FintypeDecidableEqMatrix : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ)
    (A : Matrix (Fin s') σ ℚ)
  (ν : Matrix (Fin r') σ ℚ), (∀ z : σ → ℚ, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j =>
      Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def MvPolynomialImpImpFintype : Prop := MvPolynomialLeImp → ImpFintypeImp2 → FintypeDecidableEqFintypeImp2

end ExplicitBounds2.NS393.FinFintypeSub
