import Arithmetic.PlaneModel.AlgebraicNumbers
import Arithmetic.VarTEqGt.FieldNumberFieldFinrank

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

structure Struct21 (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers2 Ω] where
  t : Ω
  transcendental : Transcendental AlgebraicNumbers2 t
  finite : FiniteDimensional AlgebraicNumbers2⟮t⟯ Ω
  d : Derivation AlgebraicNumbers2 Ω Ω
  eqOne4 : d t = 1

namespace Struct21
variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers2 Ω] (C : Struct21 Ω)

def finrankAlgebraicNumbers2Def : ℕ := finrank AlgebraicNumbers2⟮C.t⟯ Ω
def Over (v : Place2 Ω) (b : AlgebraicNumbers2) (e : ℕ) : Prop :=
  0 < e ∧ v.1 (C.t - algebraMap AlgebraicNumbers2 Ω b) = exp (-e : ℤ)
def Place2OneLt : Prop := ∀ v : Place2 Ω, 1 < v.1 C.t → v.1 C.t = exp (1 : ℤ)
def IsIntegralAdjoinAlgebraicNumbers2 (s : Ω) : Prop := IsIntegral (Algebra.adjoin AlgebraicNumbers2 {C.t}) s ∧ AlgebraicNumbers2⟮C.t, s⟯ = ⊤ ∧
  ∀ v b e, C.Over v b e → 2 ≤ e → v.1 (C.d s) = exp (e - 1 : ℤ)
def fn8 (ρ : Ω) (N M : ℕ) (w : Ω) : Ω :=
  ((List.range N).flatMap fun e => (List.range M).map fun i => (e + 1, M - i)).foldl
    (fun u (p : ℕ × ℕ) => p.1 * ρ * C.d u + p.2 * C.d ρ * u) w
end Struct21

section Model
variable {K : Type} [Field K] [NumberField K]

def Sized (P : (𝓞 K)[X][X]) (n : ℕ) (Λ : ℝ) : Prop :=
  P.natDegree ≤ n ∧ ∀ i, (P.coeff i).natDegree ≤ n ∧
  ∀ j, Real.log (max 1 (house (((P.coeff i).coeff j : 𝓞 K) : K))) ≤ Λ

def value2 {L : Type} [Field L] (φ : K →+* L) (t y : L) (P : (𝓞 K)[X][X]) : L :=
  P.eval₂ (eval₂RingHom (φ.comp (algebraMap (𝓞 K) K)) t) y

variable (K) in
structure Struct30 (δ : ℕ) (Λ : ℝ) where
  g : (𝓞 K)[X][X]
  B : (𝓞 K)[X][X]
  Δ : (𝓞 K)[X]
  R : (𝓞 K)[X]
  monic : g.Monic
  degree : g.natDegree ≤ δ
  weight : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i)
  dvdMulDerivative : g ∣ B * derivative g - C Δ
  ne_zero : Δ ≠ 0
  separable : (R.map (algebraMap (𝓞 K) K)).Separable
  zeros : ∃ n, Δ.map (algebraMap (𝓞 K) K) ∣ R.map (algebraMap (𝓞 K) K) ^ n
  sized : Sized g (2 * δ ^ 3) Λ ∧ Sized B (2 * δ ^ 3) Λ ∧ Sized (C Δ) (2 * δ ^ 3) Λ ∧
      Sized (C R) (2 * δ ^ 3) Λ

def Struct30.Pred5 {δ : ℕ} {Λ : ℝ} (M : Struct30 K δ Λ) (i : K →+* AlgebraicNumbers2) {Ω : Type} [Field Ω]
    [Algebra AlgebraicNumbers2 Ω] (C : Struct21 Ω)
    (y : Ω) : Prop :=
  value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) C.t y M.g = 0 ∧ AlgebraicNumbers2⟮C.t, y⟯ = ⊤ ∧ C.finrankAlgebraicNumbers2Def = M.g.natDegree
end Model

def FieldAlgebraAlgebraicNumbers2 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers2 Ω] (C : Struct21 Ω),
  (∀ v : Place2 Ω, v.1 C.t ≤ 1 → ∃ b e, C.Over v b e) ∧ (∀ v b e, C.Over v b e → e ≤ C.finrankAlgebraicNumbers2Def) ∧
  (∀ b, {v | ∃ e, C.Over v b e}.encard ≤ C.finrankAlgebraicNumbers2Def) ∧
  ∀ w : Ω, (∀ v : Place2 Ω, v.1 C.t ≤ 1 → v.1 w ≤ 1) → IsIntegral (Algebra.adjoin AlgebraicNumbers2 {C.t}) w

def FieldAlgebraAlgebraicNumbers2_2 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers2 Ω] (C : Struct21 Ω) (v : Place2 Ω)
    (b : AlgebraicNumbers2) (e : ℕ) (j : ℤ)
  (w : Ω), C.Over v b e → v.1 w = exp (-j) → v.1
      (e * (C.t - algebraMap AlgebraicNumbers2 Ω b) * C.d w - j * w) < v.1 w

def FieldAlgebraAlgebraicNumbers2StructPlace2 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers2 Ω] (C : Struct21 Ω) (v : Place2 Ω) (b : AlgebraicNumbers2)
    (e N M : ℕ)
  (R : AlgebraicNumbers2[X]) (w : Ω), C.Over v b e → e ≤ N → R.eval b = 0 → (derivative R).eval b ≠ 0 →
    (v.1 w ≤ exp (M : ℤ) → v.1 (C.fn8 (aeval C.t R) N M w) ≤ 1) ∧
    (v.1 w ≤ 1 → v.1 (C.fn8 (aeval C.t R) N M w) = v.1 w)
def FieldAlgebraImpFieldAlgebra : Prop := FieldAlgebraAlgebraicNumbers2_2 → FieldAlgebraAlgebraicNumbers2StructPlace2

def FieldNumberFieldStruct4 : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ : ℝ) (M : Struct30 K δ Λ)
    (i : K →+* AlgebraicNumbers2)
  (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers2 Ω] (C : Struct21 Ω) (y : Ω) (v : Place2 Ω) (b : AlgebraicNumbers2) (e : ℕ),
      M.Pred5 i C y →
    C.Over v b e → 2 ≤ e → value2 i b 0 (.C M.Δ) = 0 ∧ ∃ c : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers2,
      v.1 ((∑ p, c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) / value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) C.t y
          (.C M.Δ)) = exp (-1 : ℤ)

def FieldAlgebraAlgebraicNumbers2StructFinset : Prop := ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers2 Ω] (C : Struct21 Ω) (g : ℕ) (s : Ω)
    (S : Finset AlgebraicNumbers2), 2 ≤ g →
  Genus2 Ω g → C.Place2OneLt → C.IsIntegralAdjoinAlgebraicNumbers2 s → (∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S) →
    2 ≤ C.finrankAlgebraicNumbers2Def ∧ ∃ l ≤ S.card * C.finrankAlgebraicNumbers2Def, ∀ A B : AlgebraicNumbers2[X], B ≠ 0 →
      (Algebra.norm AlgebraicNumbers2⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
          2 * C.finrankAlgebraicNumbers2Def < B.natDegree

def FieldNumberFieldRingHom3 : Prop := ∀ (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers2) (Ω : Type) [Field Ω]
    [Algebra AlgebraicNumbers2 Ω]
  (C : Struct21 Ω) (s : Ω) (a l : ℕ) (G : (mvPolynomialFinSection K)[X]), 1 ≤ a → 2 ≤ C.finrankAlgebraicNumbers2Def → Covec a C.finrankAlgebraicNumbers2Def G →
      AlgebraicNumbers2⟮C.t, s⟯ = ⊤ →
    G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers2 Ω).comp i) ![1, C.t]) s = 0 →
    (∀ A B : AlgebraicNumbers2[X], B ≠ 0 → (Algebra.norm AlgebraicNumbers2⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B =
        aeval C.t A →
      2 * C.finrankAlgebraicNumbers2Def < B.natDegree) →
    Data2 a C.finrankAlgebraicNumbers2Def G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1))

def Pred17 : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers2)
    (G : MvPolynomial (Fin 2) K)
  (H : ℝ), G.totalDegree ≤ δ → HasLargeHeight2 (MvPolynomial.map i G) → (∀ m, AbcStatement2.ht (G.coeff m) ≤ H) →
    ∃ (M : Struct30 K δ ((δ * finrank ℚ K + 2) ^ 14 * (H + 1))) (Ω : Type) (_ : Field Ω)
        (_ : Algebra AlgebraicNumbers2 Ω) (C : Struct21 Ω)
      (y : Ω) (g : ℕ), M.Pred5 i C y ∧ C.Place2OneLt ∧ 2 ≤ g ∧ Genus2 Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcStatement2.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, value2 (RingHom.id K) t₀ y₀ M.g = 0 ∧ AbcStatement2.ht (P j) ≤
            (δ + 2) ^ 6 * (H + 1 + AbcStatement2.ht t₀)

def FieldNumberFieldStruct2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ L : ℝ) (M : Struct30 K δ Λ)
    (i : K →+* AlgebraicNumbers2)
  (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers2 Ω] (C : Struct21 Ω) (y : Ω) (A : (𝓞 K)[X][X]), M.Pred5 i C y →
    Sized A (2 * δ ^ 3) L → ∃ A' : (𝓞 K)[X][X], Sized A' (14 * δ ^ 8) (L + (δ + 2) ^ 10 * (Λ + 1)) ∧
      let ev := value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) C.t y
      C.fn8 (ev (.C M.R)) δ (2 * δ ^ 4) (ev A / ev (.C M.Δ)) =
          ev A' / ev (.C M.Δ) ^ (2 * δ ^ 5 + 1)

def FieldNumberFieldStruct3 : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ : ℝ) (M : Struct30 K δ Λ)
    (i : K →+* AlgebraicNumbers2)
  (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers2 Ω] (C : Struct21 Ω) (y : Ω), M.Pred5 i C y →
    ∃ A : (𝓞 K)[X][X], Sized A (14 * δ ^ 8) ((δ + 2) ^ 12 * (Λ + 1)) ∧
      let ev := value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) C.t y
      C.IsIntegralAdjoinAlgebraicNumbers2 (ev A / ev (.C M.Δ) ^ (2 * δ ^ 5 + 1))
def FieldAlgebraImpFieldAlgebraImpFieldAlgebra : Prop := FieldAlgebraAlgebraicNumbers2 → FieldAlgebraAlgebraicNumbers2_2 → FieldAlgebraAlgebraicNumbers2StructPlace2 → FieldNumberFieldStruct4 → FieldNumberFieldStruct2 →
    FieldNumberFieldStruct3

def FieldNumberFieldStructRingHom : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ m n : ℕ) (Λ L : ℝ)
    (M : Struct30 K δ Λ)
  (i : K →+* AlgebraicNumbers2) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers2 Ω] (C : Struct21 Ω) (y : Ω) (A : (𝓞 K)[X][X]),
      M.Pred5 i C y →
    Sized A m L → n ≤ m →
    let ev := value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) C.t y
    IsIntegral (Algebra.adjoin AlgebraicNumbers2 {C.t}) (ev A / ev (.C M.Δ) ^ n) →
    ∃ G : (mvPolynomialFinSection K)[X], Covec (2 * δ * m) C.finrankAlgebraicNumbers2Def G ∧ sumMemSupport6 G ≤ (m + δ + 2) ^ 14 * (L + Λ + 1) ∧
      G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers2 Ω).comp i) ![1, C.t])
          (ev A / ev (.C M.Δ) ^ n) = 0 ∧
      ∀ t₀ y₀ : K, value2 (RingHom.id K) t₀ y₀ M.g = 0 →
        AbcStatement2.ht t₀ ≤ Λ + 1 ∨ ∃ s₀ : K, G.eval₂ (MvPolynomial.eval ![1, t₀]) s₀ = 0

def FieldNumberFieldRingHomAlgebraicNumbers2 : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers2)
    (G : MvPolynomial (Fin 2) K)
  (H : ℝ), G.totalDegree ≤ δ → HasLargeHeight2 (MvPolynomial.map i G) → (∀ m, AbcStatement2.ht (G.coeff m) ≤ H) →
    ∃ N ≤ δ, ∃ (G' : (mvPolynomialFinSection K)[X]) (α β : K) (lam : mvPolynomialFinSection K), Data2 (28 * δ ^ 9) N G' α β lam ∧
      sumMemSupport6 G' + AbcStatement2.ht α + AbcStatement2.ht β + hP3 lam ≤ (δ * finrank ℚ K + 2) ^ 200 * (H + 1) ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcStatement2.ht (P j) ≤
          (δ * finrank ℚ K + 2) ^ 200 * (H + 1) ∨
        ∃ s t : K, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ AbcStatement2.ht (P j) ≤
            (δ + 2) ^ 6 * (H + 1 + AbcStatement2.ht t)
def PredImpFieldNumber : Prop :=
  Pred17 → FieldNumberFieldStruct4 → FieldNumberFieldStruct3 → FieldNumberFieldStructRingHom → FieldAlgebraAlgebraicNumbers2StructFinset → FieldNumberFieldRingHom3 → FieldNumberFieldRingHomAlgebraicNumbers2

end ExplicitBounds2.NSOneAlgebraMap
