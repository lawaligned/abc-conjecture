import Arithmetic.V.NSFintypeDecidableEq.PairFinImp
import Arithmetic.ExplicitBounds.NSFieldCharZero.FamEqElimAbs
import Arithmetic.V.EffectiveForm.Count
import Arithmetic.ExplicitBounds.NSAddCardAdd.CardLeAnd
import Arithmetic.V.EffectiveForm.Tangent

noncomputable section
namespace ExplicitBounds2.NSAlgOfSize
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSFintypeDecidableEq2 _root_.AbcStatement2 NumberField MvPolynomial Module Matrix Arithmetic2.V.EffectiveForm
  NSFieldCharZero2
open NSFieldCharZero2.NSFamEqElim (fam)
open Fintype (card)

def MemNeZeroImpInv {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.Def K F) : Prop :=
  ∀ f ∈ z.A, z.val f ≠ 0 → f⁻¹ ∈ z.A

def AlgOfSizeImpMem (e : ℕ) {τ K F : Type} [Field K] [Field F] (y : τ → K)
    (z : Arithmetic2.V.Def K F) : Prop :=
  ∀ f, AlgOfSize e y f → f ∈ z.A

structure Struct7 : Type 1 extends FieldCharZeroIntermediateField where
  γ : Type
  ι : Type
  [arg57 : Fintype γ]
  [arg73 : Fintype ι]
  c : γ → K
  w : ι → K
  m : ℕ
  j : Fin m → γ
  z : Arithmetic2.V.Def K ℚ
  isLocal : MemNeZeroImpInv z
  mem : (∀ k, c k ∈ z.A) ∧ (∀ l, w l ∈ z.A) ∧ ∀ i, T i ∈ z.A

attribute [instance] Struct7.arg57 Struct7.arg73

def bound (Λ : ℝ) (w : Option Nat.Primes) : ℝ := w.elim (Real.exp Λ) fun _ => 1

def totalOf (E : Finset Nat.Primes) : ℝ := ∑ q ∈ E, Real.log (q : ℕ)

namespace Struct7
variable (X : Struct7)

def y : Fin X.m ⊕ Fin X.s → X.K := Sum.elim (X.c ∘ X.j) X.T

def Pred13 (g : ℕ) : Prop :=
  NSAddCardAdd.Field.IndepAlgebraicIndependentBase g X.toFieldCharZeroIntermediateField X.y X.c X.w

def LeMulAnd (g : ℕ) (J : ℝ) : Prop := (∀ l, ht (X.z.val (X.w l)) ≤ g * J) ∧ ∀ i,
    ht (X.z.val (X.T i)) ≤ g * J

def SmallPoly (N : ℕ) (J : ℝ) : Prop := N ≤ J ∧ ∀ k, N * ht (X.z.val (X.c k)) ≤ J

def ExceptionalCompOr (e : ℕ) (r : ℝ) : Prop := Exceptional e (X.z.val ∘ X.y) ∨ ExistsMvPolynomialNeZeroAnd e r (X.z.val
    ∘ X.T)

def PredAndLeMul (G : ℕ → ℕ) (g : ℕ) (J : ℝ) : Prop :=
  X.Pred13 g ∧ X.LeMulAnd g J ∧ ∃ g' ≥ g, X.SmallPoly (G g') J ∧ ¬ X.ExceptionalCompOr (G g) (J / (g' + 1))

def Struct59 (g e : ℕ) (J : ℝ) : Prop := X.Pred13 g ∧ X.LeMulAnd g J ∧ X.SmallPoly e J ∧ AlgOfSizeImpMem e X.y X.z

def Struct61 (g : ℕ) (Φ : Finset X.K) : Prop :=
  Arithmetic2.V.EffectiveForm.Field.CardLeAnd g X.y Φ ∧ (∀ f ∈ Φ, f ≠ 0) ∧ ∀ i, X.T i ∈ Φ ∧ 1 + X.T i ∈ Φ ∧ 1 +
      (X.T i)⁻¹ ∈ Φ

def MemEqZeroAndLinearIndependent (g : ℕ) {κ : Type} (v : κ → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v ∧ ∀ a i, AlgOfSize g X.y (v a (X.T i))

def MemEqAndMem (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  X.MemEqZeroAndLinearIndependent g v ∧ ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v)

def Pred27 (E : Finset Nat.Primes) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ E → NSFieldCharZero2.elimAbsEq w (X.z.val f) = 1

def row {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → ℚ :=
    fun a => X.z.val (v a f / f)

open Classical in
def famEqGt (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) : ℝ :=
  NSFieldCharZero2.fn23 (NSFieldCharZero2.NSFamEqElim.fam w)
      fun f : Φ => if X.Pred27 E w f then X.row v f else 0

def fn269 (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) : ℝ := ∑ᶠ w, Real.log (X.famEqGt E Φ v w)

def subSub (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.fn269 E Φ X.D - X.fn269 E Φ v

def ExistsMatrixFin (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (Λ : ℝ) : Prop :=
  ∃ e : Matrix (Fin r) (Fin r) ℚ, e.det ≠ 0 ∧
    ∀ w, ∀ f ∈ Φ, X.Pred27 E w f → ∀ a, NSFieldCharZero2.elimAbsEq w ((e *ᵥ X.row v f) a) ≤ bound Λ w

def ExistsFinImpNeZero (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (Λ : ℝ) : Prop :=
  ∃ θ : Fin r → ℚ, θ ≠ 0 ∧ ∀ w, ∃ (f : Fin r → X.K) (c : Fin r → ℚ),
    (∀ k, f k ∈ Φ ∧ X.Pred27 E w (f k) ∧ NSFieldCharZero2.elimAbsEq w (c k) ≤ bound (-Λ) w) ∧ eqGtDivDet v
        f ≠ 0 ∧
      ∀ a, θ a = ∑ k, c k * X.row v (f k) a

def ExistsFinImpAddEq (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  ∃ (b : ℕ) (t : Fin b → X.K), b + r = X.s ∧ AlgebraicIndependent X.κ t ∧
    (∀ k, AlgOfSize g X.y (t k)) ∧ ∀ a k, v a (t k) = 0

structure RingHomFinCoord (X X' : Struct7) where
  j : X.K →+* X'.K
  e : Fin X.s ↪ Fin X'.s
  coord : ∀ i, X'.T (e i) = j (X.T i)
  const : ∀ x ∈ X.κ, j x ∈ X'.κ
  size : ∀ g x, AlgOfSize g X.y x → AlgOfSize g X'.y (j x)
  val : ∀ x ∈ X.z.A, j x ∈ X'.z.A ∧ X'.z.val (j x) = X.z.val x

def RingHomFinCoord.ExistsImpEqAndDerivation {X X' : Struct7} (ε : RingHomFinCoord X X') {τ : Type} (ω : τ → ℚ) : Prop :=
  ∃ a : τ → X'.ι, (∀ t, X'.z.val (X'.w (a t)) = ω t) ∧ ∀ u : Derivation ℚ X'.K X'.K,
    (∀ x ∈ X'.κ, u x = 0) → (∀ x, u (ε.j x) = 0) → (∀ t, u (X'.w (a t)) = 0) → u = 0

def ExistsStructRingHom (G : ℕ → ℕ) {τ : Type} (ω : τ → ℚ) (g e : ℕ) (J : ℝ) : Prop :=
  ∃ (X' : Struct7) (ε : RingHomFinCoord X X') (g₁ : ℕ), ε.ExistsImpEqAndDerivation ω ∧ g ≤ g₁ ∧ g₁ ≤ e ∧ X'.PredAndLeMul G g₁ J
end Struct7

variable (G G' : ℕ → ℕ)

def ImpStructAnd : Prop := ∀ (G G' : ℕ → ℕ) (X : Struct7) (g g₁ k : ℕ) (J : ℝ), And3 G → g ≤ g₁ → g₁ ≤
  G^[k] g → (∀ b ≥ g, G^[k + 3] b ≤ G' b) → X.PredAndLeMul G' g J → X.PredAndLeMul G g₁ J

def StructImpStruct : Prop := ∀ (X : Struct7) (g : ℕ) (J : ℝ), (X.PredAndLeMul G g J → X.Struct59 g g J) ∧
  (X.Struct59 g (G g) J → ∀ f, AlgOfSize g X.y f → (f ≠ 0 → X.z.val f ≠ 0) ∧ ht (X.z.val f) ≤ G g *
      J ∧
    (f ∈ X.κ → ht (X.z.val f) ≤ G g * (1 + ∑ k, ht (X.z.val (X.c k)))))

def _root_.Arithmetic2.V.NSFintypeDecidableEq2.StructFintypeImp : Prop :=
  ∀ (X : Struct7) (g : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ), card τ ≤ g →
  (∀ t, ht (ω t) ≤ g * J) → X.PredAndLeMul G' g J → X.ExistsStructRingHom G ω g (G' g) J

def StructFinsetPrimes4 : Prop := ∀ (X : Struct7) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.Struct59 g (G g) J → X.Struct61 g Φ → X.MemEqZeroAndLinearIndependent g v →
    X.ExistsFinImpNeZero E Φ v Λ ∨ X.ExistsMatrixFin E Φ v (Λ + G g)

def StructFinsetPrimes2 : Prop := ∀ (X : Struct7) (E : Finset Nat.Primes) (Φ Φ' : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.Struct59 g (G g) J → X.Struct61 g Φ → X.Struct61 g Φ' →
    Φ ⊆ Φ' → X.MemEqZeroAndLinearIndependent g v → X.subSub E Φ v ≤ X.subSub E Φ' v + G g

def StructFinsetPrimesFinsetFin : Prop := ∀ (X : Struct7) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.PredAndLeMul G' g J → X.Struct61 g Φ → X.MemEqAndMem g v →
    -(g * J) ≤ Λ → X.ExistsFinImpNeZero E Φ v Λ →
      ∃ (X' : Struct7) (Φ' : Finset X'.K) (r' g₁ : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K), r' < r ∧
        g ≤ g₁ ∧ X'.PredAndLeMul G g₁ J ∧ X'.Struct61 g₁ Φ' ∧ X'.MemEqAndMem g₁ v' ∧
            X.subSub E Φ v + min Λ (r * Λ) ≤ X'.subSub E Φ' v' + J / (g + 1)

def StructFinsetPrimes : Prop := ∀ (X : Struct7) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.Struct59 g (G g) J → X.Struct61 g Φ →
    X.MemEqAndMem g v → (∀ Φ', X.Struct61 (G g) Φ' → Φ ⊆ Φ' →
        X.ExistsMatrixFin E Φ' v (-(J / (g + 1)))) → X.ExistsFinImpAddEq (G g) v

def StructFinsetPrimes5 : Prop := ∀ (X : Struct7) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.PredAndLeMul G g J → X.Struct61 g Φ → X.MemEqZeroAndLinearIndependent g v →
    X.ExistsFinImpAddEq g v → X.subSub E Φ v ≤ totalOf E + J / (g + 1)

def StructFinsetPrimes3 (n : ℕ) : Prop := ∀ (X : Struct7) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), r < n → X.PredAndLeMul G g J → X.Struct61 g Φ →
    X.MemEqAndMem g v → X.subSub E Φ v ≤ totalOf E + J / (g + 1)

def _root_.Arithmetic2.V.NSFintypeDecidableEq2.StructFinsetPrimesFinsetImp (q : ℕ → Prop) : Prop :=
  ∀ (X : Struct7) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ), q X.s →
    X.PredAndLeMul G g J → X.Struct61 g Φ → X.ExistsMatrixFin E Φ X.D (totalOf E + J / (g + 1))

def FintypeDecidableEqFintype5 : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) →
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (a : InfinitePlace F → σ → σ ⊕ ν)
      (b : FinitePlace F → σ → σ ⊕ ν), Arithmetic2.V.EffectiveForm.Tangent ρ x v → G g ≤ ∑ l, ht (x l) →
          (∀ w, Arithmetic2.V.EffectiveForm.eqGtDiv x v (a w) ≠ 0) → (∀ w, Arithmetic2.V.EffectiveForm.eqGtDiv
              x v (b w) ≠ 0) →
      (1 / (g + 1) : ℝ) * ∑ l, Height.logHeight₁ (x l) + Real.log |(discr F : ℝ)| <
        Arithmetic2.V.sumInfinitePlaceMult (Arithmetic2.V.EffectiveForm.eqGtDiv x v)
            (fun I s => x (I s)) a b → Exceptional (G g) (x ∘ .inl)

def LiftAndLe (G G₁ H G' : ℕ → ℕ) : Prop := Lift G G₁ ∧ (∀ b, G₁ b ≤ H b) ∧ Lift H G'

def mulAdd (G : ℕ → ℕ) (b : ℕ) : ℕ := jump^[4 * b + 8] G b

def LiftImpStructImpFieldNumber : Prop := ∀ G G', Lift G G' → Pred13.Struct52 G → Arithmetic2.V.EffectiveForm.FieldNumberFieldFintypeImpQuotOfSize G →
    StructImpStruct G'
def ImpStructImpLiftAnd : Prop := ImpStructAnd → ∀ n G G₁ H G', LiftAndLe G G₁ H G' → StructImpStruct G → StructFinsetPrimes4 G →
  StructFinsetPrimes2 G → StructFinsetPrimes G → StructFinsetPrimes5 G → StructFinsetPrimesFinsetFin G H → StructFinsetPrimes3 G n →
      StructFinsetPrimes3 G' (n + 1)
def ImpStructImpFieldChar : Prop := ImpStructAnd → NSFieldCharZero2.NSExistsFiniteImp.FieldCharZeroIntermediateField3 → ∀ n G G₁ H G',
  LiftAndLe G G₁ H G' → StructImpStruct G → StructFinsetPrimes4 G → StructFinsetPrimesFinsetFin G H → StructFinsetPrimes3 G n →
    Arithmetic2.V.NSFintypeDecidableEq2.StructFinsetPrimesFinsetImp G' (· ≤ n)
def ImpStructImpAnd : Prop := ImpStructAnd → ∀ G, And3 G → And3 (mulAdd G) ∧ (∀ b, G b ≤ mulAdd G b) ∧
  ((∀ n, Arithmetic2.V.NSFintypeDecidableEq2.StructFinsetPrimesFinsetImp (jump^[4 * n + 4] G) (· ≤ n)) → Le2 (mulAdd G) fun G' =>
      Arithmetic2.V.NSFintypeDecidableEq2.StructFinsetPrimesFinsetImp G' fun _ => True)
def PairFinImp6 : Prop := ∀ e C, PairFinImp3 e C → PairFinImp7

end ExplicitBounds2.NSAlgOfSize
