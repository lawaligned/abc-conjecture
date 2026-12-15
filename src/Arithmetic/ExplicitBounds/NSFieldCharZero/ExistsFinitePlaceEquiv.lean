import Arithmetic.ExplicitBounds.NSFieldCharZero.ElimAbsEq
import Arithmetic.ExplicitBounds.NSFieldCharZero.FieldCharZeroIntermediateFieldFieldChar
import Arithmetic.ExplicitBounds.SumInfinitePlaceMult

section

noncomputable section
namespace ExplicitBounds2.NSFieldCharZero2.NSExistsFiniteImp
open NumberField Module AbcStatement2 Filter MvPolynomial

def Struct65 : Prop := (∀ (F : Type) [Field F] [NumberField F], ht (0 : F) = 0 ∧ ht (1 : F) = 0 ∧
    ∀ x y : F, 0 ≤ ht x ∧ ht (x + y) ≤ ht x + ht y + 1 ∧ ht (x * y) ≤ ht x + ht y ∧ ht (-x) = ht x ∧
    ht x⁻¹ = ht x) ∧
  ∀ q : ℚ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], ht (q : F) ≤ C

def FieldCharZeroIntermediateField3 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → ExplicitBounds2.NSFieldCharZero3.MemEqAndEq κ D T →
    ∀ E : Derivation ℚ K K, (∀ x ∈ κ, E x = 0) → E = ∑ j, E (T j) • D j

def FieldCharZeroFieldCharZeroRingHom : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [CharZero K]
    (j : K₀ →+* K)
  (arg48 : IntermediateField ℚ K₀) (κ : IntermediateField ℚ K) (s : ℕ) (T₀ : Fin s → K₀)
  (D₀ : Fin s → Derivation ℚ K₀ K₀)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis arg48 T₀ → (∀ x ∈ arg48, j x ∈ κ) →
    ExplicitBounds2.NSFieldCharZero3.MemEqAndEq arg48 D₀ T₀ → ExplicitBounds2.NSFieldCharZero3.MemEqAndEq κ D (j ∘ T₀) → ∀ a x, j (D₀ a x) = D a (j x)

def ExistsFinitePlaceEquiv : Prop := ∃ e : FinitePlace ℚ ≃ Nat.Primes, ∀ w : FinitePlace ℚ,
  Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ, w x = elimAbsEq (some (e w)) x

open Classical in
def FiniteImpNe : Prop := ∀ (B τ : Type) [Finite B] [Finite τ] (j : B → ℚ) (u : B → τ → ℚ),
  (∀ β k, u β k ≠ 0) → ∀ b : Option Nat.Primes → B, ∃ a b', Arithmetic2.V.sumInfinitePlaceMult j u a b' = ∑ᶠ w,
    (Real.log (elimAbsEq w (j (b w))) - w.elim 0 fun q => if ∃ k,
        elimAbsEq w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0)

def FieldCharImpFieldChar : Prop := Arithmetic2.V.NSFieldCharZero3.FieldCharZeroIntermediateFieldFieldCharZero → FieldCharZeroIntermediateField3 ∧ FieldCharZeroFieldCharZeroRingHom
def ExistsFiniteImpFiniteImp : Prop := ExistsFinitePlaceEquiv → FiniteImpNe

end ExplicitBounds2.NSFieldCharZero2.NSExistsFiniteImp
