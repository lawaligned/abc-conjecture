import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumberFieldFin
import Arithmetic.Roth.Subspace.Kappa
import Arithmetic.Roth.Subspace.OneAddListHeight
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def LeImpField14 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IsIntegralAndLe L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (f4 : InfinitePlace K → Fin n → Fin R)
      (f5 : FinitePlace K → Fin n → Fin R), Frames2 L T f4 f5 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), LinearIndependentAndMem (ImpImp4.eqInfEq L T f4 f5) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -sumInfinitePlaceMultMulSum (ImpImp4.eqInfEq L T f4 f5) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      Real.log (prodMemAbsNorm T) / d + h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (oneAddLogAbsDiscr K h₁ + S₀) ≤ h →
      affineHeight2 (fn44 (castLEAbbrevEq x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)

def ImpLeImpImp4 : Prop :=
  ∀ (f4 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ f5 : ℕ → ℕ → ℕ → ℕ), LeImpField f4 → FieldNumberFieldFinrank21 C₃ →
    FieldNumberFieldFinrank15 f5 → CommRingMatrixFin → FieldAbsoluteValueMatrix2 → FieldAbsoluteValueAdd →
        FieldNumberFieldLt → LeImpField14 (kappa37 f4 C₃ f5)

def powMulAddOneDef (n : ℕ) : ℕ := 4 ^ n * n * (n + 1)

def ImpFieldNumberImp5 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (f3 : ℕ → ℕ), FieldNumberFieldFin3 →
    FieldNumberFieldFinrank21 C₃ → FieldNumberFieldFinrank13 C₇ → FieldNumberFieldFin12 → FieldNumberFieldSubmoduleFinImp →
        FieldNumberFieldFinrank6 Cₛ → FieldNumberFieldFinrank11 f3 →
    LeImpField14 G → LeImpFieldNumber (kappa38 G C₃ C₇ Cₛ f3) powMulAddOneDef

def FieldNumberFieldSubmodule : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)),
    NeBotAnd (eqZeroOrEqSucc (K := K) n) T → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
      (fun j : Fin n => x j.succ) ∈ T → ¬ FinsetFinAdd x

def ImpFieldNumberImp2 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ : ℕ → ℕ → ℕ → ℕ) (f3 : ℕ → ℕ), FieldNumberFieldFin3 →
    FieldNumberFieldFinrank21 C₃ → FieldNumberFieldFinrank13 C₇ → FieldNumberFieldFinrank11 f3 → LeImpField14 G →
        FieldNumberFieldSubmodule →
    LeImpDef fun n d t => kappa38 G C₃ C₇ (fun _ _ _ => 0) f3 n (n + 1) d t

end ExplicitBounds2.SubspaceTheorem2
