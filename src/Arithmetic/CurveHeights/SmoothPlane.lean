import Arithmetic.VarTEqGt.FieldNumberFieldFinrank
import Arithmetic.PlaneModel.AlgebraicNumbers

noncomputable section
namespace Arithmetic2.CurveHeights2
open NumberField Polynomial D

def FieldNumberMulPowMulPow : Prop := ∀ a N d : ℕ,
  VarTEqGt.FieldNumberFieldFinrank24 a N d ((15 * a * N * d : ℝ) ^ (16 * 10 ^ 7 * d)) ((15 * a * N * d : ℝ) ^ (31 * 10 ^ 14 * d))

def Superelliptic : Prop := ∀ N m d : ℕ, SuperellipticCondition N m →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      AbcStatement2.ht t ≤ (15 * (m + 1) * d : ℝ) ^ (2 * 10 ^ 8 * d) * (1 + hU2 f + Real.log |(discr F : ℝ)|) +
        (15 * (m + 1) * d : ℝ) ^ (4 * 10 ^ 15 * d)

def SmoothPlane : Prop := ∀ N d : ℕ, 4 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, Smooth2 N G → ∀ P : Fin 3 → F, MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
      AbcStatement2.ht (P j / P i) ≤ (15 * N * d : ℝ) ^ (2 * 10 ^ 8 * d) * (1 + hP3 G + Real.log |(discr F : ℝ)|) +
        (15 * N * d : ℝ) ^ (4 * 10 ^ 15 * d)

def Plane2 : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel2.AlgebraicNumbers2)
  (G : MvPolynomial (Fin 2) K) (H : ℝ), Module.finrank ℚ K = d → G.totalDegree ≤ δ →
    PlaneModel2.HasLargeHeight2 (MvPolynomial.map i G) → (∀ m, AbcStatement2.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
      AbcStatement2.ht (P j) ≤ (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(discr K : ℝ)|) +
        (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)

end Arithmetic2.CurveHeights2
