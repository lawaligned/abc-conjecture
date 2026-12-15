import Arithmetic.VarTEqGt.FieldNumberFieldFinrank
import Arithmetic.ExplicitBounds.CurveHeights.FieldNumberFieldLe
import Arithmetic.D.Lemmas
import Arithmetic.ExplicitBounds.NSMulDefLe.UnitFinAbbrev
import Arithmetic.ExplicitBounds.Curves.AddMulAddOneTheorem
import Arithmetic.ExplicitBounds.NSOneLeOne.FinrankEqFinrankEq

namespace ExplicitBounds2.CurveHeights2
open Arithmetic2
open D E

def mulAddDefMulAdd : ℕ → ℕ → ℕ → ℕ := Curves.addOneAddMulMulOne Curves.mulAddPowTheoremOne
def mulAddCurveHeights2Section (a N d : ℕ) : ℕ := NSOneLeOne.mulAddOne10 (Curves.mulAddOneMulDef
    a N d)

end ExplicitBounds2.CurveHeights2

noncomputable section
namespace ExplicitBounds2.CurveHeights2
open Arithmetic2
open E CoreLib CoreLib.JetTheory.Jet

section Field
open NumberField Polynomial D
open CoreLib.ModP (Fbar)

def FieldNumberFieldFinrank23 (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (mvPolynomialFinSection F)[X]) (α β : F) (lam : mvPolynomialFinSection F), Data2 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((c a N d * (Q + 1) : ℕ) : ℝ) * Curves.oneAddSumMem G α β lam < AbcStatement2.ht t → (J₀ : ℝ) ≤
        AbcStatement2.ht t →
    ∃ (J : ℝ) (finBoolCubeAdd : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (r3 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ r3 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ r3 * Curves.oneAbbrevFin a l * J ∧ r3 *
          Curves.oneAbbrevFin a l ≤ 1 / 5) ∧
      (∀ i, (Curves.eval₂RenameZeroSubMul finBoolCubeAdd m0 i).totalDegree ≤ Curves.mulAddOneMulDef a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((Curves.eval₂RenameZeroSubMul finBoolCubeAdd m0 i).coeff m : 𝓞 F) : F))) ≤
            J) ∧
        MvPolynomial.eval z (Curves.eval₂RenameZeroSubMul finBoolCubeAdd m0 i) = 0) ∧
      logPlus (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * Curves.mulPowMulAdd a N * r3 : ℝ) + 1 / Curves.mulAddOneMulDef a N d ≤
          (Curves.mulPowMulAdd a N + 1 : ℕ) * (logPlus (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ logPlus M ≤ Curves.mulAddOneMulDef a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (Fbar p)), ¬ (p : ℤ) ∣ M →
          Curves.mulAddOneMulDef a N d < p →
        ∃ (α' β' : Fbar p) (m2 : mvPolynomialFinSection (Fbar p)), Curves.MonicNatDegree_eqNatDegree a N (finBoolCubeAdd.map
            (MvPolynomial.map σ)) ∧
          Curves.Struct31 a N ((finBoolCubeAdd.map (MvPolynomial.map σ)).map (MvPolynomial.map
              Curves.field10)) α' β' m2 ∧
          MvPolynomial.eval ![0, 1] (eq52 ((finBoolCubeAdd.map (MvPolynomial.map σ)).map (MvPolynomial.map
              Curves.field10))
            (derivative ((finBoolCubeAdd.map (MvPolynomial.map σ)).map (MvPolynomial.map
                Curves.field10)))) ≠ 0 ∧
          MvPolynomial.eval ![Curves.field10 (σ (z 0)), Curves.field10 (σ (z 2))]
            (eq52 ((finBoolCubeAdd.map (MvPolynomial.map σ)).map (MvPolynomial.map Curves.field10))
              (derivative ((finBoolCubeAdd.map (MvPolynomial.map σ)).map (MvPolynomial.map
                  Curves.field10)))) ≠ 0 ∧
          Curves.field10 (σ (z 0)) ≠ 0 ∧ Curves.field10 (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval
              (fun l => σ (z l)) (Curves.eval₂RenameZeroSubMul (finBoolCubeAdd.map (MvPolynomial.map σ)) (σ m0) q) = 0

end Field

section LeSumAdd
def SizeBound : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → mulAddCurveHeights2Section a N d ≤
    (15 * a * N * d) ^ 36 ∧
  48 * d + 56 ≤ NSMulDefLe.mulPowDef (mulAddCurveHeights2Section a N d) ∧
      2 * NSMulDefLe.mulPowDef (mulAddCurveHeights2Section a N d) + 2 ≤ (15 * a * N * d) ^ 288
def OneLeImpLeImp : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → mulAddDefMulAdd a N d ≤
    (15 * a * N * d) ^ 40
end LeSumAdd

end ExplicitBounds2.CurveHeights2
