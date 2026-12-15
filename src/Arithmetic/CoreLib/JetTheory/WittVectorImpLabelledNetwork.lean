module

public import Arithmetic.CoreLib.JetTheory.MeasurableSetInvRange
public import Arithmetic.CoreLib.JetTheory.ActSysActionStruct
import Arithmetic.CoreLib.JetTheory.AtTopOne

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone CoreLib.ModP
variable {K : Type} [Field K] {M : FinSystem.{0} K}

section Plane2
variable {p m : ℕ} [Fact p.Prime] {Ω : FinSystem.{0} (Fbar p)} {κ : ℝ} (X : ActSysActionStruct m Ω κ)
theorem ActSysActionStruct.opposite_span_basisVec_zero (v : VecPow p m) : RFiltration.Opposite (X.ζ (.span _ {basisVec 0 + v.erase 0})) (X.ζ (hyp 1 0)) := by
  have c : IsCompl (.span _ {basisVec 0 + v.erase 0}) (hyp (1 : fn85 p m) 0) := NSAbsEqI.isCompl_span (by simp)
  rw [RFiltration.Opposite, X.field133.mod _ _ (.inl (Submodule.fg_span_singleton _)) (.inr (NSAbsEqI.atTop_one 0)), c.sup_eq_top,
    c.inf_eq_bot, X.field133.top, X.field133.bot, zero_eq]
def ActSysActionStruct.fn261 (v : VecPow p m) : Struct66 Ω := ⟨_, _, X.opposite_span_basisVec_zero v⟩
def ActSysActionStruct.aux38 (z : ZMod (p ^ (m + 1))) : Struct66 Ω := X.fn261 (z • basisVec 1)
theorem ActSysActionStruct.aux_eq_addMul_basisVec (z : ZMod (p ^ (m + 1))) : (X.aux38 z).up = X.ζ (addMul (basisVec 0 + z • basisVec 1) (m + 1)) := by
  simp [ActSysActionStruct.aux38, ActSysActionStruct.fn261, addMul]
theorem ActSysActionStruct.aux_field_eq_one (z : ZMod (p ^ (m + 1))) : (X.aux38 z).field98 = X.ζ (hyp 1 0) := rfl
end Plane2

variable {p n : ℕ}
def prodFinCoeff (ξ : WittVector p K) (I : Fin n →₀ ℕ) : K := ∏ j : Fin n, (ξ.coeff j ^ p ^ (n - 1 - j)) ^ I j

structure Pred3 (N : Struct66 M) (D : ℕ) (f : WittVector p K → LabelledNetwork M) (co : (Fin n →₀ ℕ) → LabelledNetwork M) : Prop where
  zero : co 0 = 1
  deg : ∀ I a, N.prOf p D a * co I = co I * N.prOf p D (a + I.degree)
  up : ∀ ξ a b, b < a → N.prOf p D a * f ξ * N.prOf p D b = 0
  poly : ∀ ξ a (k : ℕ), N.prOf p D a * f ξ * N.prOf p D (a + k) =
    ∑ I ∈ Finset.finsuppAntidiag Finset.univ k, prodFinCoeff ξ I • (co I * N.prOf p D (a + k))

structure WittVectorImpLabelledNetwork [Fact p.Prime] (L : ZMod (p ^ n) → Struct66 M) (D : ℕ) (c : ℝ) where
  U : WittVector p K → (LabelledNetwork M)ˣ
  U_zero : U 0 = 1
  co : (Fin n →₀ ℕ) → LabelledNetwork M
  imp9 : (Fin n →₀ ℕ) → LabelledNetwork M
  field17 : Pred3 (L 0) D (fun ξ => (U ξ).1) co
  predZeroEq : Pred3 (L 0) D (fun ξ => (U ξ)⁻¹.1) imp9
  field138 : ∀ φ, (∀ z, (L z).CommuteAuxDef φ) → (∀ ξ, Commute φ (U ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (imp9 I)
  fn26 : ∀ T, (∀ z, (L z).Pred37 T) →
    (∀ ξ, Stab (U ξ).1 T ∧ Stab (U ξ)⁻¹.1 T) ∧ ∀ I, Stab (co I) T ∧ Stab (imp9 I) T
  field29 : ∀ ξ ε, Eq7 (eqMapEndOne ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D)
  pt : ∀ z : ℤ, Eq7 (eqMapEndOne (U z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)

end CoreLib.JetTheory
