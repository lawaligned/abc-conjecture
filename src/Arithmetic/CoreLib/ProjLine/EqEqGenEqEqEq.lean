module

public import Arithmetic.CoreLib.ProjLine.TopSubUnitEq
import Arithmetic.CoreLib.ProjLine.GenEqAnd

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] [Infinite K] {Λ : Struct34 K} {M : FinSystem.{0} K}

namespace Pred36
theorem gen_eq_eqEq_and (s : OnePoint K) (z : M.F) : ∃ c : Pred36 Λ M → ℝ,
    (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.eqEqPtMatrixSmul Λ f s z) ∧ ∀ x y, c x - c y ≤ nrm z * √(ModularVal.spread x y) := NSGenEqAnd.genEq_of_exists_pred s z
def eqEq3 (s : OnePoint K) (z : M.F) : Pred36 Λ M → ℝ := (gen_eq_eqEq_and s z).choose
theorem eqEq_gen_eq_eqEq (s : OnePoint K) (z : M.F) (f : ℕ) (𝔟 : SatIsSaturatedNamespace M) (h : 𝔟.BddAboveRangeEq) :
    eqEq3 s z (gen Λ f 𝔟 h) = 𝔟.eqEqPtMatrixSmul Λ f s z := (gen_eq_eqEq_and s z).choose_spec.1 f 𝔟 h
theorem eqEq_sub_eqEq_le3 (s : OnePoint K) (z : M.F) (x y : Pred36 Λ M) :
    eqEq3 s z x - eqEq3 s z y ≤ nrm z * √(ModularVal.spread x y) := (gen_eq_eqEq_and s z).choose_spec.2 x y
private theorem genEq_eqEq_eq (s : OnePoint K) (z : M.F) : NSGenEqAnd.GenEqAnd s z (eqEq3 (Λ := Λ) s z) := (gen_eq_eqEq_and s z).choose_spec
theorem gen_le_ofReal_div (f : ℕ) (𝔟 : SatIsSaturatedNamespace M) (h : 𝔟.BddAboveRangeEq) : fn179 (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.fn179 / Λ.Q f) :=
  NSGenEqAnd.gen_le_ofReal_div f 𝔟 h
theorem eqZero2 (S : M.Sub Unit) : fn179 (fn274 Λ S) = 0 := by
  simpa [NSGenEqAnd.eq_gen_const_constBdd_one, (SatIsSaturatedNamespace.const_bddAbove_and_const S).2] using gen_le_ofReal_div (Λ := Λ) 0 _ (SatIsSaturatedNamespace.const_bddAbove_and_const S).1
theorem aux66 (x : ℕ → Pred36 Λ M) (y : Pred36 Λ M) (c : ℝ≥0∞) (h : Tendsto (fun i => ModularVal.spread (x i) y) atTop (𝓝 0))
    (hc : ∀ i, fn179 (x i) ≤ c) : fn179 y ≤ c := NSGenEqAnd.aux66 x y c h hc
theorem aux85 (x : Pred36 Λ M) (h : fn179 x ≠ ∞) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ 𝔟, Eq7 Λ x.1 f 𝔟 ε ∧ 𝔟.fn179 / Λ.Q f ≤ (fn179 x).toReal + ε := by
  obtain ⟨f, hf, 𝔟, hb, imp2, deg⟩ := ((eventually_ge_atTop f₀).and (NSGenEqAnd.aux85 x h hε)).exists
  exact ⟨f, hf, 𝔟, (NSGenEqAnd.iff3 hb).2 imp2, deg⟩
theorem add_le_add12 (x y : Pred36 Λ M) : fn179 (x ⊔ y) + fn179 (x ⊓ y) ≤ fn179 x + fn179 y := NSGenEqAnd.add_le_add12 x y
theorem drop (x y : Pred36 (Struct34.one_one K) M) (T : Finset (OnePoint K)) :
    fn179 (x ⊔ y) + fn179 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ fn179 x + fn179 y :=
  NSGenEqAnd.drop x y T
theorem eqEq_eq_inner_ (s : OnePoint K) (z : M.F) (S : M.Sub Unit) : eqEq3 s z (fn274 Λ S) = inner_ (RFiltration.indic S) z := (genEq_eqEq_eq s z).fn274 S
theorem eqEq_zero_eq_zero2 (s : OnePoint K) (x : Pred36 Λ M) : eqEq3 s (0 : M.F) x = 0 := (genEq_eqEq_eq s 0).trivObj x
theorem eqEq_aux_eq_eqEq_add_mul2 (s : OnePoint K) (z : M.F) (a : ℝ) (x : Pred36 Λ M) :
    eqEq3 s (z.aux30 a) x = eqEq3 s z x + a * val x := (genEq_eqEq_eq s z).aux30 (genEq_eqEq_eq s _) x
theorem eqEq_sub_eqEq_le_eqEq_sub_eqEq (s : OnePoint K) {x y : Pred36 Λ M} (h : y ≤ x) {z z' : M.F} (hz : ∀ a, z.step a ≤ z'.step a) :
    eqEq3 s z x - eqEq3 s z y ≤ eqEq3 s z' x - eqEq3 s z' y := (genEq_eqEq_eq s z).sub_sub2 (genEq_eqEq_eq s z') h hz
theorem eqEq_eq_inner__indic2 (s : OnePoint K) {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥)
    (x : Pred36 (Struct34.one_one K) M) : eqEq3 s z x = inner_ (RFiltration.indic (x.1 s)) z := (genEq_eqEq_eq s z).eq_inner__indic_one h₀ h₁ x

end Pred36
end ProjLine
end CoreLib
