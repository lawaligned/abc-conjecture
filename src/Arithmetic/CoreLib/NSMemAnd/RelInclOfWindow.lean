module

public import Arithmetic.CoreLib.GlobalSystem.RelInclNe
import Arithmetic.CoreLib.GlobalSystem.EqIntegralInclOfStep
import Arithmetic.CoreLib.NSMemAnd.OfRealMulSubLe

@[expose] public section

open scoped ENNReal

noncomputable section

namespace CoreLib.NSMemAnd
open ModularVal

variable {A : GlobalSystem} {ι : Type} [Fintype ι] (ℓ : Nat.Primes) {U U' : A.M.Sub ι} {φ : ℝ}

abbrev relInclOfWindow (φ : ℝ) (U U' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.inclOf ℓ U) ((A.pl ℓ).T.window φ (A.inclOf ℓ U'))).toReal

private theorem memAnd3 (U : A.M.Sub ι) : (A.pl ℓ).T.MemAndLe (A.inclOf ℓ U) := (A.fintypeSubMemAnd ℓ U).1

private theorem rel_inclOf_window_inclOf (hφ : 0 ≤ φ) (U U' : A.M.Sub ι) :
    (A.pl ℓ).T.rel (A.inclOf ℓ U) ((A.pl ℓ).T.window φ (A.inclOf ℓ U')) ≠ ∞ :=
  rel_window_ne (memAnd3 ℓ U).2.1 hφ _

private theorem rel_inclOf_ne (d : DegreeFn A) (h : A.Struct70 U) (h' : A.Struct70 U') :
    (A.pl ℓ).T.rel (A.inclOf ℓ (U ⊔ U')) (A.inclOf ℓ U ⊔ A.inclOf ℓ U') ≠ ∞ := by
  classical
  rw [← GlobalSystem.relIncl_fromCols_one_matrix_one_aux_eq]
  exact GlobalSystem.relIncl_ne ℓ (d.summable _ _ (GlobalSystem.struct_aux2 h h'))

theorem summable_primes_eq_gt2 (d : DegreeFn A) (h : A.Struct70 U) (h' : A.Struct70 U') :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.relInclOfToReal ℓ U U' := by
  classical
  simp only [GlobalSystem.relIncl_eq_relIncl_fromCols]
  exact GlobalSystem.summable_primes_eq_gt_log_mul_relIncl (d.summable _ _ (GlobalSystem.struct_aux2 h h'))

theorem relIncl_le_mul_rel (hφ : 0 ≤ φ) (U U' : A.M.Sub ι) : relInclOfWindow ℓ φ U U' ≤ φ * rel U U' := by
  have le := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (FinSystem.rel_ne6 U U'))
    ((A.inclOf2 ℓ).rel_window_le_ofReal_mul U U' hφ)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hφ, FinSystem.rel_toReal_eq_rel] at le

theorem relIncl_le_relIncl_add (hφ : 0 ≤ φ) (U U' arg6 : A.M.Sub ι) :
    relInclOfWindow ℓ φ U arg6 ≤ relInclOfWindow ℓ φ U U' + relInclOfWindow ℓ φ U' arg6 :=
  ENNReal.toReal_le_add (rel_window_le_rel φ _ _ _) (rel_inclOf_window_inclOf ℓ hφ U U') (rel_inclOf_window_inclOf ℓ hφ U' arg6)

private theorem toReal_le_toReal_add {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞) (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem relIncl_le_relIncl_add_relIncl_add_relIncl (d : DegreeFn A) (hφ : 0 ≤ φ) (h : A.Struct70 U) (h' : A.Struct70 U') (V : A.M.Sub ι) :
    relInclOfWindow ℓ φ (U ⊔ U') V ≤ relInclOfWindow ℓ φ U V + relInclOfWindow ℓ φ U' V + A.relInclOfToReal ℓ U U' :=
  toReal_le_toReal_add (rel_le_rel_add_rel_add_rel _ _ _ _) (rel_inclOf_window_inclOf ℓ hφ U V) (rel_inclOf_window_inclOf ℓ hφ U' V) (rel_inclOf_ne ℓ d h h')

theorem relIncl_le_relIncl_add2 (d : DegreeFn A) (hφ : 0 ≤ φ) (h : A.Struct70 U) (h' : A.Struct70 U') (V : A.M.Sub ι) :
    relInclOfWindow ℓ φ V (U ⊓ U') ≤ relInclOfWindow ℓ φ V U + relInclOfWindow ℓ φ V U' + A.relInclOfToReal ℓ U U' := by
  refine toReal_le_toReal_add ?_ (rel_inclOf_window_inclOf ℓ hφ V U) (rel_inclOf_window_inclOf ℓ hφ V U') (rel_inclOf_ne ℓ d h h')
  rw [GlobalSystem.inclOf_eq_inclOf3]
  refine rel_window_le_rel_window_add_rel (memAnd3 ℓ U) (memAnd3 ℓ U') (memAnd3 ℓ _) ?_ hφ _
  simp only [← GlobalSystem.inclOf_eq_inclOf3, (A.fintypeSubMemAnd ℓ _).2, FinSystem.dimOf_add_dimOf_eq_dimOf_add_dimOf]

theorem mul_rel_le_relIncl (d : DegreeFn A) (hφ : 0 ≤ φ) (h : A.Struct70 U) (h' : A.Struct70 U') :
    φ * rel U U' ≤ relInclOfWindow ℓ φ U U' + A.relInclOfToReal ℓ U U' := by
  have le := ENNReal.toReal_le_add (ofReal_mul_sub_le (memAnd3 ℓ U') (memAnd3 ℓ (U ⊔ U')) ((A.inclOf ℓ).mono le_sup_right) hφ _)
    (rel_inclOf_window_inclOf ℓ hφ U U') (rel_inclOf_ne ℓ d h h')
  rwa [(A.fintypeSubMemAnd ℓ _).2, (A.fintypeSubMemAnd ℓ _).2, ← FinSystem.eq_dimOf, ← FinSystem.eq_dimOf, ← rel_eq_sub,
    ENNReal.toReal_ofReal (mul_nonneg hφ (zero_le_rel U U'))] at le

end CoreLib.NSMemAnd
