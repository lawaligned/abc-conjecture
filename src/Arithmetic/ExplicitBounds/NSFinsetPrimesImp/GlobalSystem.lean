import Arithmetic.ExplicitBounds.NSFinsetPrimesImp.AbsAtomEqGtOne
import Arithmetic.CoreLib.SubUnitFintype.SubUnitFintype

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds2.NSFinsetPrimesImp
open CoreLib CoreLib.NSAbsFinEq CoreLib.JetTheory MetricCone ModularVal
open CoreLib.NSAbsFinEq.ImpImp5 (fn191)

theorem log_mul_eq_sum (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ fn191 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  refine Eq.trans ?_ (Finset.sum_subtype_of_mem (s := m.primeFactors) (p := Nat.Prime)
    (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    fun _ hp => Nat.prime_of_mem_primeFactors hp).symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem sum_mem_log_mul {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ}
    (h : ∀ ℓ, f ℓ ≤ f' ℓ) : ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

theorem zero_le_mul_factorization {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) :
    0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

theorem globalSystem49 : GlobalSystemSubUnit := by
  intro A m φ U U' hφ
  refine ⟨Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg,
    ?_⟩
  rw [log_mul_eq_sum]
  exact sum_mem_log_mul fun ℓ =>
    NSMemAnd.relIncl_le_mul_rel ℓ (zero_le_mul_factorization hφ ℓ) U U'

theorem globalSystem95 : GlobalSystemSubUnitZeroLe := by
  intro A m φ U U' arg6 hφ
  simp only [fn209, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_mem_log_mul fun ℓ =>
    NSMemAnd.relIncl_le_relIncl_add ℓ (zero_le_mul_factorization hφ ℓ) U U' arg6

end ExplicitBounds2.NSFinsetPrimesImp
