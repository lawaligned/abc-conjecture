import Arithmetic.ExplicitBounds.NSGlobalSystemDegree.SubLogMul
import Arithmetic.CoreLib.DegreeFn.MonotoneMulLog
import Arithmetic.CoreLib.GlobalSystem.EqIntegralInclOfStep
import Arithmetic.CoreLib.NSEq.WindowLeWindow
import Arithmetic.CoreLib.NSMemAnd.RelInclOfWindow
import Arithmetic.CoreLib.NSMemAnd.OfRealMulSubLe
import Arithmetic.ExplicitBounds.NSFinsetPrimesImp.GlobalSystem

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSGlobalSystemDegree
open CoreLib CoreLib.GlobalSystem MetricCone
open CoreLib.NSAbsFinEq.ImpImp5 (fn191)

private theorem sum_mem_log_mul_relIncl_le_subLog {A : GlobalSystem} (d : DegreeFn A) (q : Nat.Primes)
    {U U' : A.M.Sub Unit} (hU : A.Struct70 U) (hU' : A.Struct70 U') {s : Finset Nat.Primes} (hs : q ∉ s) :
    ∑ ℓ ∈ s, Real.log ℓ * A.relInclOfToReal ℓ U U' ≤ subLogMulRelInclDef A q U U' := by
  have h : ∑ ℓ ∈ insert q s, Real.log ℓ * A.relInclOfToReal ℓ U U' ≤ NSFinsetPrimesImp.sumPrimesLog A U U' :=
    (NSMemAnd.summable_primes_eq_gt2 d hU hU').sum_le_tsum _ fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hs] at h
  unfold subLogMulRelInclDef
  linarith

private theorem not_mem4 {q : Nat.Primes} {m : ℕ} (h : ¬ (q : ℕ) ∣ m) : q ∉ fn191 m :=
  fun hq => h (Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hq))

private theorem log_mul_rel_sub_le_sum_mem {A : GlobalSystem} (d : DegreeFn A) {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ)
    {U U' : A.M.Sub Unit} (hU : A.Struct70 U) (hU' : A.Struct70 U') :
    Real.log m * φ * ModularVal.rel U U' - NSFinsetPrimesImp.fn209 A m φ U U' ≤
      ∑ ℓ ∈ fn191 m, Real.log ℓ * A.relInclOfToReal ℓ U U' := by
  rw [sub_le_iff_le_add', NSFinsetPrimesImp.log_mul_eq_sum]
  simp only [NSFinsetPrimesImp.fn209, ← Finset.sum_add_distrib, ← mul_add]
  exact NSFinsetPrimesImp.sum_mem_log_mul fun ℓ =>
    NSMemAnd.mul_rel_le_relIncl ℓ d (NSFinsetPrimesImp.zero_le_mul_factorization hφ ℓ) hU hU'

theorem globalSystem56 : GlobalSystemDegreeFnPrimes4 := by
  intro A d q n S T hS hT
  refine ⟨by simpa using sum_mem_log_mul_relIncl_le_subLog d q hS hT (Finset.notMem_empty q), ?_⟩
  have h6 := d.aux214 hS hT
  have hb := mul_le_mul_of_nonneg_left (GlobalSystem.inclOf_add_inclOf_sub q d hS hT n) (Real.log_natCast_nonneg q)
  simp only [Fintype.card_unit, Nat.cast_one] at h6
  unfold def3 subLogMulRelInclDef NSFinsetPrimesImp.sumPrimesLog
  linarith

theorem globalSystem66 : GlobalSystemDegreeFnPrimes3 := by
  intro A d q U U' hU hU'
  refine ⟨fun m φ φ' hφ hle => ?_, fun m φ V hφ hq => ?_, fun ι _ m φ hφ hq hcop => ?_⟩
  · exact NSFinsetPrimesImp.sum_mem_log_mul fun ℓ =>
      have h6 := NSFinsetPrimesImp.zero_le_mul_factorization hφ ℓ
      have hle' : φ * _ ≤ φ' * _ := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
      ENNReal.toReal_mono (NSMemAnd.rel_window_ne (A.fintypeSubMemAnd ℓ U).1.2.1 (h6.trans hle') _)
        ((A.pl ℓ).T.rel_le_rel3 _ (NSEq27.window_le_window hle' _))
  · have hs := sum_mem_log_mul_relIncl_le_subLog d q hU hU' (not_mem4 hq)
    have h6 := NSFinsetPrimesImp.zero_le_mul_factorization (m := m) hφ
    have hsup : NSFinsetPrimesImp.fn209 A m φ (U ⊔ U') V ≤ NSFinsetPrimesImp.fn209 A m φ U V +
        NSFinsetPrimesImp.fn209 A m φ U' V +
        ∑ ℓ ∈ fn191 m, Real.log ℓ * A.relInclOfToReal ℓ U U' := by
      simp only [NSFinsetPrimesImp.fn209, ← Finset.sum_add_distrib, ← mul_add]
      exact NSFinsetPrimesImp.sum_mem_log_mul
          fun ℓ => NSMemAnd.relIncl_le_relIncl_add_relIncl_add_relIncl ℓ d (h6 ℓ) hU hU' V
    have hinf : NSFinsetPrimesImp.fn209 A m φ V (U ⊓ U') ≤ NSFinsetPrimesImp.fn209 A m φ V U +
        NSFinsetPrimesImp.fn209 A m φ V U' +
        ∑ ℓ ∈ fn191 m, Real.log ℓ * A.relInclOfToReal ℓ U U' := by
      simp only [NSFinsetPrimesImp.fn209, ← Finset.sum_add_distrib, ← mul_add]
      exact NSFinsetPrimesImp.sum_mem_log_mul
          fun ℓ => NSMemAnd.relIncl_le_relIncl_add2 ℓ d (h6 ℓ) hU hU' V
    exact ⟨by linarith, by linarith⟩
  · classical
    have field101 : Set.PairwiseDisjoint (Finset.univ : Finset ι) fun f => fn191 (m f) :=
      fun f _ f' _ ne => Finset.disjoint_left.2 fun ℓ hℓ x2 =>
        Finset.disjoint_left.1 (hcop ne).disjoint_primeFactors (Finset.mem_subtype.1 hℓ)
          (Finset.mem_subtype.1 x2)
    have hq' : q ∉ Finset.univ.biUnion fun f => fn191 (m f) := by
      simpa using fun f => not_mem4 (hq f)
    refine (Finset.sum_le_sum fun f _ => log_mul_rel_sub_le_sum_mem d (hφ f) hU hU').trans ?_
    rw [← Finset.sum_biUnion field101]
    exact sum_mem_log_mul_relIncl_le_subLog d q hU hU' hq'

end ExplicitBounds2.NSGlobalSystemDegree
