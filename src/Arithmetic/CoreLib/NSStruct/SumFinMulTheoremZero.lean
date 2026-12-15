module

public import Arithmetic.CoreLib.DegreeFn.SubSumTrivEq
import Arithmetic.CoreLib.StepEqStep.StepEqDivMul
import Arithmetic.CoreLib.RFiltration.DistAuxEqAbs
import Arithmetic.CoreLib.RFiltration.AverageEqZero
import Arithmetic.CoreLib.RFiltration.StepLeStepAdd
import Arithmetic.CoreLib.HasSumPrimesEqGt
import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib
namespace NSStruct
open MetricCone GlobalSystem

theorem sum_mem_ioc_sub_eq_sum_mem2 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j : Fin (2 * R), f (R - j) := by
  rw [Fin.sum_univ_eq_sum_range fun j => f (R - j)]
  refine (Finset.sum_nbij (fun j : ℕ => (R : ℤ) - j) (fun j hj => ?_) (fun i _ j _ h => ?_) (fun i hi => ?_)
    fun j _ => ?_).symm
  · rw [Finset.mem_range] at hj
    rw [Finset.mem_Ioc]
    omega
  · simpa using h
  · rw [Finset.coe_Ioc, Set.mem_Ioc] at hi
    exact ⟨(R - i).toNat, by rw [Finset.coe_range, Set.mem_Iio]; omega, by simp only; omega⟩
  · push_cast
    rfl

def fn268 (u : ℕ) : Finset Nat.Primes := u.primeFactors.subtype Nat.Prime

theorem mem_iff_dvd {u : ℕ} (hu : u ≠ 0) {ℓ : Nat.Primes} : ℓ ∈ fn268 u ↔ (ℓ : ℕ) ∣ u :=
  Finset.mem_subtype.trans (Nat.mem_primeFactors.trans ⟨fun h => h.2.1, fun h => ⟨ℓ.2, h, hu⟩⟩)

theorem disjoint5 {u v : ℕ} (hu : u ≠ 0) (fn94 : v ≠ 0) (h : u.Coprime v) : Disjoint (fn268 u) (fn268 v) :=
  Finset.disjoint_left.2 fun ℓ h₁ h₂ =>
    ℓ.2.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h ((mem_iff_dvd hu).1 h₁) ((mem_iff_dvd fn94).1 h₂))

theorem sum_mem_log_mul_padicValInt_eq_log {u : ℕ} (hu : u ≠ 0) :
    ∑ ℓ ∈ fn268 u, Real.log ℓ * padicValInt ℓ u = Real.log u := by
  have h := hasSum_primes_eq_gt u
  rw [Int.cast_natCast, Nat.abs_cast] at h
  refine (hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique h
  rw [padicValInt.eq_zero_of_not_dvd fun hd => hℓ ((mem_iff_dvd hu).2 (Int.natCast_dvd_natCast.1 hd)),
    Nat.cast_zero, mul_zero]

variable {A : GlobalSystem}

theorem mul_eq_sum_mem3 {u : ℕ} (hu : u ≠ 0) (y z : A.M.F) : A.mul2 u y z = ∑ ℓ ∈ fn268 u, A.logMulPadicValInt ℓ u y z :=
  mul_eq_sum_mem_logMul (Int.natCast_ne_zero.2 hu) y z _ fun _ h => (mem_iff_dvd hu).2 (Int.natCast_dvd_natCast.1 h)

variable {z : A.M.F} {R : ℕ}

theorem nrm_le2 (hz : ProjLine.IntegralIn z R) : nrm z ≤ R :=
  (stepEq_one_iff_integralIn.2 hz).aux241.nrm_le2 R.cast_nonneg A.mass.le

theorem nrm_average_le (hz : ProjLine.IntegralIn z R) : nrm z.average2 ≤ R :=
  (RFiltration.nrm_average_le (L := A.M.Sub Unit) A.mass z).trans (nrm_le2 hz)

theorem abs_average_abs_le (hz : ProjLine.IntegralIn z R) : |z.average| ≤ R :=
  (RFiltration.abs_average_abs_le_nrm (L := A.M.Sub Unit) A.mass z).trans (nrm_le2 hz)

def dimOfSubDimOf (z : A.M.F) (R : ℕ) (j : Fin (2 * R)) : ℝ := 1 - FinSystem.dimOf (z.step (R - j))

theorem dimOf_mem_icc_zero (j : Fin (2 * R)) : dimOfSubDimOf z R j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 ((FinSystem.dimOf_le_dimOf2 le_top).trans_eq A.mass), sub_le_self _ (FinSystem.zero_le_dimOf _)⟩

theorem sum_sub_dimOf (hz : ProjLine.IntegralIn z R) : ∑ j, dimOfSubDimOf z R j = R - z.average := by
  have h := hz.average_eq2
  rw [← Fin.sum_univ_eq_sum_range fun i => FinSystem.dimOf (z.step (R - i)), A.mass] at h
  simp only [dimOfSubDimOf, Finset.sum_sub_distrib, ← h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

def sumFinMulTheoremZero (z : A.M.F) (R : ℕ) : ℝ := ∑ j : Fin (2 * R), dimOfSubDimOf z R j * j

theorem zero_le_sumFin : 0 ≤ sumFinMulTheoremZero z R := Finset.sum_nonneg fun j _ => mul_nonneg (dimOf_mem_icc_zero j).1 (Nat.cast_nonneg _)

theorem sumFin_le_mul_pow : sumFinMulTheoremZero z R ≤ 2 * R ^ 2 := by
  refine (Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (by positivity) (dimOf_mem_icc_zero j).2).trans ?_
  rw [Fin.sum_univ_eq_sum_range fun j => (j : ℝ), ← Nat.cast_sum]
  have h : (∑ i ∈ Finset.range (2 * R), i) * 2 ≤ 2 * R ^ 2 * 2 := (Finset.sum_range_id_mul_two (2 * R)).trans_le
    ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_eq (by ring))
  exact_mod_cast Nat.le_of_mul_le_mul_right h two_pos

theorem sum_dimOf_mul_eq (hz : ProjLine.IntegralIn z R) {f : Fin (2 * R) → ℝ} (α β : ℝ) (hf : ∀ j, f j = α - β * j) :
    ∑ j, dimOfSubDimOf z R j * f j = α * (R - z.average) - β * sumFinMulTheoremZero z R := by
  rw [← sum_sub_dimOf hz, sumFinMulTheoremZero, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hf]; ring

theorem mulLog_le_mul_mul_mul {m n : ℕ} (hn : 1 ≤ n) (h : m ≤ 8 * n ^ 2) : mulLogMul m ≤ 32 * n ^ 2 * Real.log (2 * n) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (monotone_mulLog h).trans ?_
  have : Real.log (2 * (8 * n ^ 2)) ≤ 4 * Real.log (2 * n) :=
    calc Real.log (2 * (8 * n ^ 2)) ≤ Real.log ((2 * n) ^ 4) := by
          refine Real.log_le_log (by positivity) ?_
          nlinarith [pow_le_pow_right₀ hn (show 2 ≤ 4 by norm_num)]
      _ = 4 * Real.log (2 * n) := by rw [Real.log_pow]; norm_num
  rw [mulLogMul]
  push_cast
  nlinarith [sq_nonneg (n : ℝ)]

end NSStruct
end CoreLib
