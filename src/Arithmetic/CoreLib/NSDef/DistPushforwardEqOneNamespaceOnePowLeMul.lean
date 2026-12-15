module

public import Arithmetic.CoreLib.NSDef.WordNonnegOneNamespaceStepEqAdd
import Arithmetic.CoreLib.NSFinMulTheorem.FinMulTheorem
import Arithmetic.CoreLib.GlobalSystem.EqIntegralInclOfStep
import Arithmetic.CoreLib.RFiltration.TendstoEqGtDistAuxAtTopZero

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace CoreLib
namespace NSDef3
open MetricCone GlobalSystem ProjLine
variable {A : GlobalSystem} (d : DegreeFn A) {k : ℕ} (E : Data2FinImpMatrixFin A k) {p : ℤ × ℤ}

theorem oneNamespace_eq_sum_mem (hp : IsCoprime p.1 p.2) :
    d.D (E.eqGtTheoremPred.eq20 (oneNamespaceGlobalSystem p)) = ∑ j ∈ Finset.range (2 * E.eq_add), -d.deg ((E.eqGtTheoremPred.eq20 (oneNamespaceGlobalSystem p)).step (E.eq_add - j)) := by
  have ne := one_ne_zero3 ℚ hp
  have sum := d.subSum_eq_sub_sum (Struct24.triv A) (rangeStep_mass E.toData2 E.fin ne) (E.integralIn13 ne)
  simp only [d.subSum_triv_eq, d.degAdd_triv_eq_deg] at sum
  rw [Finset.sum_neg_distrib, ← NSFinMulTheorem.sum_mem_ioc_sub_eq_sum_mem2 _ fun a => d.deg ((E.eqGtTheoremPred.eq20 (oneNamespaceGlobalSystem p)).step a)]
  exact sum

theorem dist_pow_le_pow (hp : IsCoprime p.1 p.2) {P : Nat.Primes} (E' : Def3 E P) :
    dist (A.pushforwardEqRes P (E.eqGtTheoremPred.eq20 (oneNamespaceGlobalSystem p))) (E'.1.eqGtTheoremPred.eq20 (p.1, p.2)) ^ 2 ≤ 4 * E.eq_add * ∑ j ∈ Finset.range (2 * E.eq_add),
      ModularVal.spread (A.red P ((E.eqGtTheoremPred.eq20 (oneNamespaceGlobalSystem p)).step (E.eq_add - j))) ((E'.1.eqGtTheoremPred.eq20 (p.1, p.2)).step (E.eq_add - j)) := by
  have ne : oneNamespaceGlobalSystem p ≠ 0 := one_ne_zero3 ℚ hp
  have ne' := one_ne_zero3 (AlgebraicClosureZModOne P) hp
  have hx : StepEqStep (A.pushforwardEqRes P (E.eqGtTheoremPred.eq20 (oneNamespaceGlobalSystem p))) 1 E.eq_add := stepEq_pushforwardEq P (stepEq_one_iff_integralIn.2 (E.integralIn13 ne))
  have hy : StepEqStep (E'.1.eqGtTheoremPred.eq20 (p.1, p.2)) 1 E.eq_add := stepEq_one_iff_integralIn.2 (eqAdd_eq_eqAdd E E' ▸ E'.1.integralIn13 ne')
  have mean : (A.pushforwardEqRes P (E.eqGtTheoremPred.eq20 (oneNamespaceGlobalSystem p))).average = (E'.1.eqGtTheoremPred.eq20 (p.1, p.2)).average := by
    simp only [E.average_eq_sum_average ne, E'.1.average_eq_sum_average ne', E'.2.2.1, pushforwardEq_average_eq_average]
  have law := (RFiltration.dist_pow_le_mul_integral_abs_one hx.aux241 hy.aux241).1
  rw [RFiltration.integral_abs_one_sub mean, integral_eq_mul_sum one_pos (r := E.eq_add) (fun a => by rw [← hx.1, ← hy.1])
    (fun a ha => ModularVal.rel2 (by rw [hy.aux241.low a (mul_one (E.eq_add : ℝ) ▸ ha)]; exact le_top))
    (fun a ha => ModularVal.rel2 (by rw [hx.2.2 a (mul_one (E.eq_add : ℝ) ▸ ha)]; exact bot_le))] at law
  simp only [one_mul, mul_one] at law
  rw [NSFinMulTheorem.sum_mem_ioc_sub_eq_sum_mem2 _ fun a =>
    ModularVal.rel ((A.pushforwardEqRes P (E.eqGtTheoremPred.eq20 (oneNamespaceGlobalSystem p))).step a) ((E'.1.eqGtTheoremPred.eq20 (p.1, p.2)).step a)] at law
  refine (law.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity))
  exact ModularVal.rel_le_spread _ _

theorem le268 {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (hC : 16 * C₀ + 416 ≤ C) (p : ℤ × ℤ) :
    2 * (2 * E.eq_add * heightFn d E C₀ p) ≤ d.mulEqAddAdd C E p := by
  have hD : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.zero_le2 (E.fin v)
  have hh := zero_le12 p
  have hL : 0 ≤ Real.log (2 * E.H * (E.eq_add + 1)) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * (E.eq_add + 1))
  rw [DegreeFn.mulEqAddAdd, heightFn, eqEq16]
  rcases Nat.eq_zero_or_pos E.eq_add with hR | hR
  · have : 0 ≤ C := by linarith
    simp only [hR, Nat.cast_zero, mul_zero, zero_mul] at hL ⊢
    positivity
  have hH : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 (NSFinMulTheorem.one_le13 E hR)
  have hR' : (1 : ℝ) ≤ E.eq_add := Nat.one_le_cast.2 hR
  have log : Real.log (2 * E.H * E.eq_add) ≤ Real.log (2 * E.H * (E.eq_add + 1)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have h6 : 0 ≤ Real.log (2 * E.H * E.eq_add) := Real.log_nonneg (by nlinarith)
  generalize ∑ v, d.D (E.z v) = D, Real.log (2 * E.H * E.eq_add) = L₀, Real.log (2 * E.H * (E.eq_add + 1)) = L,
    ht p = h at *
  generalize (E.eq_add : ℝ) = R at *
  calc 2 * (2 * R * ((2 * R + 1) * (2 * (D + C₀ * R ^ 2 * L₀)) + (104 * (R + 1) ^ 2 * L + 2 * (R + 1) * h)))
      ≤ 2 * (2 * (R + 1) * ((2 * (R + 1)) * (2 * (D + C₀ * (R + 1) ^ 2 * L)) +
        (104 * ((R + 1) * (R + 1) ^ 2) * L + 2 * ((R + 1) * (R + 1) ^ 2) * h))) := by
        gcongr <;> nlinarith
    _ = (R + 1) ^ 2 * (16 * D + (R + 1) ^ 2 * ((16 * C₀ + 416) * L + 8 * h)) := by ring
    _ ≤ (R + 1) ^ 2 * (C * D + (R + 1) ^ 2 * (C * L + C * h)) := by gcongr <;> linarith
    _ = _ := by ring

theorem dist_pushforwardEq_oneNamespace_one_pow_le_mul {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (fn231 : d.DataFinLeMul C₀) (hC : 16 * C₀ + 416 ≤ C)
    (hp : IsCoprime p.1 p.2) : d.D (E.eqGtTheoremPred.eq20 (oneNamespaceGlobalSystem p)) ≤ d.mulEqAddAdd C E p ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.mulEqAddAdd C E p) ∧
      ∀ P (E' : Data2 (A.res P).M k), E.EqCastMatAnd P E' →
        dist (A.pushforwardEqRes P (E.eqGtTheoremPred.eq20 (oneNamespaceGlobalSystem p))) (E'.eqGtTheoremPred.eq20 (p.1, p.2)) ^ 2 ≤ 4 * E.eq_add * err P := by
  choose! ε h6 using fun j (hj : j ∈ Finset.range (2 * E.eq_add)) => wordNonneg_oneNamespace_step_eqAdd d E fn231 hp (Finset.mem_range.1 hj)
  have total : ∀ {f : ℕ → ℝ}, (∀ j ∈ Finset.range (2 * E.eq_add), f j ≤ heightFn d E C₀ p) →
      2 * ∑ j ∈ Finset.range (2 * E.eq_add), f j ≤ d.mulEqAddAdd C E p := fun {f} hf => by
    have sum := Finset.sum_le_card_nsmul _ _ _ hf
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two] at sum
    linarith [le268 d E h₀ hC p]
  refine ⟨?_, fun P => 2 * ∑ j ∈ Finset.range (2 * E.eq_add), ε j P,
    fun P => mul_nonneg zero_le_two (Finset.sum_nonneg fun j hj => (h6 j hj).nonneg P), fun s => ?_,
    fun P E' h => (dist_pow_le_pow E hp ⟨E', h⟩).trans ?_⟩
  · have h8 := total fun j hj => (h6 j hj).sub_deg_le
    rw [← oneNamespace_eq_sum_mem d E hp] at h8
    linarith [d.zero_le2 (rangeStep_mass E.toData2 E.fin (show oneNamespaceGlobalSystem p ≠ 0 from one_ne_zero3 ℚ hp))]
  · simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact total fun j hj => (h6 j hj).sum_le7 s
  · refine mul_le_mul_of_nonneg_left (le_of_le_of_eq ?_ (Finset.mul_sum ..).symm) (by positivity)
    exact Finset.sum_le_sum fun j hj => (h6 j hj).imp2 P ⟨E', h⟩

end NSDef3
end CoreLib
