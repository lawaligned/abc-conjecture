module

public import Arithmetic.CoreLib.DegreeFn.DataFinStructMul
public import Arithmetic.CoreLib.NSAuxTruncLe.CastMatEqBinaryMonomialsOne
import Arithmetic.CoreLib.GlobalSystem.EqIntegralInclOfStep

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.NSAuxTruncLe
open LatticeSystem LatticeSystem.Sub ProjLine GlobalSystem
variable {A : GlobalSystem} (d : DegreeFn A) {k : ℕ} (E : Data2FinImpMatrixFin A k)

abbrev eqAddOneZero (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) ℤ := eqAddOne 1 0 e

theorem castMat_eqAdd_eq_eqAdd (e : ℕ) : castMat ℚ (eqAddOneZero e) = eqAddOne 1 0 e := by
  ext i j
  simp [eqAddOne]

theorem eqOne_succ_fin_imp (e : ℕ) : eqOneZeroTheoremCommRing ℤ (Fin.succ : Fin e → Fin (e + 1)) * eqAddOneZero e = 1 := by
  rw [eqOne_mul_eq_submatrix]
  ext i j
  simp [eqAddOne, Matrix.one_apply, Fin.ext_iff]

theorem botEq_zero_add_one (h₀ : E.Pred49 (0, 1)) (e : ℕ) :
    botEq (ev 0 (e + 1)) (E.fn138 (e + 1)) = aux23 (eqAddOneZero e) (E.fn138 e) := by
  have off : E.Pred49 (0, -1) := ⟨by simp, fun v => by simpa [Data2.mulSum] using h₀.2 v⟩
  rw [botEq, aux23, castMat_eq_binaryMonomials_one, castMat_eqAdd_eq_eqAdd, pullback_eq_tov747052_binaryMonomials (by simp), ← E.add_one_pullback_eqAdd2 off e, pullback_map_eq, inf_comm]
  simp

theorem deg_aux_eqAdd_le {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.Struct70 S) :
    d.deg (aux23 (eqAddOneZero e) S) ≤ d.deg S + 2 * mulLogMul (2 * e + 1) := by
  have div := d.div_le hS (p := (0, 1)) isCoprime_one_right
  have split := d.eq441 (Struct24.triv A) (eqOne_succ_fin_imp e) hS
  rw [d.degAdd_triv_eq_deg, d.degAdd_triv_eq_deg, ← d.prodOne_castMat_eq hS, castMat_eqAdd_eq_eqAdd] at split
  simp only [ht, Int.natAbs_zero, Int.natAbs_one, zero_le, max_eq_right, Nat.cast_one, Real.log_one, mul_zero,
    Int.cast_one, Int.cast_zero, neg_zero] at div
  linarith

theorem zero_le_mul_mulLog {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.Struct70 S) : d.fn269 S (ev 0 e) ≤ 2 * mulLogMul (e + 1) := by
  have norm : AbsLeDef (castMat ℚ (ev 0 e)) 1 := fun k i => by
    rcases Nat.eq_zero_or_pos i with h | h
    · simp [eq199, h]
    · simp [eq199, h.ne']
  simpa [d.prodOne_castMat_eq hS] using d.prodOne_le_dimOf_eq hS one_pos norm

theorem zero_add_one_add (h₀ : E.Pred49 (0, 1)) (e : ℕ) : A.fn119 (ev 0 (e + 1)) (E.fn138 (e + 1)) ≤
    d.deg (E.fn138 e) - d.deg (E.fn138 (e + 1)) + 4 * mulLogMul (2 * e + 2) := by
  have word := struct40 E.toData2 E.fin
  have h₁ := zero_le_mul_mulLog d (word (e + 1))
  have h₂ := deg_aux_eqAdd_le d (word e)
  have h₃ := d.nonpos _ (struct_map_sub (castMat ℚ (ev 0 (e + 1))) (word (e + 1)))
  have h₄ : mulLogMul (e + 1 + 1) ≤ mulLogMul (2 * e + 2) := monotone_mulLog (by omega)
  have h₅ : mulLogMul (2 * e + 1) ≤ mulLogMul (2 * e + 2) := monotone_mulLog (by omega)
  rw [DegreeFn.fn269, botEq_zero_add_one E h₀] at h₁
  linarith

theorem one_le13 (hR : 1 ≤ E.eq_add) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.field40 v = 0 := by
    ext i j
    have : (E.field40 v i j).natAbs ≤ supEqGtOneNatAbs (E.field40 v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.field40 v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem mul_one_le_mul {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * mulLogMul (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have h6 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) h6
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [mulLogMul]
  push_cast at this ⊢
  linarith

def sumMemRangeMulEqAdd (ℓ : Nat.Primes) : ℝ := ∑ e ∈ Finset.range (2 * E.eq_add), A.relInclOfMapCastMatInclOf ℓ (ev 0 (e + 1)) (E.fn138 (e + 1))

theorem zero_le_sumMem7 (ℓ : Nat.Primes) : 0 ≤ sumMemRangeMulEqAdd E ℓ := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem sum_mem_sumMem_mul_log_le_sub (h₀ : E.Pred49 (0, 1)) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, sumMemRangeMulEqAdd E ℓ * Real.log ℓ ≤ -d.deg (E.fn138 (2 * E.eq_add)) + 2 * E.eq_add * (4 * mulLogMul (4 * E.eq_add)) := by
  have word := struct40 E.toData2 E.fin
  have one : ∀ e ∈ Finset.range (2 * E.eq_add), ∑ ℓ ∈ s, A.relInclOfMapCastMatInclOf ℓ (ev 0 (e + 1)) (E.fn138 (e + 1)) * Real.log ℓ ≤
      d.deg (E.fn138 e) - d.deg (E.fn138 (e + 1)) + 4 * mulLogMul (4 * E.eq_add) := fun e he => by
    have part := (summable_primes_eq_gt_log_mul_relIncl (d.summable (ev 0 (e + 1)) _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    have mul_mul_add : mulLogMul (2 * e + 2) ≤ mulLogMul (4 * E.eq_add) := monotone_mulLog (by have := Finset.mem_range.1 he; omega)
    simp only [mul_comm _ (Real.log _)]
    exact part.trans ((zero_add_one_add d E h₀ e).trans (by linarith))
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_range_sub' fun e => d.deg (E.fn138 e), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Finset.sum_comm] at sum
  simp only [sumMemRangeMulEqAdd, Finset.sum_mul]
  push_cast at sum
  linarith [d.nonpos _ (word 0)]

theorem sum_mem_sumMem_mul {C₀ C : ℝ} (hC₀ : d.DataFinLeMul C₀) (hC : C₀ + 96 ≤ C) (h₀ : E.Pred49 (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, sumMemRangeMulEqAdd E ℓ * Real.log ℓ ≤ ∑ v, d.D (E.z v) + C * E.eq_add ^ 2 * Real.log (2 * E.H * E.eq_add) := by
  rcases Nat.eq_zero_or_pos E.eq_add with hR | hR
  · simpa [sumMemRangeMulEqAdd, hR] using Finset.sum_nonneg fun v _ => d.zero_le2 (E.fin v)
  have fn231 := (hC₀ E (2 * E.eq_add) (Nat.le_succ _) hR).1
  have log : 0 ≤ Real.log (2 * E.H * E.eq_add) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * E.eq_add)
  have := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.eq_add : ℝ)) log)
  rw [Finset.sum_neg_distrib] at fn231
  linarith [sum_mem_sumMem_mul_log_le_sub d E h₀ s, mul_one_le_mul hR (one_le13 E hR)]

end CoreLib.NSAuxTruncLe
