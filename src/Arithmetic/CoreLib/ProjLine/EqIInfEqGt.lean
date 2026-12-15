module

public import Arithmetic.CoreLib.ProjLine.MapEndLeAndAdd
public import Arithmetic.CoreLib.ProjLine.PullMapBinaryMonomialsLe
import Arithmetic.CoreLib.RFiltration.StepLeStepAdd

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone
namespace ProjLine
namespace ExistsFinFintypeEq
variable {K : Type} [Field K] {M : FinSystem.{0} K} {k q : ℕ}

theorem eq_iInf_eq_gt (D : Data2 M k) (e : ℕ) :
    D.fn138 e = ⨅ v, fn236 (D.g v) (fun j => (D.z v).step (D.R v - j)) e := rfl

theorem zeroLt14 (Λ : Struct34 K) : ZeroLtAndMulAdd K Λ.q := by
  refine ⟨Λ.q_pos, fun α β => ?_⟩
  simp only [map_add, map_mul, expand_C, expand_X]
  rcases eq_or_ne α 0 with rfl | h
  · simp [Λ.q_pos.ne']
  · have : C α * X + C β = C α * (X - C (-β / α)) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ h, C_neg, sub_neg_eq_add]
    rw [this, mul_pow, Λ.poly, ← C_pow, mul_sub, ← C_mul, ← Λ.eqPow, ← Λ.eqPow, ← map_mul, mul_div_cancel₀ _ h, map_neg,
      C_neg, sub_neg_eq_add]

theorem zeroLt_pow (P i : ℕ) [Fact P.Prime] [CharP K P] : ZeroLtAndMulAdd K (P ^ i) := by
  refine ⟨pow_pos (Fact.out : P.Prime).pos i, fun α β => ?_⟩
  simp only [map_add, map_mul, expand_C, expand_X, add_pow_char_pow, mul_pow, ← C_pow]

theorem ge_zero_smul_step (hq : 0 < q) {z : M.F} {R : ℕ} (hz : IntegralIn z R) (j : ℕ) :
    ((q : ℝ≥0) • z).step ((q * R : ℕ) - j) = z.step (R - (j / q : ℕ)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hj : (j : ℝ) = q * (j / q : ℕ) + (j % q : ℕ) := by exact_mod_cast (Nat.div_add_mod j q).symm
  have hr : ((j % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt j hq
  have hr' : (0 : ℝ) ≤ (j % q : ℕ) := Nat.cast_nonneg _
  rw [RFiltration.smul_step_step (by exact_mod_cast hq.ne'), hz.1]
  have : ⌈(((q * R : ℕ) : ℝ) - j) / ((q : ℝ≥0) : ℝ)⌉ = (R : ℤ) - (j / q : ℕ) := by
    rw [Int.ceil_eq_iff, NNReal.coe_natCast, lt_div_iff₀ hq', div_le_iff₀ hq', Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast, Nat.cast_mul]
    constructor <;> linarith
  rw [this, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

theorem eq_pull (hq : ZeroLtAndMulAdd K q) (D D' : Data2 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) (e : ℕ) :
    D'.fn138 e = fn2.pull q D.fn138 e := by
  have node : ∀ v, fn236 (D'.g v) (fun j => (D'.z v).step (D'.R v - j)) e =
      fn2.pull q (fn236 (D.g v) fun j => (D.z v).step (D.R v - j)) e := fun v => by
    rw [← eq_gt_div_eq hq.1 (D.det v) (D'.det v) (by rw [linFactor, linFactor, hg, hg, hq.2])
      fun i j h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)]
    simp only [hz, hR, ge_zero_smul_step hq.1 (D.int v)]
  have comap : ∀ (n : ℕ) (t : Matrix (Fin n) (Fin e) K) (B : Fin k → M.Sub (Fin n)),
      (⨅ v, B v).pullback t = ⨅ v, (B v).pullback t := fun n t B =>
    GaloisConnection.u_iInf (l := LatticeSystem.Sub.map t) (u := LatticeSystem.Sub.pullback t) fun _ _ => LatticeSystem.Sub.map_le_iff_le_pullback
  simp only [eq_iInf_eq_gt, node, fn2.pull, comap]
  exact iInf_comm

theorem le_mul_div (hq : 0 < q) (D D' : Data2 M k) (hR : D'.eq_add = q * D.eq_add) (a : ℝ) : D'.fn248 a ≤ q * D.fn248 (a / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h₁ : (q : ℤ) * (⌈a / q⌉ - 1) < ⌈a⌉ := by
    have := Int.ceil_lt_add_one (a / q)
    rw [Int.lt_ceil]
    push_cast
    rw [← lt_div_iff₀' hq']
    linarith
  have h₂ : (q : ℤ) * ((D.eq_add : ℤ) - ⌈a / q⌉ + 1) ≤ q * D.fn248 (a / q) :=
    mul_le_mul_of_nonneg_left (Int.self_le_toNat _) (Nat.cast_nonneg q)
  rw [Data2.fn248, Int.toNat_le, hR]
  push_cast
  linarith

variable [Infinite K]
theorem eq_ge_zero_smul (hq : ZeroLtAndMulAdd K q) (D D' : Data2 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) {p : K × K} (hp : p ≠ 0) :
    D'.eqGtTheoremPred.eq20 p = (q : ℝ≥0) • D.eqGtTheoremPred.eq20 (p.1 ^ q, p.2 ^ q) := by
  have hp' : (p.1 ^ q, p.2 ^ q) ≠ 0 := fun h0 => hp (by
    rw [Prod.ext_iff] at h0 ⊢
    exact ⟨pow_eq_zero_iff hq.1.ne' |>.1 h0.1, pow_eq_zero_iff hq.1.ne' |>.1 h0.2⟩)
  refine RFiltration.eq388 (fun a => ?_) ?_
  · rw [RFiltration.smul_step_step (by exact_mod_cast hq.1.ne'), Data2.step_eq_theoremPred, Data2.step_eq_theoremPred, NNReal.coe_natCast]
    have idx := le_mul_div hq.1 D D' (by simp only [Data2.eq_add, hR, Finset.mul_sum]) a
    let 𝔟 : SatIsSaturatedNamespace M := ⟨fn2.pull q (D.add3 (D.fn248 (a / q))), pull_isSaturated hq (D.add_isSaturated _) (D.add_isSaturated _).mul⟩
    have le : D'.theoremPredEq (D'.fn248 a) ≤ 𝔟 := by
      refine D'.theoremPred_le ((eq_pull hq D D' hg hz hR _).trans_le (pull_le_pull fun r hr => D.le_add16 ?_))
      exact Nat.le_of_lt_succ (Nat.lt_of_not_le fun h => by have := (lt_add_sub_one hr _ _).1 h; omega)
    exact (SatIsSaturatedNamespace.le244 le p).trans (iSup_le fun e => pull_map_binaryMonomials_le hq.1 p e fun n =>
      le_iSup (fun n => ((D.theoremPredEq (D.fn248 (a / q))).b n).map (binaryMonomials (p.1 ^ q, p.2 ^ q) n)) n)
  · simp only [RFiltration.smul_average_eq_mul, D.average_eq_sum_average hp', D'.average_eq_sum_average hp, hz, Finset.mul_sum, le_refl]

theorem eq_ge_zero_smul_one_pow (hq : ZeroLtAndMulAdd K q) (D D' : Data2 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) {p : K × K} (hp : p ≠ 0) :
    D'.eqGtTheoremPred.eq20 p = (q : ℝ≥0) • D.eqGtTheoremPred.eq20 (p.1 ^ q, p.2 ^ q) := by
  let E : Data2 M k := ⟨D'.g, D'.det, D'.field16, D'.z, fun v => q * D.R v, fun v => hz v ▸ (D.int v).smul q⟩
  have := smul_eq_aux_sum E D' (Function.Embedding.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp [E])
    (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
  rw [← eq_ge_zero_smul hq D E hg hz (fun _ => rfl) hp]
  simpa using this

end ExistsFinFintypeEq
end ProjLine
end CoreLib
