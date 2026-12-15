module

public import Arithmetic.CoreLib.GlobalSystem.SumPrimesNe
import Arithmetic.CoreLib.GlobalSystem.SumSumSumCommTheoremSub

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace GlobalSystem
variable {A : GlobalSystem}

structure SubWordMatrix (A : GlobalSystem) (ι κ₁ κ₂ μ θ : Type) [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ] [Fintype θ] where
  S : A.M.Sub ι
  word : A.Struct70 S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  r : ℝ
  bound : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r
  U : μ → A.M.Sub Unit
  steps : ∀ j, U j ∈ A.fn143
  T : A.M.Sub θ
  e : (κ₁ ⊕ κ₂) ⊕ μ ≃ ι ⊕ θ
  auxFlatAux : aux21 e (aux51 (aux51 (aux50 (aux23 g S)) (flat (aux23 g S))) (ProjLine.boxProd U)) = aux51 S T

namespace SubWordMatrix
variable {ι κ₁ κ₂ μ θ : Type} [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ] [Fintype θ]
  (c : SubWordMatrix A ι κ₁ κ₂ μ θ)
def mul2 : ℝ := A.fn119 c.g c.S + A.fn119 (eqInlOne κ₁ κ₂) (aux23 c.g c.S) - FinSystem.dimOf c.S * c.r - sumLogOne c.g -
  ∑ j, Real.binEntropy (FinSystem.dimOf (c.U j))
theorem aux26 (q N : ℕ) {α s : ℝ} (h : A.ExistsFinImp5 (aux10 N c.S) (α - c.r) s) :
    A.ExistsFinImp5 (aux10 (N * (q + 1)) c.S) α
      ((α - c.r) * (N * FinSystem.dimOf c.S) + q * (s - N * ∑ j, Real.binEntropy (FinSystem.dimOf (c.U j))) +
        (q + 1) * N * (A.fn119 c.g c.S + A.fn119 (eqInlOne κ₁ κ₂) (aux23 c.g c.S) - sumLogOne c.g)) := by
  have hw : A.Struct70 (aux23 c.g c.S) := struct_map_sub _ c.word
  have hl := (NSEq5.dimOf_flat_add_dimOf (aux23 c.g c.S)).trans (NSEq5.dimOf_aux_eq_dimOf2 c.inj c.S)
  have hmid := NSEq5.existsFin_aux_sub_mul c.steps ⟨c.e, c.auxFlatAux⟩ hl N h
  rw [← NSEq5.flat_auxSum_eq_aux, ← NSEq5.aux_auxSum_eq_aux] at hmid
  have h6 := NSEq5.existsFin_aux_add_one (NSEq5.struct_auxSum N hw) hmid q
  rw [NSEq5.eqInl_auxSum_eq_mul N hw, ← (NSEq5.aux_auxSum N _).dimOf_eq_dimOf3, NSEq5.dimOf_aux_eq_mul, NSEq5.dimOf_aux_eq_dimOf2 c.inj] at h6
  have e := ((NSEq5.aux_auxSum N (aux23 c.g c.S)).symm.aux10 (q + 1)).trans (NSEq5.aux_mul _ _ _)
  refine (NSEq5.existsFin_aux_add_mul c.inj c.word c.bound _ (e.existsFin5 h6)).mono (le_of_eq ?_)
  push_cast
  ring

private theorem sum_mem_range_add_one_sub_one (L : ℝ) (k : ℕ) : ∑ j ∈ Finset.range (k + 1), (L - 1) ^ j * L ^ (k + 1 - j) =
    (L - 1) * ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) + L ^ (k + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.add_sub_add_right, pow_zero, one_mul, Nat.sub_zero, add_left_inj]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem pow_mul_div_le {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : L = 2 * k) :
    L ^ k * (k / 2) ≤ ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h6 : 0 < L := by linarith
  have h (j : ℕ) (hj : j ∈ Finset.range k) : L ^ k / 2 ≤ (L - 1) ^ j * L ^ (k - j) := by
    have hjk := (Finset.mem_range.1 hj).le
    have hb := one_add_mul_le_pow (a := -L⁻¹) (by linarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ L)]) j
    have hj2 : (j : ℝ) * L⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ h6]
      linarith [(Nat.cast_le (α := ℝ)).2 hjk]
    have e : (L - 1) ^ j * L ^ (k - j) = L ^ k * (1 + -L⁻¹) ^ j := by
      rw [show L - 1 = L * (1 + -L⁻¹) by field_simp; ring, mul_pow, mul_right_comm, ← pow_add,
        Nat.add_sub_cancel' hjk]
    rw [e, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_pos h6 k).le
  calc L ^ k * (k / 2) = ∑ _j ∈ Finset.range k, L ^ k / 2 := by simp; ring
    _ ≤ _ := Finset.sum_le_sum h

set_option linter.unusedVariables false in
theorem fn263 (hc : 0 ≤ c.mul2) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (α : ℝ) : A.ExistsFinImp5 (aux10 (L ^ k) c.S) α
    (α * (L ^ k * FinSystem.dimOf c.S) + c.mul2 * ∑ j ∈ Finset.range k, ((L : ℝ) - 1) ^ j * L ^ (k - j)) := by
  obtain ⟨q, rfl⟩ : ∃ q, L = q + 1 := ⟨L - 1, by omega⟩
  induction k generalizing α with
  | zero => exact (ExistsFinImp5.mul_dimOf _ α).mono (by rw [NSEq5.dimOf_aux_eq_mul]; simp)
  | succ k ih =>
    rw [pow_succ (q + 1) k, sum_mem_range_add_one_sub_one]
    refine (c.aux26 q _ (ih (α - c.r))).mono ?_
    have hH : 0 ≤ ((q : ℝ) + 1) ^ k * ∑ j, Real.binEntropy (FinSystem.dimOf (c.U j)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => NSEq5.zero_le_binEntropy_dimOf _)
    unfold mul2
    push_cast
    rw [pow_succ]
    linarith

theorem mul_le_zero : c.mul2 ≤ 0 := by
  by_contra hpos
  have hpos : 0 < c.mul2 := not_le.1 hpos
  obtain ⟨B, hB⟩ := existsFin11 c.word
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (2 * B / c.mul2))
  have h6 : 0 < k := by exact_mod_cast (le_max_left _ _).trans_lt hk
  have h8 : 2 * B < k * c.mul2 := (div_lt_iff₀ hpos).1 ((le_max_right _ _).trans_lt hk)
  have h := hB.le _ (c.fn263 hpos.le (2 * k) (by omega) k 0)
  have h' := mul_le_mul_of_nonneg_left (pow_mul_div_le h6 (L := ((2 * k : ℕ) : ℝ)) (by simp)) hpos.le
  have hL : (0 : ℝ) < ((2 * k : ℕ) : ℝ) ^ k := by positivity
  rw [Nat.cast_pow] at h
  nlinarith

end SubWordMatrix

end GlobalSystem
end CoreLib
