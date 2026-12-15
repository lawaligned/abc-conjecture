module

public import Arithmetic.CoreLib.ModP.MaxNatPowEqMul

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace CoreLib.ModP.NSContinuousGeZero

variable {k : Type} [Field k]

theorem wronskian_sub_mul_eq (f g : k[X]) (c : k) : wronskian f (g - C c * f) = wronskian f g := by
  simp only [wronskian, derivative_sub, derivative_mul, derivative_C]
  ring

theorem wronskian_natDegree_add_le {f g : k[X]} (hW : wronskian f g ≠ 0) :
    (wronskian f g).natDegree + 2 ≤ 2 * maxNatDegreeDef f g := by
  have hlt := natDegree_wronskian_lt_add hW
  have hf := natDegree_le_maxNat2 f g
  have hg := natDegree_le_maxNat f g
  by_cases hfg : f.natDegree = g.natDegree
  swap
  · omega
  have h9 : f ≠ 0 := fun e => hW (by simp [e])
  have hg0 : g ≠ 0 := fun e => hW (by simp [e])
  have hl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h9
  set c := g.leadingCoeff / f.leadingCoeff with hc
  have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hg0) hl
  rw [← wronskian_sub_mul_eq f g c] at hW ⊢
  have h6 : g - C c * f ≠ 0 := fun e => hW (by simp [e])
  have h8 : (g - C c * f).degree < g.degree := by
    refine degree_sub_lt_left ?_ hg0 ?_
    · rw [degree_C_mul hc0, degree_eq_natDegree h9, degree_eq_natDegree hg0, hfg]
    · rw [leadingCoeff_mul, leadingCoeff_C, hc, div_mul_cancel₀ _ hl]
  have h₁ := natDegree_lt_natDegree h6 h8
  have h₂ := natDegree_wronskian_lt_add hW
  omega

theorem elimSub_maxNat_elimEq_le {f g : k[X]} (hW : wronskian f g ≠ 0) (v : OnePoint k) :
    elimSubNatDegree v (maxNatDegreeDef f g) (elimEqGtSubMul v f g) ≤ elimSubNatDegree v (2 * maxNatDegreeDef f g - 2) (wronskian f g) + 1 := by
  induction v using OnePoint.rec with
  | infty =>
    have hlt := natDegree_wronskian_lt_add hW
    have hg := natDegree_le_maxNat f g
    have hf := natDegree_le_maxNat2 f g
    simp only [elimSub_infty_eq_sub, elimEq_infty_eq]
    omega
  | coe v =>
    simp only [elimSub_onePoint_eq_rootMultiplicity, elimEq_onePoint_eq_sub]
    set q := g - C v * f with hq
    set o := rootMultiplicity v q
    have h₁ : (X - C v) ^ o ∣ q := pow_rootMultiplicity_dvd q v
    have h₂ : (X - C v) ^ (o - 1) ∣ derivative q := pow_sub_one_dvd_derivative_of_pow_dvd h₁
    have h₃ : (X - C v) ^ (o - 1) ∣ q := (pow_dvd_pow _ (Nat.sub_le o 1)).trans h₁
    have h₄ : (X - C v) ^ (o - 1) ∣ wronskian f g := by
      rw [← wronskian_sub_mul_eq f g v, ← hq]
      exact dvd_sub (h₂.mul_left _) (h₃.mul_left _)
    have := (le_rootMultiplicity_iff hW).2 h₄
    omega

theorem sum_mem_elimSub_maxNat {f g : k[X]} (hW : wronskian f g ≠ 0) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, elimSubNatDegree v (maxNatDegreeDef f g) (elimEqGtSubMul v f g) + 2 ≤ 2 * maxNatDegreeDef f g + N.card := by
  have h8 := wronskian_natDegree_add_le hW
  have h₁ := sum_mem_elimSub_le hW (D := 2 * maxNatDegreeDef f g - 2) (by omega) N
  have h₂ := Finset.sum_le_sum fun v (_ : v ∈ N) => elimSub_maxNat_elimEq_le hW v
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h₂
  omega

theorem eq_mul5 {f g : k[X]} (hD : maxNatDegreeDef f g = 1) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    (hfix : ∀ v ∈ N, elimSubNatDegree v 1 (elimEqGtSubMul v f g) ≠ 0) : g = f * X := by
  by_contra h6
  have hq : g - f * X ≠ 0 := sub_ne_zero.2 h6
  have hf := natDegree_le_maxNat2 f g
  have hg := natDegree_le_maxNat f g
  have h8 : (g - f * X).natDegree ≤ max g.natDegree (f.natDegree + 1) :=
    (natDegree_sub_le _ _).trans (max_le_max le_rfl (natDegree_mul_le.trans (by simp)))
  have h₁ := sum_mem_elimSub_le hq (D := 2) (by omega) N
  have h₂ : ∀ v ∈ N, 1 ≤ elimSubNatDegree v 2 (g - f * X) := by
    intro v fn94
    have hv' := hfix v fn94
    induction v using OnePoint.rec with
    | infty =>
      simp only [elimSub_infty_eq_sub, elimEq_infty_eq] at hv' ⊢
      omega
    | coe v =>
      simp only [elimSub_onePoint_eq_rootMultiplicity, elimEq_onePoint_eq_sub] at hv' ⊢
      have h9 : (g - C v * f).IsRoot v := by
        by_contra hr
        exact hv' (rootMultiplicity_eq_zero hr)
      refine (rootMultiplicity_pos hq).2 ?_
      simpa [mul_comm] using h9
  have h₃ := Finset.sum_le_sum h₂
  rw [Finset.sum_const, h3] at h₃
  simp only [smul_eq_mul] at h₃
  omega

end CoreLib.ModP.NSContinuousGeZero
