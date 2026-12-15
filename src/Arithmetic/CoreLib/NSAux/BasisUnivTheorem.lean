module

public import Mathlib

@[expose] public section

open Finset Filter Topology Polynomial

namespace CoreLib.NSAux17

def fn144 {N : ℕ} (ρ : Fin N) : ℚ := (ρ : ℕ)

theorem injective_eq {N : ℕ} : Function.Injective (fn144 (N := N)) :=
  fun _ _ h => Fin.ext (Nat.cast_injective h)

noncomputable def basisUnivTheorem {N : ℕ} (j : Fin N) : ℚ[X] := Lagrange.basis univ fn144 j

theorem basisUniv_eval_eq_one {N : ℕ} (j k : Fin N) : (basisUnivTheorem j).eval (fn144 k) = if j = k then 1 else 0 := by
  split_ifs with h
  · subst h
    exact Lagrange.eval_basis_self injective_eq.injOn (mem_univ _)
  · exact Lagrange.eval_basis_of_ne h (mem_univ _)

theorem basisUniv_natDegree_le {N : ℕ} (j : Fin N) : (basisUnivTheorem j).natDegree ≤ N := by
  rw [basisUnivTheorem, Lagrange.natDegree_basis injective_eq.injOn (mem_univ _)]
  simp

theorem coeff_eq_sum_fin {N : ℕ} (p : ℚ[X]) (hp : p.natDegree < N) (k : ℕ) :
    p.coeff k = ∑ ρ : Fin N, (basisUnivTheorem ρ).coeff k * p.eval (fn144 ρ) := by
  have hd : p.degree < (univ : Finset (Fin N)).card := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  conv_lhs => rw [Lagrange.eq_interpolate injective_eq.injOn hd]
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, basisUnivTheorem]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem sum_fin_basisUniv_coeff {N m : ℕ} (hm : m < N) (k : ℕ) :
    ∑ ρ : Fin N, (basisUnivTheorem ρ).coeff k * fn144 ρ ^ m = if k = m then 1 else 0 := by
  have := coeff_eq_sum_fin (X ^ m : ℚ[X]) (by simpa using hm) k
  simpa [coeff_X_pow] using this.symm

theorem le48 {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra hab
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  rw [div_lt_iff₀ (by linarith)] at hn
  have := h n
  nlinarith

theorem le67 {a b G : ℝ} (D : ℕ) (hG : 0 ≤ G)
    (h : ∀ n : ℕ, n * a ≤ n * b + G * Real.log (D * n + 1)) : a ≤ b := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  set δ := η / (G * D + 1) with hδ
  have h6 : 0 < δ := by positivity
  have hGδ : G * D * δ ≤ η := by
    rw [hδ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  refine le48 (c := G * (δ - Real.log δ)) fun n => (h n).trans ?_
  have h1 := Real.log_le_sub_one_of_pos (x := δ * (D * n + 1)) (by positivity)
  rw [Real.log_mul h6.ne' (by positivity)] at h1
  have h2 : G * Real.log (D * n + 1) ≤ G * (δ * (D * n + 1) - Real.log δ) :=
    mul_le_mul_of_nonneg_left (by linarith) hG
  have h3 := mul_le_mul_of_nonneg_left hGδ (Nat.cast_nonneg (α := ℝ) n)
  nlinarith

end CoreLib.NSAux17
