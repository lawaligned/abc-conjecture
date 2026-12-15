module

public import Arithmetic.CoreLib.NSAbsFinEq.UnitEqGtEqGt

@[expose] public section

open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq.NSAux7

variable {n : ℕ} (o : Fin n)

theorem sum_eqZero_mul_eq (t : ℝ≥0) (f : Fin n → ℝ) : ∑ j, (eqZeroDef o t j : ℝ) * f j = t * f o := by
  simp [eqZeroDef, apply_ite NNReal.toReal]

theorem eqZero_eq_le_zero (t : ℝ≥0) (l : ℕ) : fn162 (eqZeroDef o t) l = if l ≤ (o : ℕ) then t else 0 := by
  rw [fn162, Finset.sum_eq_single o (fun j _ hj => by simp [eqZeroDef, hj]) (by simp)]
  simp [eqZeroDef]

theorem eqLt_add_one_eq (i : ℕ) : eqLtOne o (i + 1) = eqLtOne o i + eqZeroDef o 1 := by
  funext j
  simp only [eqLtOne, eqZeroDef, Pi.add_apply]
  split_ifs <;> simp

theorem eqLt_eq_zero (i : ℕ) {l : ℕ} (h : (o : ℕ) < l) : fn162 (eqLtOne o i) l = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [eqLtOne, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | omega | rfl

theorem eqLt_sub_eqZero_eq (i : ℕ) (j : Fin n) : (eqLtOne o i j : ℝ) - eqZeroDef o i j = if (j : ℕ) < o then 1 else 0 := by
  simp only [eqLtOne, eqZeroDef, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | omega | simp

private theorem sum_lt_sum_mem (f : ℕ → ℝ) :
    ∑ j : Fin n, (if (j : ℕ) < o then f j else 0) = ∑ j ∈ Finset.range o, f j := by
  rw [Fin.sum_univ_eq_sum_range fun j => if j < (o : ℕ) then f j else 0, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem sum_fin_sum_fin_eqLt_sub_eqZero (i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((eqLtOne o i j : ℝ) - eqZeroDef o i j) * (eqLtOne o i j' - eqZeroDef o i j') * (min (j : ℕ) j' + 1) ≤ (o : ℕ) ^ 2 * n / 2 := by
  have inner : ∀ j : Fin n, ∑ j' : Fin n,
      ((eqLtOne o i j : ℝ) - eqZeroDef o i j) * (eqLtOne o i j' - eqZeroDef o i j') * (min (j : ℕ) j' + 1) =
      if (j : ℕ) < o then ∑ j' ∈ Finset.range o, ((min (j : ℕ) j' : ℕ) + 1 : ℝ) else 0 := fun j => by
    rw [← sum_lt_sum_mem]
    simp only [eqLt_sub_eqZero_eq]
    split_ifs <;> simp
  simp only [inner]
  rw [sum_lt_sum_mem o fun j => ∑ j' ∈ Finset.range o, ((min j j' : ℕ) + 1 : ℝ), sum_mem_range_sum2]
  have hn : ((o : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast o.2
  rcases (o : ℕ).eq_zero_or_pos with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ (o : ℕ) := by exact_mod_cast h
    have h₂ : ((o : ℕ) : ℝ) ^ 2 * ((o : ℕ) + 1) ≤ (o : ℕ) ^ 2 * n := by gcongr
    have h₃ : 0 ≤ ((o : ℕ) : ℝ) * ((o : ℕ) + 1) * ((o : ℕ) - 1) := by
      have := sub_nonneg.2 h1
      positivity
    linarith

end CoreLib.NSAbsFinEq.NSAux7
