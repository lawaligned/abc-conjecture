import Arithmetic.Roth.Subspace.Kappa
section

namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
theorem one_le_supLe {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) : 1 ≤ supLePow r a := by
  unfold supLePow
  split_ifs with h
  · exact le_rfl
  · rw [not_le] at h
    exact Nat.div_pos (by nlinarith) (by omega)

theorem supLe_sub_one_mul {N : ℕ} (r : ℕ) (a : Fin N → ℕ) :
    (supLePow r a - 1) * r ≤ Finset.univ.sup a := by
  unfold supLePow
  split_ifs with h
  · simp
  · calc (Finset.univ.sup a / r - 1) * r ≤ Finset.univ.sup a / r * r :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ Finset.univ.sup a := Nat.div_mul_le_self _ _

theorem sup_le_sum {N : ℕ} (a : Fin N → ℕ) : Finset.univ.sup a ≤ ∑ i, a i :=
  Finset.sup_le fun i _ => Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)

theorem divSup_le_pow {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) (i : Fin N) :
    divSupLeDef r a i ≤ r ^ 2 := by
  have hai : a i ≤ Finset.univ.sup a := Finset.le_sup (Finset.mem_univ i)
  unfold divSupLeDef supLePow
  split_ifs with h
  · simpa using hai.trans h
  · rw [not_le] at h
    set M := Finset.univ.sup a
    have hr0 : 0 < r := by omega
    have hk : 1 ≤ M / r := Nat.div_pos (by nlinarith) hr0
    have hlt : M < M / r * r + r := Nat.lt_div_mul_add hr0
    have hM : M ≤ M / r * r ^ 2 := by nlinarith
    calc a i / (M / r) ≤ M / (M / r) := Nat.div_le_div_right hai
      _ ≤ r ^ 2 := Nat.div_le_of_le_mul (by linarith)

theorem add_one_le_supLe {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) (i : Fin N) :
    a i + 1 ≤ supLePow r a * divSupLeDef r a i + supLePow r a := by
  have hk := one_le_supLe hr a
  have h1 := Nat.div_add_mod (a i) (supLePow r a)
  have h2 := Nat.mod_lt (a i) (show 0 < supLePow r a by omega)
  unfold divSupLeDef
  omega

theorem finImp10 : FinImpLe := by
  intro N r a hr
  have hk := one_le_supLe hr a
  have hsum : (∑ i, a i) + N ≤ supLePow r a * (∑ i, divSupLeDef r a i) + N * supLePow r a := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => add_one_le_supLe hr a i
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using this
  have h6 : (supLePow r a - 1) * r ≤ ∑ i, a i :=
    (supLe_sub_one_mul r a).trans (sup_le_sum a)
  refine ⟨divSup_le_pow hr a, ?_, hk, fun h1 => ?_⟩
  · set A := ∑ i, a i
    set E := ∑ i, divSupLeDef r a i
    set k := supLePow r a
    have h8 : ((k : ℝ) - 1) * r ≤ A := by
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by push_cast [Nat.cast_sub hk]; ring
      rw [← this]; exact_mod_cast h6
    have hsum' : (A : ℝ) + N ≤ k * E + N * k := by exact_mod_cast hsum
    have h9 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have h10 : (k : ℝ) - 1 ≤ A / r := by rw [le_div_iff₀ h9]; exact h8
    have hN : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    have := mul_le_mul_of_nonneg_left h10 hN
    rw [mul_div_assoc]
    nlinarith
  · unfold supLePow
    split_ifs with h
    · exact h1
    · exact (Nat.div_le_self _ _).trans (sup_le_sum a)

end ExplicitBounds2.SubspaceTheorem2
