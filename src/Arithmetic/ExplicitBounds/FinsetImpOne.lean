import Arithmetic.ExplicitBounds.ScaleStructLogLe.IccPowMul

namespace ExplicitBounds2

def OneLeImpAbsLeImp : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → Abs_leAbsLe Q x w → w ≤ w' →
  Abs_leAbsLe Q x w'

def FactOneLeAbsLeMul : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [Abs_leAbsLe Q x w]
  [Abs_leAbsLe Q y w'], Abs_leAbsLe Q (x * y) (w + w')

def FactLeAbsLeAddMax : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [Abs_leAbsLe Q x w]
  [Abs_leAbsLe Q y w'], Abs_leAbsLe Q (x + y) (max w w' + 1)

def FactOneLe : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [Abs_leAbsLe Q x w],
  Abs_leAbsLe Q (x ^ k) (k * w)

def FactOneLeAbsLeSqrt : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [Abs_leAbsLe Q x w],
  Abs_leAbsLe Q (√x) ((w + 1) / 2)

def FactLeAbsLe : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], Abs_leAbsLe Q (k : ℝ) k

def FinsetImpOne : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ),
  1 ≤ Q → (s.card : ℝ) ≤ Q ^ k → (∀ i ∈ s, Abs_leAbsLe Q (f i) w) → Abs_leAbsLe Q (∑ i ∈ s, f i) (k + w)

theorem oneLe12 : OneLeImpAbsLeImp := fun _ _ _ _ hQ hx hw =>
  ⟨hx.abs_le.trans (zpow_le_zpow_right₀ hQ hw)⟩

theorem factOne : FactOneLeAbsLeMul := by
  intro Q x y w w' hQ hx hy
  have h6 : 0 < Q := zero_lt_one.trans_le hQ.out
  refine ⟨?_⟩
  rw [abs_mul, zpow_add₀ h6.ne']
  exact mul_le_mul hx.abs_le hy.abs_le (abs_nonneg _) (zpow_nonneg h6.le _)

theorem factLe2 : FactLeAbsLeAddMax := by
  intro Q x y w w' hQ hx hy
  have h9 : (2 : ℝ) ≤ Q := hQ.out
  have h8 : (1 : ℝ) ≤ Q := by linarith
  have h1 := hx.abs_le.trans (zpow_le_zpow_right₀ h8 (le_max_left w w'))
  have h2 := hy.abs_le.trans (zpow_le_zpow_right₀ h8 (le_max_right w w'))
  have h3 : 0 ≤ Q ^ max w w' := zpow_nonneg (by linarith) _
  refine ⟨?_⟩
  rw [zpow_add_one₀ (by linarith)]
  nlinarith [abs_add_le x y]

theorem factOne3 : FactOneLe := by
  intro Q x w k hQ hx
  refine ⟨?_⟩
  rw [abs_pow, mul_comm, zpow_mul, zpow_natCast]
  gcongr
  exact hx.abs_le

theorem factOne2 : FactOneLeAbsLeSqrt := by
  intro Q x w hQ hx
  have h8 : (1 : ℝ) ≤ Q := hQ.out
  have h6 : 0 < Q := zero_lt_one.trans_le h8
  set m : ℤ := (w + 1) / 2
  have hx' : x ≤ Q ^ m * Q ^ m := by
    rw [← zpow_add₀ h6.ne']
    exact (le_abs_self x).trans (hx.abs_le.trans (zpow_le_zpow_right₀ h8 (by omega)))
  refine ⟨?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg x)]
  exact (Real.sqrt_le_sqrt hx').trans_eq (Real.sqrt_mul_self (zpow_nonneg h6.le m))

theorem factLe : FactLeAbsLe := by
  intro Q k hQ
  refine ⟨?_⟩
  rw [zpow_natCast, Nat.abs_cast]
  calc (k : ℝ) ≤ 2 ^ k := mod_cast Nat.lt_two_pow_self.le
    _ ≤ Q ^ k := by gcongr; exact hQ.out

theorem finsetImp : FinsetImpOne := by
  intro ι Q s f w k hQ hcard hf
  have h6 : 0 < Q := zero_lt_one.trans_le hQ
  refine ⟨?_⟩
  calc |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ _i ∈ s, Q ^ w := Finset.sum_le_sum fun i hi => (hf i hi).abs_le
    _ = s.card * Q ^ w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Q ^ k * Q ^ w := by gcongr
    _ = Q ^ ((k : ℤ) + w) := by rw [zpow_add₀ h6.ne', zpow_natCast]

end ExplicitBounds2
