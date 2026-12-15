import Arithmetic.ExplicitBounds.NSZeroLeOne.Defs
import Arithmetic.AbcStatement.Radical
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section

namespace ExplicitBounds2.NSZeroLeOne

open NumberField

theorem add_one_le_add_log_and_mul (F : Type) [Field F] [NumberField F] (y : F) :
    AbcStatement2.ht (y + 1) ≤ AbcStatement2.ht y + Real.log 2 ∧ AbcStatement2.ht (2 * y) ≤ AbcStatement2.ht y + Real.log 2 ∧
      AbcStatement2.ht y⁻¹ = AbcStatement2.ht y ∧ AbcStatement2.ht (y ^ 2) = 2 * AbcStatement2.ht y ∧
      AbcStatement2.ht (-y) = AbcStatement2.ht y := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := mod_cast Module.finrank_pos
  have pdeg : ((Height.totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F :=
    mod_cast totalWeight_eq_finrank F
  have h2 : Height.logHeight₁ (2 : F) ≤ Module.finrank ℚ F * Real.log 2 := by
    have := Height.logHeight₁_add_le (1 : F) 1
    rw [Height.logHeight₁_one, pdeg] at this
    norm_num at this ⊢
    linarith
  have h1 := Height.logHeight₁_add_le y (1 : F)
  rw [Height.logHeight₁_one, pdeg] at h1
  have h3 := Height.logHeight₁_mul_le (2 : F) y
  have key (a b : ℝ) (h : a ≤ Module.finrank ℚ F * Real.log 2 + b) :
      a / Module.finrank ℚ F ≤ b / Module.finrank ℚ F + Real.log 2 := by
    rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
    linarith
  unfold AbcStatement2.ht
  rw [Height.logHeight₁_inv, Height.logHeight₁_pow, Height.logHeight₁_neg]
  exact ⟨key _ _ (by linarith), key _ _ (by linarith), rfl, by push_cast; ring, rfl⟩

private theorem mul_one_add_inv {F : Type} [Field F] [NumberField F] (y : F) :
    AbcStatement2.ht (2 * (1 + y)⁻¹ - 1) ≤ AbcStatement2.ht y + 3 * Real.log 2 := by
  obtain ⟨A, -, -, -, -⟩ := add_one_le_add_log_and_mul F y
  obtain ⟨-, -, B, -, -⟩ := add_one_le_add_log_and_mul F (y + 1)
  obtain ⟨-, C, -, -, -⟩ := add_one_le_add_log_and_mul F (y + 1)⁻¹
  obtain ⟨-, -, -, -, D⟩ := add_one_le_add_log_and_mul F (2 * (y + 1)⁻¹)
  obtain ⟨E, -, -, -, -⟩ := add_one_le_add_log_and_mul F (-(2 * (y + 1)⁻¹))
  obtain ⟨-, -, -, -, G⟩ := add_one_le_add_log_and_mul F (-(2 * (y + 1)⁻¹) + 1)
  have e : 2 * (1 + y)⁻¹ - 1 = -(-(2 * (y + 1)⁻¹) + 1) := by rw [add_comm y]; ring
  calc AbcStatement2.ht (2 * (1 + y)⁻¹ - 1) = AbcStatement2.ht (-(2 * (y + 1)⁻¹) + 1) := e ▸ G
    _ ≤ AbcStatement2.ht (2 * (y + 1)⁻¹) + Real.log 2 := D ▸ E
    _ ≤ AbcStatement2.ht (y + 1) + Real.log 2 + Real.log 2 := by
      gcongr
      exact B ▸ C
    _ ≤ AbcStatement2.ht y + Real.log 2 + Real.log 2 + Real.log 2 := by gcongr
    _ = AbcStatement2.ht y + 3 * Real.log 2 := by ring

theorem mul_sub_le_mulDiv {F : Type} [Field F] [NumberField F] (X : F) (hX : X ≠ -1) :
    2 * AbcStatement2.ht X - 5 ≤ AbcStatement2.ht (mulDivOne X) ∧ AbcStatement2.ht (mulDivOne X) ≤ 2 * AbcStatement2.ht X + 5 := by
  have hX1 : 1 + X ≠ 0 := fun h => hX (eq_neg_of_add_eq_zero_right h)
  have h6 : 7 * Real.log 2 < 5 := by linarith [Real.log_two_lt_d9]
  set Y := 2 * (1 + X)⁻¹ - 1 with h8
  have hXY : 2 * (1 + Y)⁻¹ - 1 = X := by
    rw [h8, add_sub_cancel]
    field_simp
    ring
  have h9 : mulDivOne X = -(Y ^ 2) + 1 := by
    rw [mulDivOne, h8]
    field_simp
    ring
  have hY := mul_one_add_inv Y
  rw [hXY] at hY
  have hX' := mul_one_add_inv X
  rw [← h8] at hX'
  obtain ⟨-, -, -, hsq, -⟩ := add_one_le_add_log_and_mul F Y
  obtain ⟨h10, -, -, -, -⟩ := add_one_le_add_log_and_mul F (-(Y ^ 2))
  obtain ⟨-, -, -, -, h11⟩ := add_one_le_add_log_and_mul F (Y ^ 2)
  obtain ⟨halfPerimeter, -, -, -, -⟩ := add_one_le_add_log_and_mul F (-mulDivOne X)
  obtain ⟨-, -, -, -, h14⟩ := add_one_le_add_log_and_mul F (mulDivOne X)
  rw [← h9, h11, hsq] at h10
  rw [show -mulDivOne X + 1 = Y ^ 2 by rw [h9]; ring, h14, hsq] at halfPerimeter
  have lin (a b c : ℝ) (hab : a ≤ b + 3 * Real.log 2) (hba : b ≤ a + 3 * Real.log 2)
      (hcb : c ≤ 2 * b + Real.log 2) (hbc : 2 * b ≤ c + Real.log 2) :
      2 * a - 5 ≤ c ∧ c ≤ 2 * a + 5 := by
    constructor <;> linarith
  exact lin _ _ _ hY hX' h10 halfPerimeter

end ExplicitBounds2.NSZeroLeOne
