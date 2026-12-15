import Arithmetic.ExplicitBounds.NSFieldNumberField.MapSubOne
import Mathlib.Data.Set.Card.Arithmetic

section

noncomputable section
namespace ExplicitBounds2.NSFieldNumberField.NSFieldCharZero.NSAbsFinrankOne
open CountingFields2 NumberField Module

def absFinrankOneEqAnd (d D : ℕ) : Set Subfields2 := {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D}

def fn102 (d m : ℕ) : Set Subfields2 :=
  {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}

theorem absFinrank_subset (d D : ℕ) : absFinrankOneEqAnd d D ⊆ fn102 d D := by
  rintro K ⟨hd, hD⟩
  exact ⟨hd, fun p _ hp => hD ▸ Int.natCast_dvd.1 hp⟩

theorem subfields2_abs_finrank_one_eq_and_abs (d : ℕ) (X : ℝ) :
    {K : Subfields2 | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} ⊆ ⋃ D ∈ Finset.Icc 1 ⌊X⌋₊,
        absFinrankOneEqAnd d D := by
  rintro K ⟨hd, hX⟩
  have h0 : (discr K.1).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero K.1)
  have hcast : ((discr K.1).natAbs : ℝ) = |(discr K.1 : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  simp only [Set.mem_iUnion, Finset.mem_Icc]
  exact ⟨_, ⟨Nat.one_le_iff_ne_zero.2 h0, Nat.le_floor (hcast ▸ hX)⟩, hd, rfl⟩

end ExplicitBounds2.NSFieldNumberField.NSFieldCharZero.NSAbsFinrankOne
