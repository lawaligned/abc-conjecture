import Arithmetic.ExplicitBounds.CountingFieldsBounds.ImpFieldNumberImpFieldCharImp

section

noncomputable section
open NumberField Module CountingFields2

namespace ExplicitBounds2.CountingFieldsBounds2.NSFieldNumberField2.NSAddOneMul
open Arithmetic2 Arithmetic2.Variants2 Arithmetic2.Variants2.ExplicitInequalities2 Arithmetic2.Variants2.ExplicitInequalities2.Torsion2

theorem discr_natAbs_le_pow_finrank_pow_add (dvd : NSFieldNumberField.NSFieldCharZero.FieldNumberFieldZero) (K : Type) [Field K]
    [NumberField K] (m : ℕ)
    (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) :
    (discr K).natAbs ≤ m ^ (finrank ℚ K ^ 2 + 1) := by
  have hd : (discr K).natAbs ∣ m ^ finrank ℚ K ^ 2 := by
    have := Int.natAbs_dvd_natAbs.mpr (dvd K m hm h)
    simpa [Int.natAbs_pow] using this
  calc (discr K).natAbs ≤ m ^ finrank ℚ K ^ 2 := Nat.le_of_dvd (pow_pos hm _) hd
    _ ≤ m ^ (finrank ℚ K ^ 2 + 1) := Nat.pow_le_pow_right hm (Nat.le_succ _)

theorem add_one_mul_add_one_sub_one (n g : ℕ) :
    (((n + 1) * (g + 1) - 1 : ℕ) : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) * ((g : ℝ) + 1) := by
  have h : 1 ≤ (n + 1) * (g + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [Nat.cast_sub h]
  push_cast
  ring

theorem pow_add_one_pow_one_div_add (m n g : ℕ) :
    ((m ^ (n + 1) : ℕ) : ℝ) ^ (1 / (((n + 1) * (g + 1) - 1 : ℕ) + 1 : ℝ)) =
        (m : ℝ) ^ (1 / (g + 1 : ℝ)) := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hg : (g : ℝ) + 1 ≠ 0 := by positivity
  rw [add_one_mul_add_one_sub_one, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
  congr 1
  field_simp

end ExplicitBounds2.CountingFieldsBounds2.NSFieldNumberField2.NSAddOneMul

namespace ExplicitBounds2.CountingFieldsBounds2.NSFieldNumberField2
open Arithmetic2 Arithmetic2.Variants2 Arithmetic2.Variants2.ExplicitInequalities2 Arithmetic2.Variants2.ExplicitInequalities2.Torsion2

theorem impField2 : ImpFieldNumberImpZeroLtImp := by
  intro C dvd core d g m hm
  have hmM : m ≤ m ^ (d ^ 2 + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) m
  obtain ⟨hfin, hcard⟩ := core d ((d ^ 2 + 1) * (g + 1) - 1) m (m ^ (d ^ 2 + 1)) hm hmM
  have hsub : {K : Subfields2 | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m} ⊆
      {K : Subfields2 | finrank ℚ K.1 = d ∧ (discr K.1).natAbs ≤ m ^ (d ^ 2 + 1) ∧
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m} := by
    rintro K ⟨hK, hp⟩
    refine ⟨hK, ?_, hp⟩
    have := NSAddOneMul.discr_natAbs_le_pow_finrank_pow_add dvd K.1 m hm hp
    rwa [hK] at this
  refine ⟨hfin.subset hsub, ?_⟩
  calc (Set.ncard _ : ℝ) ≤ _ := by exact_mod_cast Set.ncard_le_ncard hsub hfin
    _ ≤ C d ((d ^ 2 + 1) * (g + 1) - 1) *
        ((m ^ (d ^ 2 + 1) : ℕ) : ℝ) ^ (1 / (((d ^ 2 + 1) * (g + 1) - 1 : ℕ) + 1 : ℝ)) := hcard
    _ = powAddOne C d g * (m :        ℝ) ^ (1 / (g + 1 : ℝ)) := by
      rw [NSAddOneMul.pow_add_one_pow_one_div_add];         rfl

end ExplicitBounds2.CountingFieldsBounds2.NSFieldNumberField2
