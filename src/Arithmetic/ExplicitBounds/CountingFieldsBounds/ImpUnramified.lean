import Arithmetic.ExplicitBounds.CountingFieldsBounds.ImpFieldNumberImpFieldCharImp

section

noncomputable section
namespace ExplicitBounds2.CountingFieldsBounds2.NSFieldNumberField2
open NumberField Module CountingFields2

namespace NSSubfieldsAbsFinrank

theorem subfields2_abs_finrank_one (d D : ℕ) :
    {K : Subfields2 | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} ⊆
      {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ D} := by
  rintro K ⟨hd, hD⟩
  exact ⟨hd, fun p _ hp => hD ▸ Int.natCast_dvd.1 hp⟩

end NSSubfieldsAbsFinrank

theorem impUnramified : ImpUnramifiedOutsideWith2Imp := by
  intro C hC d g D hD
  obtain ⟨hfin, hcard⟩ := hC d g D hD
  have hsub := NSSubfieldsAbsFinrank.subfields2_abs_finrank_one d D
  exact ⟨hfin.subset hsub, le_trans (Nat.cast_le.2 (Set.ncard_le_ncard hsub hfin)) hcard⟩

end ExplicitBounds2.CountingFieldsBounds2.NSFieldNumberField2
