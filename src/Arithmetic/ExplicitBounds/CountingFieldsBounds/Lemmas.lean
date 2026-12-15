import Arithmetic.ExplicitBounds.CountingFieldsBounds.ImpFieldNumberImpFieldCharImp
import Arithmetic.ExplicitBounds.NSFieldNumberField.HeightOneAlgebraMapGen

section

noncomputable section
open NumberField Module CountingFields2

namespace ExplicitBounds2.CountingFieldsBounds2.NSFieldNumberField2

theorem impZero : ImpZeroLtImp := by
  intro C hC d l g hl K _ _ hd
  classical
  have hm : 0 < (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  have hbound := hC d l g hl K {c : ClassGroup (𝓞 K) // c ^ l = 1} (discr K).natAbs
    (fun c => algebraMap (𝓞 K) K (NSFieldNumberField.NSFieldCharZero.NSEq32.gen l c)) hd hm
    (fun p _ h => by simpa using Int.natAbs_dvd_natAbs.mpr h)
    (fun c => ⟨by simpa using NSFieldNumberField.NSFieldCharZero.NSEq32.gen_ne_zero l c,
        NSFieldNumberField.NSFieldCharZero.NSEq32.heightOne_algebraMap_gen _ l c⟩)
    (fun i j h => NSFieldNumberField.NSFieldCharZero.NSEq32.eq94 l hl i j h)
  have habs : ((discr K).natAbs : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [Nat.card_eq_fintype_card, ← habs]
  exact hbound

end ExplicitBounds2.CountingFieldsBounds2.NSFieldNumberField2
