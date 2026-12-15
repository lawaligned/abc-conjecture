import Arithmetic.ExplicitBounds.Zero.HeightResidueShort
import Arithmetic.ExplicitBounds.NSAddCardAdd.SupEqLeMulAdd
import Arithmetic.ExplicitBounds.NSAlgAlgEq.FactPrime2

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V CoreLib CoreLib.JetTheory.Jet MvPolynomial Arithmetic2.V.EffectiveForm

private theorem mul_add_le4 {a : ℕ} {G G' : ℕ → ℕ} (hG : Pred28 a G G') (g : ℕ) :
    6 * g + 6 ≤ G' g := by
  obtain ⟨⟨hmono, x2⟩, EqOneAndEqOne⟩ := hG
  have h6 : ∀ b, (b + 2) ^ 3 ≤ G b := fun b => by
    refine le_trans ?_ (x2 b)
    have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
    calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
  have hle : ∀ b, b ≤ G b := fun b =>
    (le_trans (by omega) (Nat.le_self_pow (by norm_num) (b + 2))).trans (h6 b)
  have h8 : G^[1] g ≤ G^[9] g := hmono.monotone_iterate_of_le_map (hle g) (by norm_num)
  have h9 : 6 * g + 6 ≤ (g + 2) ^ 3 := by
    ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  calc 6 * g + 6 ≤ (g + 2) ^ 3 := h9
    _ ≤ G g := h6 g
    _ = G^[1] g := rfl
    _ ≤ G^[9] g := h8
    _ ≤ G' g := EqOneAndEqOne g

theorem HeightResidueShort.predImp_fintypeMv4 : PredImpStructure NSAddCardAdd.FintypeMvPolynomialIdealMvPolynomialImp := by
  intro a G G' hG γ Φ B _ _ _ s 𝓜 I g hH hC hB
  exact ⟨NSAlgAlgEq.supEqGtSupEqAdd 𝓜,
    (NSAddCardAdd.supEq_le_mul_add hB).trans (mul_add_le4 hG g),
    NSAddCardAdd.isUnit_eq_gt_map NSAlgAlgEq.factPrime40 𝓜 I hH hC⟩

end ExplicitBounds2.NS393.Zero4
