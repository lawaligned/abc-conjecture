import Arithmetic.ExplicitBounds.NSDominates.LogMaxSmulLeLogPlus
import Arithmetic.ExplicitBounds.NSOneLeOne.NormDetNormLe
import Arithmetic.ExplicitBounds.NSOneLeOne.LogPlusLeMulAdd
import Arithmetic.ExplicitBounds.NSOneLeOne.MonicAndNatDegreeEq
import Arithmetic.ExplicitBounds.NSOneLeOne.FinrankEq

noncomputable section

namespace ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize

open NumberField Module
open NSOneLeOne (mulAddOnePowDef Finrank_eqFinrankEq finrankEq2)

theorem finrankEq (F : Type) [Field F] [NumberField F] (d : ℕ) (hd : finrank ℚ F = d) :
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
      Finrank_eqFinrankEq F d θ f Δ co :=
  finrankEq2 F d hd

theorem dvd_sub_and_logMax_of_exists_field (d : ℕ) : ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d → ∀ (x : 𝓞 F) (m : ℤ), m ≠ 0 →
      ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ Arithmetic2.NSFactPrimeField.logMaxOne y ≤ Arithmetic2.logPlus m + C * Arithmetic2.NSFactPrimeField.oneAddLog4 F := by
  refine ⟨2 * d * mulAddOnePowDef d + d, fun F _ _ hd x m hm => ?_⟩
  obtain ⟨θ, _, Δ, co, hT⟩ := finrankEq F d hd
  have hθ : Arithmetic2.NSFactPrimeField.logMaxOne θ ≤ mulAddOnePowDef d * Arithmetic2.NSFactPrimeField.oneAddLog4 F :=
      hT.logMaxOneLeMulAdd
  have h6 : Δ * m ≠ 0 := mul_ne_zero hT.ne_zero hm
  set z : 𝓞 F := ∑ a : Fin d, (co x a / (Δ * m)) • θ ^ (a : ℕ)
  refine ⟨x - m * z, ⟨z, by ring⟩, ?_⟩
  have key : (x - m * z) * Δ = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    simp_rw [Int.emod_def, sub_smul, Finset.sum_sub_distrib, ← hT.mul_eq_sum_mem x]
    simp only [z, sub_mul, Finset.mul_sum, Finset.sum_mul, zsmul_eq_mul, Int.cast_mul]
    rw [mul_comm x]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => by ring)
  have arg18 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      Arithmetic2.NSFactPrimeField.logMaxOne ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ Arithmetic2.logPlus Δ + Arithmetic2.logPlus m + d * Arithmetic2.NSFactPrimeField.logMaxOne θ := by
    intro a _
    have hr : Arithmetic2.logPlus (co x a % (Δ * m)) ≤ Arithmetic2.logPlus (Δ * m) := by
      refine logPlus_le_logPlus2 ?_
      rw [abs_of_nonneg (by exact_mod_cast Int.emod_nonneg _ h6)]
      exact_mod_cast (Int.emod_lt _ h6).le
    have h8 : (a : ℝ) * Arithmetic2.NSFactPrimeField.logMaxOne θ ≤ d * Arithmetic2.NSFactPrimeField.logMaxOne θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (zero_le_logMax3 θ)
    linarith [logMax_smul_le_logPlus (co x a % (Δ * m)) (θ ^ (a : ℕ)), logPlus_mul_le_logPlus_add_logPlus Δ m,
      ExplicitBounds2.NSZeroLeOne.logMax_pow_le_mul_logMax θ a]
  have hsum := logMax_sum_mem_le_add_card _ _ (by positivity [zero_le_logPlus2 Δ, zero_le_logPlus2 m, zero_le_logMax3 θ]) arg18
  rw [← key, Finset.card_univ, Fintype.card_fin] at hsum
  have h9 := ExplicitBounds2.NSZeroLeOne.logMax_le_logMax_mul (x - (m : 𝓞 F) * z) (Δ : 𝓞 F)
    (Int.cast_ne_zero.mpr hT.ne_zero)
  rw [hd, ExplicitBounds2.NSZeroLeOne.logMax_eq_logPlus] at h9
  have hΔ : Arithmetic2.logPlus Δ ≤ mulAddOnePowDef d * Arithmetic2.NSFactPrimeField.oneAddLog4 F :=
      hT.logPlusLeMulAdd
  have hD : 1 ≤ Arithmetic2.NSFactPrimeField.oneAddLog4 F := one_le_oneAdd2
  have h10 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [zero_le_logPlus2 Δ, mul_le_mul_of_nonneg_left hΔ h10, mul_le_mul_of_nonneg_left hθ h10]

end ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize
