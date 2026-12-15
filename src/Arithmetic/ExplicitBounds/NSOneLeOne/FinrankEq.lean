import Arithmetic.ExplicitBounds.NSOneLeOne.FinrankEqFinrankEq
import Arithmetic.ExplicitBounds.NSOneLeOne.MonicAndNatDegreeEq
import Arithmetic.ExplicitBounds.NSOneLeOne.LogPlusLeMulAdd
import Arithmetic.ExplicitBounds.NSOneLeOne.NormDetNormLe

section

noncomputable section

namespace ExplicitBounds2.NSOneLeOne

open NumberField

private theorem zero_le_oneAdd (F : Type) [Field F] [NumberField F] : 0 ≤ Arithmetic2.NSFactPrimeField.oneAddLog4 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold Arithmetic2.NSFactPrimeField.oneAddLog4
  linarith [Real.log_nonneg h]

private theorem mul_add_one_pow_le_mulAdd (d : ℕ) :
    4 * ((d : ℝ) + 1) ^ 3 ≤ mulAddOnePowDef d := by
  unfold mulAddOnePowDef
  push_cast
  nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ d + 1) 3]

private theorem mul_add_one_le_mulAdd (d : ℕ) :
    2 * ((d : ℝ) + 1) ≤ mulAddOnePowDef d := by
  unfold mulAddOnePowDef
  push_cast
  have h : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith [d.cast_nonneg (α := ℝ)])
    (by norm_num)
  linarith

theorem finrankEq2 (F : Type) [Field F] [NumberField F] (d : ℕ)
    (hd : Module.finrank ℚ F = d) :
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
      Finrank_eqFinrankEq F d θ f Δ co := by
  obtain ⟨θ, x2, hθ⟩ := minpoly_natDegree_eq_and F d hd
  obtain ⟨f, x3, hfd, x4, hind, hf⟩ := monic_and_natDegree_eq F d θ hd x2 hθ
  obtain ⟨Δ, hΔ, x5, h6, x6⟩ :=
    mul27 F d θ f hd x3 hfd x4 hind hθ
  choose c hc using x6
  have x7 (x y : 𝓞 F) : c (x + y) = c x + c y :=
    hind.fintypeLinearCombination_injective <| by
      simp only [Fintype.linearCombination_apply, Pi.add_apply, add_smul,
        Finset.sum_add_distrib, ← hc, mul_add]
  have hL := zero_le_oneAdd F
  refine ⟨θ, f, Δ, AddMonoidHom.mk' c x7,
    { finrank_eq := hd
      monic := x3
      natDegree_eq := hfd
      aeval_eq_zero := x4
      linearIndependent := hind
      mulAddMul8 := x5
      ne_zero := hΔ
      logPlusLeMulAdd := h6.trans <|
        mul_le_mul_of_nonneg_right (mul_add_one_pow_le_mulAdd d) hL
      logPlusCoeffLe := hf
      logMaxOneLeMulAdd := hθ.trans <|
        mul_le_mul_of_nonneg_right (mul_add_one_le_mulAdd d) hL
      mul_eq_sum_mem := hc
      field74 := fun x a =>
        field74 F d θ f Δ hd x3 hfd x4 hind hθ hΔ h6 x (c x) (hc x) a }⟩

end ExplicitBounds2.NSOneLeOne
