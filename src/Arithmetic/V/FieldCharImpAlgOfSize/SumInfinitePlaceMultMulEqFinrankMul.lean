import Arithmetic.V.FieldCharImpAlgOfSize.SumInfinitePlaceMultMulLogAddLog

section

noncomputable section
namespace Arithmetic2.V.FieldCharImpAlgOfSize.NSNeZeroAnd
open NumberField Module AbcStatement2 Height
open Arithmetic2.V.FieldCharImpAlgOfSize.NSExpSubLe Arithmetic2.V.FieldCharImpAlgOfSize.NSExpDivLe

variable {F : Type} [Field F] [NumberField F]

theorem sum_infinitePlace_mult_mul_eq_finrank_mul (X : ℝ) : ∑ v : InfinitePlace F, (v.mult : ℝ) * X = finrank ℚ F * X := by
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem ne_zero_and_infinitePlace_exp_sub_mul (hP : ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize.FieldNumberFieldIdeal) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (t : InfinitePlace F → ℝ)
    (ht : Real.log (Ideal.absNorm I) ≤ ∑ v, v.mult * t v) :
    ∃ u ∈ I, u ≠ 0 ∧ ∀ v : InfinitePlace F, Real.exp (t v - 2 * finrank ℚ F * NSFactPrimeField.oneAddLog4 F) ≤ v (u : F) ∧
      v (u : F) ≤ Real.exp (t v + 2 * finrank ℚ F * NSFactPrimeField.oneAddLog4 F) := by
  obtain ⟨u, hu, hu0, hb⟩ := hP F I hI t ht
  have h6 : (u : F) ≠ 0 := by exact_mod_cast hu0
  exact ⟨u, hu, hu0, fun v => exp_sub_le_and h6 (hb v)⟩

theorem zero_lt_sum_mul {φ : Type} [Fintype φ] (A : ℕ) (y n β : φ → F) (v : InfinitePlace F) (f₀ : φ)
    (Y T δ B : ℝ) (hβ : ∀ f, β f ≠ 0)
    (hy0 : Real.exp (Y - δ) ≤ v (y f₀)) (h6 : Real.exp (T - δ) ≤ v (n f₀))
    (hy : ∀ f ≠ f₀, v (y f) ≤ Real.exp δ) (hn : ∀ f, v (n f) ≤ Real.exp (T + δ))
    (hB : ∀ f, v (β f) ≤ Real.exp B) (hBi : ∀ f, v (β f)⁻¹ ≤ Real.exp B)
    (hY : Y = 2 * δ + 2 * A * δ + 2 * B + Real.log (2 * Fintype.card φ)) :
    0 < v (∑ f, y f * n f ^ A / β f) ∧ Y - δ + A * (T - δ) - Real.log 2 ≤
      Real.log (v (∑ f, y f * n f ^ A / β f)) + Real.log (v (β f₀)) := by
  have : Nonempty φ := ⟨f₀⟩
  have hcard : (0 : ℝ) < Fintype.card φ := by exact_mod_cast Fintype.card_pos
  have pβ : ∀ f, 0 < v (β f) := fun f => InfinitePlace.pos_iff.mpr (hβ f)
  set c := Y - δ + A * (T - δ) + Real.log (v (β f₀))⁻¹ with hc
  have h8 : Real.exp c = Real.exp (Y - δ) * Real.exp (T - δ) ^ A * (v (β f₀))⁻¹ := by
    rw [hc, Real.exp_add, Real.exp_add, Real.exp_log (inv_pos.mpr (pβ f₀)), Real.exp_nat_mul]
  have arg18 : ∀ f, v (y f * n f ^ A / β f) = v (y f) * v (n f) ^ A * (v (β f))⁻¹ := fun f => by
    rw [map_div₀, map_mul, map_pow, div_eq_mul_inv]
  have h0 : Real.exp c ≤ v (y f₀ * n f₀ ^ A / β f₀) := by
    rw [h8, arg18]
    have h1 : Real.exp (T - δ) ^ A ≤ v (n f₀) ^ A := pow_le_pow_left₀ (Real.exp_pos _).le h6 A
    have h2 : 0 ≤ (v (β f₀))⁻¹ := (inv_pos.mpr (pβ f₀)).le
    gcongr
  have h1 : ∀ f ≠ f₀, v (y f * n f ^ A / β f) ≤ Real.exp c / (2 * Fintype.card φ) := fun f hf => by
    have h9 : v (y f * n f ^ A / β f) ≤ Real.exp (δ + A * (T + δ) + B) := by
      rw [arg18, Real.exp_add, Real.exp_add, Real.exp_nat_mul]
      have e1 : v (n f) ^ A ≤ Real.exp (T + δ) ^ A := pow_le_pow_left₀ (apply_nonneg _ _) (hn f) A
      have e2 : (v (β f))⁻¹ ≤ Real.exp B := by rw [← map_inv₀]; exact hBi f
      have x2 := hy f hf
      gcongr
    have h10 : Real.exp (δ + A * (T + δ) + B) ≤ Real.exp c / (2 * Fintype.card φ) := by
      have h11 : Real.exp (-B) ≤ (v (β f₀))⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (pβ f₀) (hB f₀)
      have e : Real.exp (δ + A * (T + δ) + B) * (2 * Fintype.card φ) =
          Real.exp (Y - δ) * Real.exp (T - δ) ^ A * Real.exp (-B) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
          ← Real.exp_log (by positivity : (0 : ℝ) < 2 * Fintype.card φ), ← Real.exp_add]
        congr 1; rw [hY]; ring
      rw [le_div_iff₀ (by positivity), e, h8]
      gcongr
    exact h9.trans h10
  have hsum := exp_div_le_sum v (fun f => y f * n f ^ A / β f) f₀ c h0 h1
  have hpos : 0 < Real.exp c / 2 := by positivity
  have h14 := Real.log_le_log hpos hsum
  rw [Real.log_div (Real.exp_pos c).ne' two_ne_zero, Real.log_exp] at h14
  have hli : Real.log (v (β f₀))⁻¹ = - Real.log (v (β f₀)) := Real.log_inv _
  rw [hc, hli] at h14
  exact ⟨hpos.trans_le hsum, by linarith⟩

end Arithmetic2.V.FieldCharImpAlgOfSize.NSNeZeroAnd
