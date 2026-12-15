import Arithmetic.ExplicitBounds.RothTheorem.AevalMulZero
import Arithmetic.ExplicitBounds.RothTheorem.SumMemSupport

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2 MvPolynomial

private theorem ne_zero6 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : IsHomogeneousAndSquarefree d F) : F
    ≠ 0 := by
  rintro rfl
  have h := hF.2
  rw [map_zero] at h
  exact not_squarefree_zero h

private theorem zero_le16 (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ fn205 Φ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem one_le5 {Φ : MvPolynomial (Fin 2) ℤ} (hΦ : Φ ≠ 0) : 1 ≤ fn205 Φ := by
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hΦ)
  have h0 : Φ.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  have h1 : (1 : ℝ) ≤ |(Φ.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  exact h1.trans (Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun _ _ => abs_nonneg _)
      hm)

private theorem abs_eq_one_and (x : ℤ) : ∃ s : ℤ, |s| = 1 ∧ s * |x| = x := by
  rcases le_total 0 x with h | h
  · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩

theorem isHomogeneous_and_le_and {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : IsHomogeneousAndSquarefree d F) {x y : ℤ}
    (hxy : IsCoprime x y) :
    ∃ (G : MvPolynomial (Fin 2) ℤ) (u v : ℤ), IsHomogeneousAndSquarefree d G ∧ fn205 G ≤ fn205 F ∧ 0 ≤ u ∧ u ≤ v ∧
      v = max |x| |y| ∧ IsCoprime u v ∧ evalDefMvPolynomial G u v = evalDefMvPolynomial F x y := by
  obtain ⟨s, hs, hsx⟩ := abs_eq_one_and x
  obtain ⟨r, hr, x2⟩ := abs_eq_one_and y
  have h8 : s * r = 1 ∨ s * r = -1 := by
    have h : |s * r| = 1 := by rw [abs_mul, hs, hr, one_mul]
    exact (abs_eq zero_le_one).mp h
  obtain ⟨a, b, hab⟩ := hxy
  rcases le_total |x| |y| with h | h
  · refine ⟨aevalMulZero s 0 0 r F, |x|, |y|, isHomogeneous_aevalMul ?_ hF, ?_, abs_nonneg x, h,
      (max_eq_right h).symm, ⟨a * s, b * r, by linear_combination hab + a * hsx + b * x2⟩, ?_⟩
    · rcases h8 with h1 | h1
      · left; linear_combination h1
      · right; linear_combination h1
    · simpa [hs, hr] using aevalMul_le_max_abs s 0 0 r hF.1
    · rw [evalDef_aevalMul_eq_evalDef]
      simp only [zero_mul, add_zero, zero_add, hsx, x2]
  · refine ⟨aevalMulZero 0 s r 0 F, |y|, |x|, isHomogeneous_aevalMul ?_ hF, ?_, abs_nonneg y, h,
      (max_eq_left h).symm, ⟨b * r, a * s, by linear_combination hab + a * hsx + b * x2⟩, ?_⟩
    · rcases h8 with h1 | h1
      · right; linear_combination -h1
      · left; linear_combination -h1
    · simpa [hs, hr] using aevalMul_le_max_abs 0 s r 0 hF.1
    · rw [evalDef_aevalMul_eq_evalDef]
      simp only [zero_mul, add_zero, zero_add, hsx, x2]

theorem mul_one_add_log {d C : ℕ} {L L' H : ℝ} (hL : 1 ≤ L) (hL' : 0 < L') (hle : L' ≤ ((d : ℝ) +
    2) ^ d * L)
    (hH : ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) ≤ H) : (C : ℝ) * (1 + Real.log L') ≤
        H := by
  have h8 : Real.log L' ≤ d * Real.log ((d : ℝ) + 2) + Real.log L := by
    have h := Real.log_le_log hL' hle
    rwa [Real.log_mul (by positivity) (by linarith : (0 : ℝ) < L).ne', Real.log_pow] at h
  have hlg : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have hℓ : 0 ≤ Real.log L := Real.log_nonneg hL
  have h6 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdl : (d : ℝ) * Real.log ((d : ℝ) + 2) ≤ d * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left hlg
      h6
  have hq : 0 ≤ (((d : ℝ) + 2) ^ 2 - 1) * Real.log L := mul_nonneg (by nlinarith) hℓ
  have hX : 1 + Real.log L' ≤ ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by nlinarith
  have h9 : 0 ≤ ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by positivity
  have h10 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  calc (C : ℝ) * (1 + Real.log L') ≤ (C : ℝ) * (((d : ℝ) + 2) ^ 2 * (1 + Real.log L)) :=
        mul_le_mul_of_nonneg_left hX h10
    _ ≤ ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by nlinarith
    _ ≤ H := hH

theorem leImp31 : LeImpMvPolynomial := by
  intro d C κ _ hPos F hF
  unfold IsCoprimeImpEvalDef
  intro x y hxy x2 h8
  obtain ⟨G, u, v, hG, x3, hu, huv, fn94, hcop, h9⟩ := isHomogeneous_and_le_and hF hxy
  obtain ⟨j, hj1, h10, hj⟩ := one_le_and_le_add_one_and hG
  have hF' : IsHomogeneousAndSquarefree d (aevalMulZero (-(j : ℤ)) 1 1 0 G) := isHomogeneous_aevalMul (Or.inr (by ring)) hG
  have h11 : evalDefMvPolynomial (aevalMulZero (-(j : ℤ)) 1 1 0 G) 1 0 ≠ 0 := by
    rw [evalDef_aevalMul_eq_evalDef]
    simpa using hj
  have hxv : |x| ≤ v := fn94 ▸ le_max_left _ _
  have hyv : |y| ≤ v := fn94 ▸ le_max_right _ _
  have h14 : 0 < v := by
    rcases lt_or_ge 0 v with h0 | h0
    · exact h0
    exfalso
    have hx0 : x = 0 := abs_nonpos_iff.mp (hxv.trans h0)
    have hy0 : y = 0 := abs_nonpos_iff.mp (hyv.trans h0)
    subst hx0 hy0
    exact not_isCoprime_zero_zero hxy
  have h15 : (1 : ℤ) ≤ j := by exact_mod_cast hj1
  have h16 : (j : ℤ) ≤ d + 1 := by exact_mod_cast h10
  have h6 : (0 : ℤ) ≤ d := Nat.cast_nonneg d
  have hw : v ≤ u + j * v := by nlinarith
  have hw' : u + j * v ≤ (d + 2) * v := by nlinarith
  have h17 : IsCoprime v (u + j * v) := by
    obtain ⟨a, b, hab⟩ := hcop
    exact ⟨b - a * j, a, by linear_combination hab⟩
  have h18 : evalDefMvPolynomial (aevalMulZero (-(j : ℤ)) 1 1 0 G) v (u + j * v) = evalDefMvPolynomial F x y := by
    rw [evalDef_aevalMul_eq_evalDef, ← h9]
    congr 1 <;> ring
  have h19 : 1 ≤ fn205 F := one_le5 (ne_zero6 hF)
  have h20 : 0 < fn205 (aevalMulZero (-(j : ℤ)) 1 1 0 G) :=
    lt_of_lt_of_le one_pos (one_le5 (ne_zero6 hF'))
  have h22 : fn205 (aevalMulZero (-(j : ℤ)) 1 1 0 G) ≤ ((d : ℝ) + 2) ^ d * fn205 F := by
    have hmax : max (|-(j : ℤ)| + |1|) (|1| + |0|) ≤ (d : ℤ) + 2 := by
      apply max_le <;> simp <;> omega
    have h24 : (0 : ℤ) ≤ max (|-(j : ℤ)| + |1|) (|1| + |0|) := le_max_of_le_right (by positivity)
    have h2 : ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hmax
    have h3 : (0 : ℝ) ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) := by exact_mod_cast h24
    calc fn205 (aevalMulZero (-(j : ℤ)) 1 1 0 G)
        ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ^ d * fn205 G := aevalMul_le_max_abs _ _ _ _ hG.1
      _ ≤ ((d : ℝ) + 2) ^ d * fn205 F :=
        mul_le_mul (pow_le_pow_left₀ h3 h2 d) x3 (zero_le16 G) (by positivity)
  have h25 : maxAbsDef x y = (v : ℝ) := by
    simp only [maxAbsDef, fn94, Int.cast_max, Int.cast_abs]
  have h26 : ((addOneMulAddPow C d : ℕ) : ℝ) = ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 := by
    unfold addOneMulAddPow
    push_cast
    ring
  rw [h26, h25] at h8
  have h27 : (v : ℝ) ≤ ((u + (j : ℤ) * v : ℤ) : ℝ) := by exact_mod_cast hw
  have h28 : min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ) = v := min_eq_left h27
  have hC : (C : ℝ) * (1 + Real.log (fn205 (aevalMulZero (-(j : ℤ)) 1 1 0 G))) ≤
      Real.log (min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ)) := by
    rw [h28]
    exact mul_one_add_log h19 h20 h22 h8
  have hpos := hPos (aevalMulZero (-(j : ℤ)) 1 1 0 G) hF' h11
  unfold ZeroLtImpZeroLt at hpos
  have key := hpos v (u + j * v) h14 (by linarith) h17 (by nlinarith) hw' (by rw [h18]; exact
      x2)
    hC
  simp only [h28, h18] at key
  rw [sub_zero, h25]
  exact key

end ExplicitBounds2.RothTheorem2
