import Arithmetic.Roth.Subspace.Kappa3
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField

theorem leImp_kappa40 {A : ℕ → ℕ → ℕ → ℕ} (hS : LeImpDef A) (hSP : FieldNumberFieldLeImpFin)
    (hT : FieldNumberFieldOne) (h0 : FieldNumberFieldEqZero) (f3 : FieldNumberFieldFin11) : LeImpFieldNumber6 (kappa40 A) := by
  intro n d t hn K _ _ hd x hsum x2
  obtain ⟨T, x3, x4, hfr, hN1, x5⟩ := hSP K n hn x hsum x2
  obtain ⟨x6, x7⟩ := hT K n (by omega) x hsum x2
  obtain ⟨_, hD0, x8, _⟩ := f3 K n 0 (fun _ => 0) T
  have h6 : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have h8 : 0 ≤ sumFinitePlaceExists x := by rw [← hN1]; positivity
  have h9 : oneAddListHeight2_2 (eqZeroOrEqSucc (K := K) n) = 1 + Real.log |(discr K : ℝ)| := h0 K n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h10 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h11 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hcast : (kappa40 A n d t : ℝ) = (A n d ((t + 1) * (n.choose 2 + 1)) : ℝ) + 2 * n * n := by
    simp only [kappa40]; push_cast; ring
  rw [hcast, ← hN1]
  set t' : ℕ := (t + 1) * (n.choose 2 + 1) with ht'
  have ha0 : (0 : ℝ) ≤ (A n d t' : ℝ) := Nat.cast_nonneg _
  have h14 : (1 : ℝ) ≤ 1 + Real.log |(discr K : ℝ)| := by linarith
  have h15 : (0 : ℝ) ≤ (n.choose 2 : ℝ) := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have h16 : 0 ≤ Real.log (prodMemAbsNorm T) / (Module.finrank ℚ K : ℝ) := by positivity
  have hnn : (n : ℝ) * n ≤ (n : ℝ) * n * (1 + Real.log |(discr K : ℝ)|) :=
    le_mul_of_one_le_right (by positivity) h14
  have h17 : (n : ℝ) * Real.log n ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left h11 (by positivity)
  have hright : 0 ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * (Real.log (prodMemAbsNorm T) / (Module.finrank
      ℚ K : ℝ)) :=
    by positivity
  have h18 : 0 ≤ (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) := by positivity
  have h19 : (0 : ℝ) ≤ n * Real.log n := by positivity
  by_cases h20 : (A n d t' : ℝ) * oneAddListHeight2_2 (eqZeroOrEqSucc (K := K) n) < affineHeight2 (fun j : Fin n => x j.succ)
  · have key := hS n d t' hn K hd x hsum x2 h20 T x3 x4 hfr
    have he'0 : (0 : ℝ) ≤ 1 / ((t' : ℝ) + 1) := by positivity
    have hmono : ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * affineHeight2 (fun j : Fin n => x j.succ) ≤
        ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * affineHeight2 x := mul_le_mul_of_nonneg_left x6 (by positivity)
    have h22 : ((n : ℝ) + 1) * affineHeight2 x - n * Real.log n ≤ ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * affineHeight2 x +
        (n.choose 2 : ℝ) * (Real.log (prodMemAbsNorm T) / (Module.finrank ℚ K : ℝ)) := by linarith
    have h24 : (1 : ℝ) ≤ t' := by
      have : 1 ≤ t' := by rw [ht']; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact_mod_cast this
    have hinv : ((t' : ℝ) + 1) * (1 / ((t' : ℝ) + 1)) = 1 := by field_simp
    have h25 : ((t' : ℝ) + 1) * (1 / ((t' : ℝ) + 1)) * affineHeight2 x = affineHeight2 x := by rw [hinv, one_mul]
    have hmul := mul_le_mul_of_nonneg_left h22 (by positivity : (0 : ℝ) ≤ (t' : ℝ) + 1)
    have h26 : (t' : ℝ) * affineHeight2 x ≤ ((t' : ℝ) + 1) * ((n.choose 2 : ℝ) *
        (Real.log (prodMemAbsNorm T) / (Module.finrank ℚ K : ℝ))) + ((t' : ℝ) + 1) * (n * Real.log n) := by
      linarith
    have hte : (t' : ℝ) * (1 / ((t : ℝ) + 1)) = (n.choose 2 : ℝ) + 1 := by
      rw [ht']; push_cast; field_simp
    have hb1 : ((t' : ℝ) + 1) * (n.choose 2 : ℝ) ≤ (t' : ℝ) * ((n.choose 2 : ℝ) + 1 / ((t : ℝ) +
        1)) := by
      linarith
    have h1 := mul_le_mul_of_nonneg_right hb1 h16
    have h3 := mul_le_mul_of_nonneg_right h24 h19
    have hfin : (t' : ℝ) * affineHeight2 x ≤ (t' : ℝ) * (((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
        (Real.log (prodMemAbsNorm T) / (Module.finrank ℚ K : ℝ)) + 2 * (n * Real.log n)) := by
      linarith
    have hh' : affineHeight2 x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
        (Real.log (prodMemAbsNorm T) / (Module.finrank ℚ K : ℝ)) + 2 * (n * Real.log n) :=
      le_of_mul_le_mul_left hfin (by linarith)
    have : ((A n d t' : ℝ) + 2 * n * n) * (1 + Real.log |(discr K : ℝ)|) =
        (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) + 2 * ((n : ℝ) * n * (1 + Real.log |(discr
            K : ℝ)|)) := by
      ring
    linarith
  · push_neg at h20
    rw [h9] at h20
    have hn2 : (n : ℝ) ≤ n * n := le_mul_of_one_le_right (by positivity) hn1
    have : ((A n d t' : ℝ) + 2 * n * n) * (1 + Real.log |(discr K : ℝ)|) =
        (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) + 2 * ((n : ℝ) * n * (1 + Real.log |(discr
            K : ℝ)|)) := by
      ring
    linarith

end ExplicitBounds2.SubspaceTheorem2
