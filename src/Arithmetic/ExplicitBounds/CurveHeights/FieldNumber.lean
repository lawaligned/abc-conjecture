import Arithmetic.ExplicitBounds.CurveHeights.LiftBoundAddOneMul
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.FinrankAlgebraicNumbers2Def
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.FieldNumber3
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.FieldNumber
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.SumMemLeNatDegree
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.FieldAlgebra
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.FieldAlgebra4
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.Lemmas
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.Lemmas2
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.FieldAlgebra3
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.Lemmas3
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.FieldAlgebra2
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.FieldNumber2

noncomputable section
namespace ExplicitBounds2.CurveHeights2
open Arithmetic2 Arithmetic2.CurveHeights2
open NumberField PlaneModel2 NSOneAlgebraMap

theorem fieldNumber68 : FieldNumberFieldRingHomAlgebraicNumbers2 :=
  predImp20 pred39 fieldNumber64
    (fieldAlgebra5 fieldAlgebra4 fieldAlgebra3 (fieldAlgebra fieldAlgebra3) fieldNumber64 fn29)
    fieldNumber29 fn117 fieldNumber51

theorem aux38 : Plane2 := by
  intro d δ K _ _ i G H hd hG x2 hH P hP j
  obtain ⟨N, h6, G', α, β, lam, hD, hS, h8⟩ := fieldNumber68 δ K i G H hG x2 hH
  rw [hd] at hS h8
  have hT := fn123 (28 * δ ^ 9) N d K hd G' α β lam hD
  have h9 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hδ : (2 : ℝ) ≤ δ := by exact_mod_cast hD.N2.trans h6
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast h9
  have h10 : 0 ≤ H := (zero_le12 _).trans (hH 0)
  have hL := zero_le_log_abs3 K
  have h11 : (δ : ℝ) ≤ δ * d := le_mul_of_one_le_right (by positivity) hdR
  have hX : (2 : ℝ) ≤ 15 * δ * d := by linarith
  have hc : ((δ : ℝ) * d + 2) ^ 200 ≤ (15 * δ * d : ℝ) ^ 200 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hc' : ((δ : ℝ) + 2) ^ 6 ≤ (15 * δ * d : ℝ) ^ 200 :=
    (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hsize : (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) ≤ (15 * δ * d : ℝ) ^ 10 := by
    have : 15 * (28 * δ ^ 9) * N * d ≤ (15 * δ * d) ^ 10 :=
      calc 15 * (28 * δ ^ 9) * N * d ≤ 15 * (28 * δ ^ 9) * δ * d := by gcongr
        _ = 420 * δ ^ 10 * d := by ring
        _ ≤ 15 ^ 10 * δ ^ 10 * d ^ 10 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.le_self_pow (by norm_num) d)
        _ = (15 * δ * d) ^ 10 := by ring
    exact_mod_cast this
  have he : 10 * (16 * 10 ^ 7 * d) + 2 * 200 + 2 ≤ 2 * 10 ^ 9 * d := by omega
  have hf : 10 * (31 * 10 ^ 14 * d) + 200 ≤ 4 * 10 ^ 16 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 9 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = f at hT hf
  generalize 4 * 10 ^ 16 * d = f' at hf ⊢
  have h14 : (0 : ℝ) ≤ 15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d := by positivity
  have hY := (pow_le_pow_left₀ h14 hsize e).trans_eq (pow_mul _ _ _).symm
  have hB := (pow_le_pow_left₀ h14 hsize f).trans_eq (pow_mul _ _ _).symm
  generalize ((δ : ℝ) * d + 2) ^ 200 = c at hc hS h8
  generalize ((δ : ℝ) + 2) ^ 6 = c' at hc' h8
  generalize (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) = Y at hT hY hB h14
  generalize (15 * δ * d : ℝ) = X at hX hc hc' hY hB ⊢
  rcases h8 P hP j with h | ⟨s, t, hst, h⟩
  · exact (h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega)))
      (by linarith) (by linarith) (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  · exact transfer hX h10 hL (pow_nonneg h14 e) hY hB he hf
      (hS.trans (mul_le_mul hc (by linarith) (by linarith) (by positivity)))
      ((hT s t hst).trans_eq (by ring))
      (h.trans (mul_le_mul hc' (by linarith) (by linarith [zero_le12 t]) (by positivity)))

end ExplicitBounds2.CurveHeights2
