module

public import Arithmetic.CoreLib.NSAbsLeBinary.AuxBinaryMonomialsAddOne
public import Arithmetic.CoreLib.DegreeFn.StructBoxProd
import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib
namespace NSAbsLeBinary
open GlobalSystem ProjLine LatticeSystem.Sub
variable {A : GlobalSystem} (d : DegreeFn A) {p : ℤ × ℤ}

theorem one_le_max_one (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h

theorem eq_log_abs (h : p.1.natAbs < p.2.natAbs) : ht p = Real.log |(p.2 : ℝ)| := by
  rw [ht, max_eq_right h.le, Nat.cast_natAbs, Int.cast_abs]

theorem absLe_binaryMonomials_add_one_max_one (p : ℤ × ℤ) (j : ℕ) :
    AbsLeDef (binaryMonomials (oneNamespaceGlobalSystem p) (j + 1)) (((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j) := fun _ i => by
  have h₁ : |(p.1 : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast le_max_left _ _
  have h₂ : |(p.2 : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast le_max_right _ _
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [binaryMonomials, oneNamespaceGlobalSystem, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow]
  gcongr

theorem degAdd_aux_eqAdd_sub (ν : Struct24 A) (h : IsCoprime p.1 p.2) {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.Struct70 S) :
    d.degAddSum ν (aux23 (eqAddOne p.2 (-p.1) e) S) ≤ d.degAddSum ν S - FinSystem.dimOf S * ht p + 2 * mulLogMul (2 * e + 1) := by
  obtain ⟨s, hs⟩ := mul_eqAdd_eq_one h.symm.neg_right e
  have div := d.div_le hS h
  rw [← Int.cast_neg, ← castMat_eqAdd_eq_eqAdd2, d.prodOne_castMat_eq hS, d.eq441 ν hs hS] at div
  linarith

theorem binaryMonomials_add_one_le_mul_dimOf_aux (h : IsCoprime p.1 p.2) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.Struct70 S) :
    d.fn269 S (binaryMonomials p (j + 1)) ≤ j * ht p * FinSystem.dimOf (aux23 (binaryMonomials p (j + 1)) S) + 2 * mulLogMul (j + 2) := by
  have pos : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast one_le_max_one h
  have K := d.prodOne_le_dimOf_eq hS (pow_pos pos j) (absLe_binaryMonomials_add_one_max_one p j)
  rw [← castMat_binaryMonomials_eq_binaryMonomials, d.prodOne_castMat_eq hS, Real.log_pow, Fintype.card_fin, Fintype.card_unit] at K
  rw [ht]
  linarith

def toTowerConstants2 (s : ℚ) (R e : ℕ) : Matrix (Fin (2 * R + 1)) (Fin e) ℚ :=
  fun i j => if (i : ℕ) = 2 * R - j then s ^ (j - 2 * R) else 0

theorem absLe_tov298554_one {s : ℚ} (hs : |s| ≤ 1) (R e : ℕ) : AbsLeDef (toTowerConstants2 s R e) 1 := fun i j => by
  rw [toTowerConstants2]
  split_ifs
  · exact_mod_cast (abs_pow s _).trans_le (pow_le_one₀ (abs_nonneg s) hs)
  · simp

theorem boxProd_fin_eq_gt {z : A.M.F} {R : ℕ} (hz : IntegralIn z R) (s : ℚ) (e : ℕ) :
    (boxProd fun j : Fin e => z.step (R - j)).map (toTowerConstants2 s R e) ≤ boxProdEqGtStepSub z R := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun i => eq_gt_mem_one3 fun j => ?_
  rw [toTowerConstants2]
  split_ifs with h
  · refine Submodule.smul_mem _ _ ?_
    rcases le_total (j : ℕ) (2 * R) with hj | hj
    · rw [h, Nat.cast_sub hj, show ((2 * R : ℕ) : ℝ) - j - R = R - j by push_cast; ring]
      exact (mem_boxProd_one_iff_eq_gt_mem _ _).1 hx j
    · rw [h, Nat.sub_eq_zero_of_le hj, Nat.cast_zero, zero_sub, hz.2.1]
      exact mem_top_sub_one _
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem binaryMonomials_add_one_eq {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (R j : ℕ) : binaryMonomials (a, b) (j + 1) =
    (b ^ j * (a / b) ^ R) • (powSubDef (b / a) R * toTowerConstants2 (a / b) R (j + 1)) := by
  ext u i
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have hs : a / b ≠ 0 := div_ne_zero ha hb
  have entry : (powSubDef (b / a) R * toTowerConstants2 (a / b) R (j + 1)) u i = (a / b) ^ ((i : ℤ) - R) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨2 * R - i, by omega⟩
      (fun l _ hl => by rw [toTowerConstants2, ite_eq_right fun e => hl (Fin.ext e), mul_zero]) (by simp),
      powSubDef, toTowerConstants2, ite_eq_left rfl, ← inv_div a b, inv_zpow', ← zpow_natCast, ← zpow_add₀ hs]
    congr 1
    simp only
    omega
  rw [Matrix.smul_apply, entry, smul_eq_mul, mul_assoc, ← zpow_natCast (a / b) R, ← zpow_add₀ hs, add_sub_cancel,
    zpow_natCast, binaryMonomials, add_tsub_cancel_right, div_pow, pow_sub₀ _ hb hi]
  ring

theorem binaryMonomials_add_one_le (h₀ : p.1 ≠ 0) (h : p.1.natAbs < p.2.natAbs) {z : A.M.F} {R : ℕ} (fin : A.RangeStepFinite z)
    (hz : IntegralIn z R) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.Struct70 S)
    (le : S ≤ boxProd fun i : Fin (j + 1) => z.step (R - i)) :
    d.fn269 S (binaryMonomials p (j + 1)) ≤
      (j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) * FinSystem.dimOf (aux23 (binaryMonomials p (j + 1)) S) +
      d.prodOnePullbackDef (boxProdEqGtStepSub z R) (powSubDef (p.2 / p.1) R) (aux23 (binaryMonomials p (j + 1)) S) + 3 * mulLogMul (2 * R + 1 + (j + 1)) := by
  have ha : (p.1 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h₀
  have hb : (p.2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  have hs : |(p.1 / p.2 : ℚ)| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.2 hb), ← Int.cast_abs, ← Int.cast_abs, Int.cast_le,
      ← Int.natCast_natAbs, ← Int.natCast_natAbs, Nat.cast_le]
    exact h.le
  have inf := d.prodOne_le_prodOne_map_add_dimOf_eq (struct_boxProd fin R) hS (t := powSubDef (p.2 / p.1) R) (t' := binaryMonomials (oneNamespaceGlobalSystem p) (j + 1))
    (mul_ne_zero (pow_ne_zero j hb) (pow_ne_zero R (div_ne_zero ha hb))) (absLe_tov298554_one hs R _)
    ((map_le_map2 _ le).trans (boxProd_fin_eq_gt hz _ _))
    (by rw [← binaryMonomials_add_one_eq ha hb, oneNamespaceGlobalSystem, sub_self, pullback_zero_matrix_eq]; exact le_top)
  have log : Real.log |((p.2 ^ j * (p.1 / p.2) ^ R : ℚ) : ℝ)| =
      j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
    have ha' : (p.1 : ℝ) ≠ 0 := by exact_mod_cast ha
    have hb' : (p.2 : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast
    simp only [eq_log_abs h, Real.log_abs, Real.log_mul (pow_ne_zero j hb') (pow_ne_zero R (div_ne_zero ha' hb')),
      Real.log_pow, Real.log_div ha' hb', Real.log_div hb' ha']
    ring
  rw [log, ← castMat_binaryMonomials_eq_binaryMonomials, d.prodOne_castMat_eq hS, Fintype.card_fin, Fintype.card_fin] at inf
  linarith

theorem le_boxProd_fin_eq_gt {k : ℕ} (E : Data2FinImpMatrixFin A k) {v : Fin k} (h : E.field40 v = 1) (e : ℕ) :
    E.fn138 e ≤ boxProd fun j : Fin e => (E.z v).step (E.R v - j) := by
  refine (iInf_le _ v).trans_eq ?_
  rw [E.cast, ← castMat_linFactor_eq_linFactor, h, linFactor_one_matrix_fin_eq_one, castMat, Matrix.map_one _ Int.cast_zero Int.cast_one, LatticeSystem.Sub.map_one_matrix_eq]

theorem mul_one_le_mul (R : ℕ) : (2 * R : ℕ) * (5 * mulLogMul (4 * R + 1)) ≤ 200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) := Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : mulLogMul (4 * R + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    rw [mulLogMul, show ((4 * R + 1 : ℕ) : ℝ) = 4 * R + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

end NSAbsLeBinary
end CoreLib
