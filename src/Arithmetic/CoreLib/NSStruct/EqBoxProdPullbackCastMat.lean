module

public import Arithmetic.CoreLib.NSStruct.IntegralIn
public import Arithmetic.CoreLib.NSStruct.DegAddAddDegAddAdd
public import Arithmetic.CoreLib.NSStruct.MulAddLogMul
public import Arithmetic.CoreLib.NSStruct.LogRescaleByDivEq

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib
namespace NSStruct
open MetricCone GlobalSystem Matrix LatticeSystem.Sub
variable {A : GlobalSystem}

def fn6 : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![1, !![-1, 1; -1, 0], !![0, 1; -1, 0]]

theorem det2 (v : Fin 3) : (fn6 v).det = 1 := by fin_cases v <;> simp [fn6]

theorem castMat_det_ne_zero (v : Fin 3) : (castMat ℚ (fn6 v)).det ≠ 0 := by
  rw [castMat, ← Int.cast_det, det2]
  simp

theorem supEq_le_one (v : Fin 3) : supEqGtOneNatAbs (fn6 v) ≤ 1 :=
  Finset.sup_le fun ⟨i, j⟩ _ => by fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [fn6]

namespace Struct44
variable {a b c : ℕ} {E : ProjLine.Data2 A.M 4} {R₀ R₁ : ℕ} {ν : Struct24 A} (h : Struct44 a b c E R₀ R₁ ν)
include h

theorem castMat_zero_eq_castSucc (v : Fin 3) : castMat ℚ (fn6 v) 0 = E.g v.castSucc 0 := by
  rw [congrFun h.eqGt15 v.castSucc]
  ext i
  fin_cases v <;> fin_cases i <;> simp [fn6]

theorem field16 : Pairwise fun v w : Fin 3 => castMat ℚ (fn6 v) 0 0 * castMat ℚ (fn6 w) 0 1 ≠
    castMat ℚ (fn6 v) 0 1 * castMat ℚ (fn6 w) 0 0 := fun v w hvw => by
  simpa only [h.castMat_zero_eq_castSucc] using E.field16 ((Fin.castSucc_injective 3).ne hvw)

def aux17 : Data2FinImpMatrixFin A 3 :=
  ⟨⟨fun v => castMat ℚ (fn6 v), castMat_det_ne_zero, h.field16, fun v => E.z v.castSucc, fun _ => R₀, h.int⟩, fn6,
    fun _ => rfl, det2, fun _ => h.fin _, 1, supEq_le_one⟩

theorem eqAdd_eq_mul3 : h.aux17.eq_add = 3 * R₀ := by simp [aux17, ProjLine.Data2.eq_add]

theorem le225 (e : ℕ) (v : Fin 3) : h.aux17.fn138 e ≤ fn144 (castMat ℚ (fn6 v)) (E.z v.castSucc) R₀ e := iInf_le _ v

theorem eq_boxProd_pullback_castMat {e : ℕ} (he : 2 * R₁ ≤ e) :
    E.fn138 e = h.aux17.fn138 e ⊓ (ProjLine.boxProdFinMulEqGt (E.z 3) R₁).pullback (castMat ℚ (mul_mul (a : ℤ) c (2 * R₁) e)) := by
  rw [eq_last E h.aux17.toData2 h.castMat_zero_eq_castSucc (fun _ => rfl) (fun v => by rw [h.range]; fin_cases v <;> rfl),
    castMat_mulMul_eq_mulMul he, ← eq_boxProd_pullback_mulMul (Nat.cast_ne_zero.2 h.ne_zero16) (E.det 3) (congrFun h.eqGt15 3) h.integralIn5 he, h.range]
  rfl

theorem le202 : 2 * R₁ ≤ 2 * E.eq_add := by rw [h.eq_add]; omega

theorem field49 : aux23 (fromCols (mul_mul (a : ℤ) c (2 * R₁) (2 * E.eq_add)) (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
    (aux51 (h.aux17.fn138 (2 * E.eq_add)) (ProjLine.boxProdFinMulEqGt (E.z 3) R₁)) = ⊤ := by
  refine aux_fromCols_one_matrix _ ?_
  rw [← h.eq_boxProd_pullback_castMat h.le202, dimOf_eq_sub_mul E le_rfl, dimOf_eq_sub_mul h.aux17.toData2 (by rw [h.eqAdd_eq_mul3, h.eq_add]; omega),
    dimOf_boxProd_eq_average h.integralIn5, h.eqAdd_eq_mul3, A.mass, h.eq_add]
  simp [aux17, Fin.sum_univ_four, Fin.sum_univ_three, h.range]
  ring

variable (d : DegreeFn A)

include d in
theorem mul_zero_add_mul_one_add_mul :
    A.mul2 a (E.z 3) (E.z 0) + A.mul2 b (E.z 3) (E.z 1) + A.mul2 c (E.z 3) (E.z 2) +
      (Real.log a * ((R₀ - (E.z 0).average) * (R₁ - (E.z 3).average) - sumFinMulTheoremZero (E.z 3) R₁) +
        Real.log b * ((R₀ - (E.z 1).average) * (R₁ - (E.z 3).average) - sumFinMulTheoremZero (E.z 3) R₁) +
        Real.log c * ((R₀ - (E.z 2).average) * (R₁ - (E.z 3).average) - sumFinMulTheoremZero (E.z 3) R₁)) ≤
    ∑ ℓ ∈ fn268 a ∪ fn268 b ∪ fn268 c, Real.log ℓ * A.relInclOfMapCastMatInclOf ℓ
      (fromCols (mul_mul (a : ℤ) c (2 * R₁) (2 * E.eq_add)) (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (aux51 (h.aux17.fn138 (2 * E.eq_add)) (ProjLine.boxProdFinMulEqGt (E.z 3) R₁)) := by
  have one := fun (v : Fin 3) {u : ℕ} (hu : u ≠ 0) (e : fn6 v 0 0 * a + fn6 v 0 1 * c = u) =>
    mul_add_log_mul d (struct40 h.aux17.toData2 h.aux17.fin _) (h.fin v.castSucc) (h.fin 3) h.integralIn5 (det2 v)
      (h.le225 _ v) h.field49 hu fun j i => e ▸ zero_mul_add_zero_one_mul_pow h.le202 _ _ j i
  have h₀ := one 0 h.ne_zero11 (by simp [fn6])
  have h₁ := one 1 h.ne_zero20 (by simp [fn6, ← h.add])
  have h₂ := one 2 h.ne_zero16 (by simp [fn6])
  rw [sum_dimOf_mul_eq h.integralIn5 (R₀ - RFiltration.average _) 1 fun _ => by rw [one_mul, sub_right_comm]] at h₀ h₁ h₂
  rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨disjoint5 h.ne_zero11 h.ne_zero16 h.coprime5,
    disjoint5 h.ne_zero20 h.ne_zero16 h.coprime4⟩), Finset.sum_union (disjoint5 h.ne_zero11 h.ne_zero20 h.field42)]
  simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc] at h₀ h₁ h₂
  linarith

theorem fn45 {m : ℝ} (arg41 : d.prodOneSubDimOf (boxProdEqGtStepSub (E.z 0) R₀) (powSubDef (c / a) R₀) ≤
      (E.z 0).average * Real.log (c / a) + m) :
    d.degAddSum ν (h.aux17.fn138 (2 * E.eq_add)) - d.subSumMem ν (E.z 3) + A.mul2 a (E.z 3) (E.z 0) + A.mul2 b (E.z 3) (E.z 1) +
        A.mul2 c (E.z 3) (E.z 2) + d.fn229 (E.z 3) (E.z 0) R₁ R₀ (c / a) -
        Real.log c * ((E.eq_add + ∑ v, (E.z v).average) * (R₁ - (E.z 3).average) + 8 * R₁ ^ 2) -
        (Real.log 2 * (4 * R₁ * (E.eq_add + R₀)) + mulLogMul (2 * E.eq_add + 2 * R₁) + 2 * R₁ * (m + 3 * mulLogMul (4 * R₀ + 3)) +
          3 * mulLogMul ((2 * R₀ + 2) * (2 * R₁) + (2 * E.eq_add + 2 * R₁))) ≤
      d.degAddSum ν (E.fn138 (2 * E.eq_add)) := by
  have hΓ := struct40 h.aux17.toData2 h.aux17.fin (2 * E.eq_add)
  have hS : ∀ j : Fin (2 * R₁), A.Struct70 ((E.z 3).step (R₁ - j)) := fun _ => (h.fin 3).2 _
  have field49 := h.field49
  rw [aux23, castMat_fromCols_one_matrix, oplus_map_fromCols_eq, LatticeSystem.Sub.map_one_matrix_eq, castMat_mulMul_eq_mulMul h.le202] at field49
  have first : h.aux17.fn138 (2 * E.eq_add) ≤ boxProdFinEq (E.z 0) R₀ (2 * E.eq_add) := by
    simpa [fn6, one_eq_boxProd] using h.le225 (2 * E.eq_add) 0
  obtain ⟨q, hq, real⟩ := zero_lt_and_prodOne d h.a_pos (h.add ▸ Nat.le_add_right a b) h.le202 hΓ (h.fin 0) (h.int 0)
    (h.fin 3) first field49 arg41
  have h6 := degAdd_add_degAdd_add d _ ν hΓ (struct_boxProd2 hS) h.field49 (fn268 a ∪ fn268 b ∪ fn268 c)
    (by
      simp only [Finset.disjoint_union_left]
      exact ⟨⟨h.disjoint_supp ⟨b * c * (a + c), by ring⟩ h.ne_zero11, h.disjoint_supp ⟨a * c * (a + c), by ring⟩ h.ne_zero20⟩,
        h.disjoint_supp ⟨a * b * (a + c), by ring⟩ h.ne_zero16⟩) hq
  have star : d.degAddSum ν (ProjLine.boxProdFinMulEqGt (E.z 3) R₁) = -d.subSumMem ν (E.z 3) := by
    rw [d.subSum_eq_sub_sum ν (h.fin 3) h.integralIn5, neg_neg, sum_mem_ioc_sub_eq_sum_mem2 R₁ fun i => d.degAddSum ν ((E.z 3).step i)]
    exact d.degAdd_boxProd_eq_sum ν hS
  have loc := h.mul_zero_add_mul_one_add_mul d
  rw [← ProjLine.boxProdFinMulEqGt, ← h.eq_boxProd_pullback_castMat h.le202, star, castMat_mulMul_eq_mulMul h.le202, Fintype.card_fin, Fintype.card_fin] at h6
  have ha : (0 : ℝ) < a := Nat.cast_pos.2 h.a_pos
  have hb : (0 : ℝ) < b := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.ne_zero20)
  have hc : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.ne_zero16)
  have low : Real.log b ≤ Real.log c := Real.log_le_log hb (by exact_mod_cast h.add ▸ Nat.le_add_left b a)
  have high : Real.log c ≤ Real.log 2 + Real.log b := by
    rw [← Real.log_mul two_ne_zero hb.ne']
    exact Real.log_le_log hc (by exact_mod_cast (by have := h.add; have := h.le; omega : c ≤ 2 * b))
  rw [Real.log_div hc.ne' ha.ne', sum_dimOf_mul_eq h.integralIn5 (((2 * E.eq_add : ℕ) : ℝ) * Real.log 2 +
    (((2 * E.eq_add : ℕ) : ℝ) - 1) * Real.log c - (R₀ - (E.z 0).average) * (Real.log c - Real.log a)) (Real.log a)
    fun _ => by ring] at real
  obtain ⟨m₃, m₃'⟩ := abs_le.1 (abs_average_abs_le h.integralIn5)
  obtain ⟨m₁, m₁'⟩ := abs_le.1 (abs_average_abs_le (h.int 1))
  simp only [Fin.castSucc_one] at m₁ m₁'
  have Υ : 0 ≤ Real.log c := Real.log_natCast_nonneg c
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have W : (R₀ - (E.z 1).average) * (R₁ - (E.z 3).average) - sumFinMulTheoremZero (E.z 3) R₁ ≤ 2 * R₀ * (2 * R₁) := by
    have := mul_le_mul (show R₀ - (E.z 1).average ≤ 2 * R₀ by linarith) (show R₁ - (E.z 3).average ≤ 2 * R₁ by linarith)
      (by linarith) (by positivity)
    linarith [zero_le_sumFin (z := E.z 3) (R := R₁)]
  have e₁ := mul_le_mul_of_nonneg_left W (sub_nonneg.2 low)
  have e₂ := mul_le_mul_of_nonneg_right (show Real.log c - Real.log b ≤ Real.log 2 by linarith)
    (show (0 : ℝ) ≤ 2 * R₀ * (2 * R₁) by positivity)
  have e₃ := mul_le_mul_of_nonneg_left (show R₁ - (E.z 3).average ≤ 2 * R₁ by linarith)
    (show (0 : ℝ) ≤ 2 * E.eq_add * Real.log 2 by positivity)
  have e₄ := mul_le_mul_of_nonneg_left (sumFin_le_mul_pow (z := E.z 3) (R := R₁)) Υ
  have e₅ := mul_le_mul_of_nonneg_left
    (show (R₁ - (E.z 3).average) * (R₁ - 1 - (E.z 3).average) ≤ 4 * R₁ ^ 2 by nlinarith) Υ
  have eq_add : (E.eq_add : ℝ) = 3 * R₀ + R₁ := by exact_mod_cast h.eq_add
  rw [Fin.sum_univ_four]
  push_cast at real
  rw [eq_add] at real e₃ ⊢
  linarith

end Struct44
end NSStruct
end CoreLib
