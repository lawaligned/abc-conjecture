module

public import Arithmetic.CoreLib.DegreeFn.SumMemPadicValInt
public import Arithmetic.CoreLib.NSStruct.BoxProdFinEq
public import Arithmetic.CoreLib.NSStruct.SumFinMulTheoremZero

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib
namespace NSStruct
open MetricCone GlobalSystem Matrix
variable {A : GlobalSystem}

theorem zero_eq_zero_and {k : ℕ} (E : ProjLine.Data2 A.M k) (fin : ∀ v, A.RangeStepFinite (E.z v)) (l : Fin k → ℤ × ℤ)
    (prim : ∀ v, IsCoprime (l v).1 (l v).2) (eqGt15 : ∀ v, E.g v 0 = ![((l v).1 : ℚ), (l v).2]) :
    ∃ E' : Data2FinImpMatrixFin A k, (∀ v, E'.g v 0 = E.g v 0) ∧ E'.z = E.z ∧ E'.R = E.R ∧
      ∀ v p, E'.u v p = (l v).1 * p.1 + (l v).2 * p.2 := by
  choose x y h using prim
  let field40 : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![(l v).1, (l v).2; -y v, x v]
  have one : ∀ v, (field40 v).det = 1 := fun v => by
    rw [det_fin_two_of, ← h v]
    ring
  have first : ∀ v, castMat ℚ (field40 v) 0 = E.g v 0 := fun v => by
    rw [eqGt15]
    ext i
    fin_cases i <;> rfl
  refine ⟨⟨⟨fun v => castMat ℚ (field40 v), fun v => ?_, fun v w h => ?_, E.z, E.R, E.int⟩, field40, fun _ => rfl, one, fin,
    Finset.univ.sup fun v => supEqGtOneNatAbs (field40 v), fun v => Finset.le_sup (f := fun v => supEqGtOneNatAbs (field40 v))
      (Finset.mem_univ v)⟩, first, rfl, rfl, fun _ _ => rfl⟩
  · rw [castMat, ← Int.cast_det, one]
    simp
  · simpa only [first] using E.field16 h

structure Struct44 (a b c : ℕ) (E : ProjLine.Data2 A.M 4) (R₀ R₁ : ℕ) (ν : Struct24 A) : Prop where
  a_pos : 1 ≤ a
  le : a ≤ b
  add : a + b = c
  field42 : Nat.Coprime a b
  oneLe6 : 1 ≤ R₀
  oneLe5 : 1 ≤ R₁
  fin : ∀ v, A.RangeStepFinite (E.z v)
  range : E.R = ![R₀, R₀, R₀, R₁]
  eqGt15 : (fun v => E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]]
  off : ∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)

namespace Struct44
variable {a b c : ℕ} {E : ProjLine.Data2 A.M 4} {R₀ R₁ : ℕ} {ν : Struct24 A} (h : Struct44 a b c E R₀ R₁ ν)
include h

theorem eq_add : E.eq_add = 3 * R₀ + R₁ := by
  simp [ProjLine.Data2.eq_add, h.range, Fin.sum_univ_four]
  ring
theorem ne_zero11 : a ≠ 0 := by have := h.a_pos; omega
theorem ne_zero20 : b ≠ 0 := by have := h.a_pos; have := h.le; omega
theorem ne_zero16 : c ≠ 0 := by have := h.a_pos; have := h.add; omega
theorem coprime5 : Nat.Coprime a c := by rw [← h.add]; simpa using h.field42
theorem coprime4 : Nat.Coprime b c := by rw [← h.add]; simpa using h.field42.symm
theorem integralIn5 : ProjLine.IntegralIn (E.z 3) R₁ := by simpa [h.range] using E.int 3
theorem int (v : Fin 3) : ProjLine.IntegralIn (E.z v.castSucc) R₀ := by
  have := E.int v.castSucc
  fin_cases v <;> simpa [h.range] using this
theorem disjoint_supp {u : ℕ} (hu : u ∣ a * b * c * (a + c)) (h6 : u ≠ 0) : Disjoint (fn268 u) ν.supp :=
  Finset.disjoint_left.2 fun ℓ h₁ h₂ => h.off ℓ h₂ (((mem_iff_dvd h6).1 h₁).trans hu)

theorem pred_one_sub_one : E.Pred49 (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have : (c : ℚ) + a ≠ 0 := by have := h.a_pos; positivity
  rw [ProjLine.Data2.mulSum, congrFun h.eqGt15 v]
  fin_cases v <;> simp [this]

theorem fn216 (d : DegreeFn A) {C : ℝ} (hC : d.DataFinStructFin C) :
    d.degAddSum ν (E.fn138 (2 * E.eq_add)) + Real.log c * ((E.eq_add + ∑ v, (E.z v).average) * (R₁ - (E.z 3).average)) ≤
      -d.subSumMem ν (E.eq20 (1, -1)) + Real.log c * nrm (E.z 3).average2 * nrm (E.eq20 (1, -1)).average2 +
        Real.log 2 * (R₁ * E.eq_add) + C * E.eq_add ^ 2 * Real.log (2 * E.eq_add) := by
  obtain ⟨E', hg, hz, hR, hu⟩ := zero_eq_zero_and E h.fin ![(1, 0), (-1, 1), (0, 1), (c, -a)]
    (fun v => by
      fin_cases v
      exacts [isCoprime_one_left, isCoprime_one_right, isCoprime_one_right,
        (Nat.isCoprime_iff_coprime.2 h.coprime5.symm).neg_right])
    (fun v => by rw [congrFun h.eqGt15 v]; fin_cases v <;> simp)
  have pt : oneNamespaceGlobalSystem (1, -1) = (1, -1) := by simp [oneNamespaceGlobalSystem]
  have hac : a + c ≠ 0 := by have := h.a_pos; omega
  obtain ⟨off, fib⟩ := pred_and_eq hg hz hR h.pred_one_sub_one
  have eq_add : E'.eq_add = E.eq_add := by rw [ProjLine.Data2.eq_add, hR]; rfl
  have u₃ : E'.u 3 (1, -1) = (a + c : ℕ) := by simp [hu, add_comm]
  have star := (hC E' (1, -1) ν (fun v => if v = 3 then fn268 (a + c) else ∅) isCoprime_one_left (pt ▸ off)
    (fun v w hvw => by by_cases fn94 : v = 3 <;> simp [fn94, show v = 3 → w ≠ 3 from fun e e' => hvw (e.trans e'.symm)])
    (fun v => by
      split_ifs
      exacts [h.disjoint_supp (dvd_mul_left _ _) hac, Finset.disjoint_empty_left _])).1
  have ln : sumMemPadicValInt (fn268 (a + c)) (a + c : ℕ) = Real.log (a + c : ℕ) := by
    simp only [sumMemPadicValInt, ← sum_mem_log_mul_padicValInt_eq_log hac, mul_comm]
  have h6 : ∀ u, sumMemPadicValInt ∅ u = 0 := fun _ => Finset.sum_empty
  have ht₀ : ht (1, -1) = 0 := by simp [ht]
  simp only [pt, fib, eq_add, eq341 hg hz hR, hz, hR, h.range, Fin.sum_univ_four, Fin.reduceEq, reduceIte, u₃, ln,
    h6, ht₀, ← mul_eq_sum_mem3 hac, Finset.sum_empty, mul_zero, zero_mul, zero_add, add_zero] at star
  have hp : ((1, -1) : ℚ × ℚ) ≠ 0 := h.pred_one_sub_one.1
  have fn225 : ProjLine.IntegralIn (E.eq20 (1, -1)) E.eq_add := E.eq502 h.pred_one_sub_one ▸ E.integralIn13 hp
  have mean : (E.eq20 (1, -1)).average = ∑ v, (E.z v).average := E.eq502 h.pred_one_sub_one ▸ E.average_eq_sum_average hp
  have mul2 := (abs_le.1 (aux283 (Int.natCast_ne_zero.2 hac) (E.eq20 (1, -1)) (E.z 3))).2
  rw [Int.cast_natCast, Nat.abs_cast] at mul2
  have hc : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.ne_zero16)
  have low : Real.log c ≤ Real.log (a + c : ℕ) := Real.log_le_log hc (by exact_mod_cast Nat.le_add_left c a)
  have high : Real.log (a + c : ℕ) ≤ Real.log 2 + Real.log c := by
    rw [← Real.log_mul two_ne_zero hc.ne']
    refine Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hac) ?_
    exact_mod_cast (by have := h.add; omega : a + c ≤ 2 * c)
  have n₀ := mul_nonneg (zero_le_nrm (E.z 3).average2) (zero_le_nrm (E.eq20 (1, -1)).average2)
  have n₁ := mul_le_mul (nrm_average_le h.integralIn5) (nrm_average_le fn225) (zero_le_nrm _) R₁.cast_nonneg
  have m₀ : 0 ≤ (E.eq_add + (E.eq20 (1, -1)).average) * (R₁ - (E.z 3).average) :=
    mul_nonneg (by linarith [(abs_le.1 (abs_average_abs_le fn225)).1]) (by linarith [(abs_le.1 (abs_average_abs_le h.integralIn5)).2])
  have h₁ := mul_le_mul_of_nonneg_right low m₀
  have h₂ := mul_le_mul_of_nonneg_right high n₀
  have h₃ := mul_le_mul_of_nonneg_left n₁ (Real.log_nonneg one_le_two)
  rw [← mean]
  simp only [cons_val] at star
  rw [eq_add] at star
  linarith

end Struct44
end NSStruct
end CoreLib
