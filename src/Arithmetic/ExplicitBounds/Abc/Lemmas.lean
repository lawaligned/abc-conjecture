import Arithmetic.CoreLib.DegreeFn.SubSumTrivEq
import Arithmetic.CoreLib.NSDivMulPow.Lemmas
import Arithmetic.CoreLib.NSDivMulPow.NrmEqEqAverageEq
import Arithmetic.ExplicitBounds.Abc.DataFin2
import Arithmetic.CoreLib.SubUnitFintype.SubUnitFintype

section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds2.Abc.NSAddMulSqrt
open CoreLib
open MetricCone Convexity
namespace NSDivMulPow
open CoreLib.NSDivMulPow
private theorem div_mul_pow_add_mul_le_mul {β B a ϱ ε t : ℝ} (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (ha : 0 < a)
    (h6 : 0 < ϱ) (hε : 0 ≤ ε) {Λ : ℝ} (hΛ : Λ = 2 * β * a / ϱ)
             (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have h11 : 0 < β := one_pos.trans_le hβ
  have h8 : 0 < Λ := by rw [hΛ]; positivity
  have hs : √(ε / Λ) ^ 2 = ε / Λ := Real.sq_sqrt (by positivity)
  have s0 := Real.sqrt_nonneg (ε / Λ)
  set s := √(ε / Λ)
  have mul2 : B * a * t ≤ β ^ 2 * a * (2 * a / Λ + 8 * s) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (B * a * t) ^ 2 = B ^ 2 * a ^ 2 * t ^ 2 := by ring
      _ ≤ B ^ 2 * a ^ 2 * (B * (2 * a / Λ + 8 * s) ^ 2) := by gcongr
      _ = B ^ 3 * (a * (2 * a / Λ + 8 * s)) ^ 2 := by ring
      _ = _ := by rw [← hB]; ring
  have first : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by rw [hΛ]; field_simp
  have second : β ^ 2 * a * (2 * a / Λ) = β * a * ϱ := by rw [hΛ]; field_simp
  have h14 : β ^ 2 * a * (8 * s) ≤ β * a * ϱ + 8 * (β ^ 2 * ε) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have : (β ^ 2 * a * (8 * s)) ^ 2 = 32 * (β * a * ϱ) * (β ^ 2 * ε) := by
      rw [mul_pow, mul_pow 8, hs, hΛ]; field_simp; ring
    nlinarith [sq_nonneg (β * a * ϱ - 8 * (β ^ 2 * ε))]
  have : ε ≤ β ^ 2 * ε := le_mul_of_one_le_left hε (one_le_pow₀ hβ)
  linarith

private theorem log_mul_pow_le_mul_log_add {R B a : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ B) (ha : 1 ≤ a) :
    Real.log (2 * R * ⌈2 * B * a ^ 2⌉₊) ≤ 4 * Real.log (2 + R * B * a) := by
  have one : 1 ≤ B * a ^ 2 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ ha)
  have low : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have high : (⌈2 * B * a ^ 2⌉₊ : ℝ) ≤ 3 * (B * a ^ 2) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * B * a ^ 2 by positivity)]
  have t0 : 0 ≤ R * B * a := by positivity
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
  refine Real.log_le_log (mul_pos (by positivity) (by linarith)) ?_
  calc 2 * R * ⌈2 * B * a ^ 2⌉₊ ≤ 2 * R * (3 * (B * a ^ 2)) := by gcongr
    _ = 6 * (R * B * a ^ 2) * 1 := by ring
    _ ≤ 6 * (R * B * a ^ 2) * (R * B) := by gcongr; exact one_le_mul_of_one_le_of_one_le hR hB
    _ = 6 * (R * B * a) ^ 2 := by ring
    _ ≤ (2 + R * B * a) ^ 4 := by nlinarith [pow_nonneg t0 2, pow_nonneg t0 3, pow_nonneg t0 4]

private theorem stepEq_inv {K : Type} [Field K] {M : FinSystem.{0} K} {y : M.F}
    {R N : ℕ} (hN : 0 < N)
    (h : ProjLine.IntegralIn y R) : StepEqStep y (N : ℝ)⁻¹ R := by
  refine ⟨fun a => ?_, (stepEq_one_iff_integralIn.2 h).2⟩
  have h11 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have statement_eq : ⌈(⌈a * N⌉ : ℝ) / N⌉ = ⌈a⌉ := eq_of_forall_ge_iff fun k => by
    rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ h11, ← Int.cast_natCast, ← Int.cast_mul,
        Int.cast_le, Int.ceil_le,
      Int.cast_mul, Int.cast_natCast, mul_le_mul_iff_left₀ h11]
  rw [h.1 a, h.1 (_ * _), div_inv_eq_mul, inv_mul_eq_div, statement_eq]

variable {A : GlobalSystem} (d : DegreeFn A) (ν : A.Struct24) {B : ℕ} (c : Nat.Primes → Fin B)
    {a : ℝ} {y : A.M.F}

private theorem sub_subSum_le_mul_nrm_average_add [NeZero B] {I : Fin B → Finset CoordIdx}
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ fn26 (ofCoords (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
        (size_le : ∀ i, size ν c i ≤ a)
    {C β : ℝ} (hC : d.ZeroLtImp14 C) (C0 : 0 ≤ C) (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3)
        (h9 : β ≤ B) (ha : 1 ≤ a)
    {R : ℕ} (hR : (1 : ℝ) ≤ R) (r3 : A.RangeStepFinite y) (hy : ProjLine.IntegralIn y R) :
    -d.subSumMem ν y ≤ 3 * β * a * nrm y.average2 + (18 * C + 33) * β ^ 2 * R * Real.log (2 + R * B * a) := by
  have h10 : (1 : ℝ) ≤ B := hβ.trans h9
  have x3 := log_mul_pow_le_mul_log_add hR h10 ha
  have fn230 : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos
                   (le_add_of_nonneg_right (by positivity)))
  have h11 : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have hN : 0 < ⌈2 * B * a ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
  set N := ⌈2 * B * a ^ 2⌉₊
  set L := Real.log (2 + R * B * a)
  have NS456 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have range : ((R * N : ℕ) : ℝ) * (N : ℝ)⁻¹ = R := by push_cast; field_simp
  have x2 := zero_le_nrm y.average2
  set ϱ := nrm y.average2 + a⁻¹ with h6
  have h14 : a * ϱ = a * nrm y.average2 + 1 := by rw [h6]; field_simp
  have h15 : 0 < ϱ := by positivity
  set Λ := 2 * β * a / ϱ with hΛ
  have h8 : 0 < Λ := by positivity
  have h16 : Λ * (N : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity), hΛ, div_le_iff₀ h15]
    calc 2 * β * a = 2 * β * a * 1 := by ring
      _ ≤ 2 * B * a * (a * ϱ) := by gcongr; rw [h14]; exact le_add_of_nonneg_left (by positivity)
      _ = 2 * B * a ^ 2 * ϱ := by ring
      _ ≤ N * ϱ := by gcongr
  obtain ⟨t, ht, le⟩ := le123 d ν c hI fixed size_le (z := y) (ε := (2 * C + 3) * R * L)
      (r := R * N) hC
    (δ := (N : ℝ)⁻¹) (by positivity) h8 (by positivity)
                           (by rw [range]; exact (inv_le_one_of_one_le₀ NS456).trans hR)
    (by
      rw [range, div_inv_eq_mul]
      have := mul_le_mul_of_nonneg_left x3 (show 0 ≤ C * R by positivity)
      have := mul_le_mul_of_nonneg_left h16 (show (0 : ℝ) ≤ R by positivity)
      have := mul_le_mul_of_nonneg_left fn230 (show (0 : ℝ) ≤ R by positivity)
      linarith)
    ⟨r3, by rw [range]; exact stepEq_inv hN hy⟩
  have total := div_mul_pow_add_mul_le_mul hβ hB (by positivity) h15 (by positivity) hΛ ht
  have penalty : Λ / 2 * nrm y.average2 ^ 2 ≤ Λ / 2 * ϱ ^ 2 := by
    gcongr; exact le_add_of_nonneg_right (by positivity)
  have Pred41 : β * 1 * 1 * (1 / 2) ≤ β * β * R * L := by gcongr
  have split : β * (a * ϱ) = β * (a * nrm y.average2 + 1) := by rw [h14]
  linarith

private theorem sub_subSum_le_mul2 [NeZero B] (size_le : ∀ i, size ν c i ≤ a) {R : ℕ}
    (small : a ≤ 1 ∨ R = 0)
    (r3 : A.RangeStepFinite y) (hy : ProjLine.IntegralIn y R) : -d.subSumMem ν y ≤ B * R := by
  have a0 : 0 ≤ a := (zero_le_size ν c 0).trans (size_le 0)
  have le := sub_subSum_le_mul d ν c size_le .univ r3
  have range := nrm_average_le2 (totalOf_eq_one A) R.cast_nonneg (stepEq_one_iff_integralIn.2 hy)
  rw [univ_eq3] at le
  refine le.trans ((mul_le_mul_of_nonneg_left range (by positivity)).trans ?_)
  rcases small with h | rfl
  · calc B * a * R ≤ B * 1 * R := by gcongr
      _ = B * R := by ring
  · simp

private theorem bound [NeZero B] {I : Fin B → Finset CoordIdx}
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ fn26 (ofCoords (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
        (size_le : ∀ i, size ν c i ≤ a)
    {C₀ C : ℝ} (hC₀ : d.ZeroLtImp14 C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) {R : ℕ} (r3 : A.RangeStepFinite y)
    (hy : ProjLine.IntegralIn y R) : -d.subSumMem ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * nrm y.average2 + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log
          (2 + R * B * a) := by
  have a0 : 0 ≤ a := (zero_le_size ν c 0).trans (size_le 0)
  have h10 : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.one_le
  have hβ : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow h10 (by norm_num)
  have h9 : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le h10 (by norm_num : 3 / 4 ≤ (1 : ℝ))
  have h11 : B ≤ (B : ℝ) ^ (3 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le h10 (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have two : (B : ℝ) ^ (3 / 2 : ℝ) = ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg]; norm_num
  have four : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = B ^ 3 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg, ← Real.rpow_natCast]; norm_num
  have fn230 : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos
                   (le_add_of_nonneg_right (by positivity)))
  have x2 := zero_le_nrm y.average2
  have h14 : 2 ≤ C := by linarith
  rw [two] at h11 ⊢
  set β := (B : ℝ) ^ (3 / 4 : ℝ)
  by_cases small : a ≤ 1 ∨ R = 0
  · calc -d.subSumMem ν y ≤ B * R := sub_subSum_le_mul2 d ν c size_le small r3 hy
      _ = 2 * B * R * (1 / 2) := by ring
      _ ≤ C * β ^ 2 * R * Real.log (2 + R * B * a) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · push Not at small
    refine (sub_subSum_le_mul_nrm_average_add d ν c hI fixed size_le hC₀ C0 hβ four h9 small.1.le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 small.2) r3 hy).trans ?_
    gcongr
    norm_num
end NSDivMulPow

namespace DegreeFn
open CoreLib.DegreeFn
variable {A : GlobalSystem} (d : DegreeFn A)

theorem _root_.ExplicitBounds2.Abc.NSAddMulSqrt.finImp16 {C₀ C : ℝ} (box : d.ZeroLtImp14
    C₀) (C0 : 0 ≤ C₀)
    (hC : 18 * C₀ + 33 ≤ C) : d.FinImpFinsetCoordIdxRenamingGroup C := by
  intro B I g ν c a hI fixed size_le y R r3 hy
  have : NeZero B := ⟨(c ⟨2, Nat.prime_two⟩).pos.ne'⟩
  rw [← NSDivMulPow.subSum_move_eqEq_eq d ν g⁻¹ r3, ← NSDivMulPow.nrm_eqEq_average_eq g⁻¹ y]
  refine NSDivMulPow.bound d _ c hI (fun ℓ hℓ h hh => ?_)
      (fun i => (NSDivMulPow.size_move_eq_size ν c g⁻¹ i).trans_le (size_le i)) box C0 hC
    (r3.eqEq9 g⁻¹) (stepEq_one_iff_integralIn.1 (NSDivMulPow.stepEq_eqEq g⁻¹ (stepEq_one_iff_integralIn.2 hy)))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul, fixed ℓ hℓ h hh]


theorem _root_.ExplicitBounds2.Abc.NSAddMulSqrt.finImp18 {C : ℝ} (hC : 18 * 96 + 33
    ≤ C) :
    d.FinImpFinsetCoordIdxRenamingGroup C :=
  ExplicitBounds2.Abc.NSAddMulSqrt.finImp16 d (box :=
      ExplicitBounds2.Abc.NSAddMulSqrt.zeroLt27 d (le_refl (96 : ℝ)))
      (C0 := by norm_num) hC

end DegreeFn
end ExplicitBounds2.Abc.NSAddMulSqrt
