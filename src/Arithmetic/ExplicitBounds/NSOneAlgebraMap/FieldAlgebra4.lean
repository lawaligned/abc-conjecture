import Arithmetic.ExplicitBounds.NSOneAlgebraMap.FinrankAlgebraicNumbers2Def
import Arithmetic.ExplicitBounds.NSLeExpSub.OneExistsDerivationLeOne

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

private theorem mul_pow_eq_mul_pow {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers2 Ω]
    (D : Derivation AlgebraicNumbers2 Ω Ω) {z : Ω}
    (hz : z ≠ 0) (hD : D z = 1) (n : ℤ) : z * D (z ^ n) = n * z ^ n := by
  rw [Derivation.leibniz_zpow, hD, zpow_sub_one₀ hz]
  simp only [smul_eq_mul, zsmul_eq_mul, mul_one]
  field_simp

private theorem mul_pow_mul_pow_sub_mul_pow {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers2 Ω] (D : Derivation AlgebraicNumbers2 Ω Ω) {z : Ω}
    (hz : z ≠ 0)
    (hD : D z = 1) (a b : Ω) (m n : ℤ) :
    (m : Ω) * (a * z ^ m) * D (b * z ^ n) - n * (b * z ^ n) * D (a * z ^ m) =
      z ^ m * z ^ n * (m * a * D b - n * b * D a) := by
  have h1 := mul_pow_eq_mul_pow D hz hD n
  have h2 := mul_pow_eq_mul_pow D hz hD m
  apply mul_left_cancel₀ hz
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  linear_combination (↑m * a * z ^ m * b) * h1 - (↑n * b * z ^ n * a) * h2

theorem fieldAlgebra3 : FieldAlgebraAlgebraicNumbers2_2 := by
  intro Ω _ _ C v b e j w fn94 hw
  have : NS287.V.Struct69 AlgebraicNumbers2 Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩
  let P : NS287.V.fn3 AlgebraicNumbers2 Ω := v
  have h6 : ∀ f, P.1 f = v.1 f := fun _ => rfl
  set z := P.u
  set D := ExplicitBounds2.NSLeExpSub.existsDerivationEq AlgebraicNumbers2 z
  have hzs := ExplicitBounds2.NSLeExpSub.transcendentalAnd2 P
  have hDz : D z = 1 := ExplicitBounds2.NSLeExpSub.existsDerivation_eq_one hzs
  have h8 : z ≠ 0 := P.one_eq_exp_sub_one_and_eq.2.2
  have h9 : v.1 z = exp (-1 : ℤ) := P.one_eq_exp_sub_one_and_eq.1
  have h10 : ∀ n : ℤ, v.1 (z ^ n) = exp (-n) := fun n => by
    rw [map_zpow₀, h9, ← exp_zsmul, smul_eq_mul, mul_neg, mul_one]
  set x := C.t - algebraMap AlgebraicNumbers2 Ω b with h11
  set c := C.d z
  have h14 : ∀ f, C.d f = c * D f := fun f => by
    conv_lhs => rw [ExplicitBounds2.NSLeExpSub.eq_smul_existsDerivation hzs C.d]
    rfl
  have h15 : D x = D C.t := by
    rw [h11, map_sub, Derivation.map_algebraMap, sub_zero]
  have hc : c * D x = 1 := by rw [h15, ← h14, C.eqOne4]
  have hvx : v.1 x = exp (-(e : ℤ)) := fn94.2
  have hx0 : x ≠ 0 := fun h => by
    rw [h, map_zero] at hvx
    exact exp_ne_zero hvx.symm
  have h16 : P.fn66 x = e := by
    rw [NS287.V.fn3.fn66, h6, hvx, log_exp, neg_neg]
  have hn : ((P.fn66 x : ℤ) : AlgebraicNumbers2) ≠ 0 := by
    rw [h16]; exact_mod_cast fn94.1.ne'
  obtain ⟨h17, x2⟩ := ExplicitBounds2.NSLeExpSub.existsDerivation_ne_zero_and P hx0 hn
  have h18 : v.1 (D x) = exp (1 - e : ℤ) := by
    rw [← h6, P.one_eq10 h17, x2, h16, neg_sub]
  obtain ⟨w₁, h19, hww⟩ : ∃ w₁, v.1 w₁ = 1 ∧ w = w₁ * z ^ j := by
    refine ⟨w * z ^ (-j), ?_, ?_⟩
    · rw [map_mul, hw, h10, neg_neg, ← exp_add, neg_add_cancel, exp_zero]
    · rw [mul_assoc, ← zpow_add₀ h8, neg_add_cancel, zpow_zero, mul_one]
  obtain ⟨x₁, h20, hxx⟩ : ∃ x₁, v.1 x₁ = 1 ∧ x = x₁ * z ^ (e : ℤ) := by
    refine ⟨x * z ^ (-(e : ℤ)), ?_, ?_⟩
    · rw [map_mul, hvx, h10, neg_neg, ← exp_add, neg_add_cancel, exp_zero]
    · rw [mul_assoc, ← zpow_add₀ h8, neg_add_cancel, zpow_zero, mul_one]
  have h22 : v.1 (D w₁) ≤ 1 := ExplicitBounds2.NSLeExpSub.one_existsDerivation_le_one P h19.le
  have h24 : v.1 (D x₁) ≤ 1 := ExplicitBounds2.NSLeExpSub.one_existsDerivation_le_one P h20.le
  set E := (e : Ω) * x * D w - j * w * D x with h25
  have hE : E = z ^ (e : ℤ) * z ^ j * ((e : Ω) * x₁ * D w₁ - j * w₁ * D x₁) := by
    have := mul_pow_mul_pow_sub_mul_pow D h8 hDz x₁ w₁ (e : ℤ) j
    rw [Int.cast_natCast] at this
    rw [h25, hww, hxx, this]

  have h26 : v.1 E ≤ exp (-(e : ℤ) - j) := by
    rw [hE, map_mul, map_mul, h10, h10, ← exp_add, show -(e : ℤ) + -j = -(e : ℤ) - j by ring]
    refine mul_le_of_le_one_right' ((v.1.map_sub _ _).trans (max_le ?_ ?_))
    · rw [map_mul, map_mul, h20, mul_one, ← map_natCast (algebraMap AlgebraicNumbers2 Ω)]
      exact mul_le_one' (NS287.V.one_algebraMap_le_one2 P _) h22
    · rw [map_mul, map_mul, h19, mul_one, ← map_intCast (algebraMap AlgebraicNumbers2 Ω)]
      exact mul_le_one' (NS287.V.one_algebraMap_le_one2 P _) h24
  have hgoal : ((e : Ω) * x * C.d w - j * w) * D x = E := by
    rw [h14, h25]
    linear_combination (↑e * x * D w) * hc
  have h27 : v.1 ((e : Ω) * x * C.d w - j * w) * exp (1 - e : ℤ) ≤ exp (-(e : ℤ) - j) := by
    rw [← h18, ← map_mul, hgoal]
    exact h26
  refine lt_of_lt_of_eq ?_ hw.symm
  by_contra hlt
  have := (mul_le_mul' (not_lt.1 hlt) (le_refl (exp (1 - e : ℤ)))).trans h27
  rw [← exp_add, exp_le_exp] at this
  omega

end ExplicitBounds2.NSOneAlgebraMap
