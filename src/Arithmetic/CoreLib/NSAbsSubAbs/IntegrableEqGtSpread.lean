module

public import Arithmetic.CoreLib.NSAbsSubAbs.MeasurableEqGtRel

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace CoreLib.NSAbsSubAbs
open ModularVal RFiltration
variable {L : Type*} [ValLattice L]

theorem zero_le_sqrtMul (x y : RFiltration L) : 0 ≤ sqrtMulIntegral x y := Real.sqrt_nonneg _

theorem eq_zero97 {x y : RFiltration L} {r : ℝ} (h : ∀ a, x.step a ≤ y.step (a - r)) : fn87 x y r = 0 := by
  simp only [fn87, fun a => rel2 (h a), integral_zero]

theorem sqrtMul_eq_zero2 (x : RFiltration L) : sqrtMulIntegral x x = 0 := by
  have zero : ∫ r in Ioi (0:ℝ), fn87 x x r = 0 := setIntegral_eq_zero_of_forall_eq_zero fun r hr =>
    eq_zero97 fun a => x.anti (sub_le_self a (le_of_lt hr))
  simpa [zero] using sqrtMul_pow_eq_mul x x

theorem add_le_add7 (x y z : RFiltration L) (r r' : ℝ) : fn87 x z (r + r') ≤ fn87 x y r + fn87 y z r' := by
  have shift : fn87 y z r' = ∫ a, rel (y.step (a - r)) (z.step (a - r - r')) :=
    (integral_sub_right_eq_self (fun a => rel (y.step a) (z.step (a - r'))) r).symm
  have int : Integrable fun a => rel (y.step (a - r)) (z.step (a - r - r')) :=
    (integrable_eq_gt_rel2 y z r').comp_sub_right r
  rw [shift, fn87, fn87, ← integral_add (integrable_eq_gt_rel2 x y r) int]
  refine integral_mono (integrable_eq_gt_rel2 x z _) ((integrable_eq_gt_rel2 x y r).add int) fun a => ?_
  simp only [sub_add_eq_sub_sub]
  exact rel_le_rel_add_rel _ _ _

theorem integral_ioi_zero_le_inv_mul_integral (x y z : RFiltration L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    ∫ r in Ioi (0:ℝ), fn87 x z r ≤ s⁻¹ * (∫ r in Ioi (0:ℝ), fn87 x y r) + t⁻¹ * ∫ r in Ioi (0:ℝ), fn87 y z r := by
  have int : ∀ (x y : RFiltration L) {s : ℝ}, 0 < s → IntegrableOn (fun r => fn87 x y (s * r)) (Ioi 0) := fun x y s hs =>
    (integrableOn_Ioi_comp_mul_left_iff (fn87 x y) 0 hs).2 (by simpa using integrableOn_ioi_zero3 x y)
  have scale : ∀ (x y : RFiltration L) {s : ℝ}, 0 < s →
      s⁻¹ * ∫ r in Ioi (0:ℝ), fn87 x y r = ∫ r in Ioi (0:ℝ), fn87 x y (s * r) := fun x y s hs => by
    rw [integral_comp_mul_left_Ioi (fn87 x y) 0 hs, mul_zero, smul_eq_mul]
  rw [scale x y hs, scale y z ht, ← integral_add (int x y hs) (int y z ht)]
  refine integral_mono (integrableOn_ioi_zero3 x z) ((int x y hs).add (int y z ht)) fun r => ?_
  have := add_le_add7 x y z (s * r) (t * r)
  rwa [← add_mul, h, one_mul] at this

theorem sqrtMul_pow_le_inv (x y z : RFiltration L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    sqrtMulIntegral x z ^ 2 ≤ s⁻¹ * sqrtMulIntegral x y ^ 2 + t⁻¹ * sqrtMulIntegral y z ^ 2 := by
  have h₁ := integral_ioi_zero_le_inv_mul_integral x y z hs ht h
  have h₂ := integral_ioi_zero_le_inv_mul_integral z y x ht hs (by linarith)
  simp only [sqrtMul_pow_eq_mul]
  linarith

theorem sqrtMul_le_sqrtMul_add_sqrtMul2 (x y z : RFiltration L) : sqrtMulIntegral x z ≤ sqrtMulIntegral x y + sqrtMulIntegral y z := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = sqrtMulIntegral x y + ε / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = sqrtMulIntegral y z + ε / 2 := ⟨_, rfl⟩
  have a₀ : 0 < a := by linarith [zero_le_sqrtMul x y]
  have b₀ : 0 < b := by linarith [zero_le_sqrtMul y z]
  have le : sqrtMulIntegral x z ^ 2 ≤ (a + b) ^ 2 :=
    calc sqrtMulIntegral x z ^ 2 ≤ (a / (a + b))⁻¹ * sqrtMulIntegral x y ^ 2 + (b / (a + b))⁻¹ * sqrtMulIntegral y z ^ 2 :=
          sqrtMul_pow_le_inv x y z (by positivity) (by positivity) (by field_simp)
      _ ≤ (a / (a + b))⁻¹ * a ^ 2 + (b / (a + b))⁻¹ * b ^ 2 := by
          gcongr <;> first | exact zero_le_sqrtMul _ _ | linarith
      _ = (a + b) ^ 2 := by field_simp
  linarith [abs_le_of_sq_le_sq' le (by positivity)]

theorem measurable_eq_gt_spread (x y : RFiltration L) : Measurable fun a => spread (x.step a) (y.step a) := by
  simpa only [spread_eq_rel_add, sub_zero] using (measurable_eq_gt_rel x y 0).fun_add (measurable_eq_gt_rel y x 0)

theorem integral_ofReal_spread_step (x y : RFiltration L) :
    ∫⁻ a, ENNReal.ofReal (spread (x.step a) (y.step a)) = ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂joint x y := by
  have h₁ := integral_ofReal_rel_step x y 0
  have h₂ := integral_ofReal_rel_step y x 0
  have m₁ := measurable_eq_gt_rel x y 0
  rw [joint_eq_joint_map x y, lintegral_map (by fun_prop) measurable_swap] at h₂
  simp only [sub_zero, Prod.fst_swap, Prod.snd_swap] at h₁ h₂ m₁
  simp only [spread_eq_rel_add, fun a b => ENNReal.ofReal_add (zero_le_rel (L := L) a b) (zero_le_rel b a)]
  rw [lintegral_add_left m₁.ennreal_ofReal, h₁, h₂, ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun p => ?_
  rcases le_total p.1 p.2 with h | h
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), zero_add, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), add_zero, abs_of_nonneg (sub_nonneg.2 h)]

theorem integrable_eq_gt_spread (x y : RFiltration L) : Integrable fun a => spread (x.step a) (y.step a) := by
  have int : Integrable fun a => rel (x.step a) (y.step (a - 0)) + rel (y.step a) (x.step (a - 0)) :=
    (integrable_eq_gt_rel2 x y 0).add (integrable_eq_gt_rel2 y x 0)
  simpa only [spread_eq_rel_add, sub_zero] using int

theorem integral_spread_step_eq (x y : RFiltration L) : ∫ a, spread (x.step a) (y.step a) = ∫ p, |p.1 - p.2| ∂joint x y := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => zero_le_spread2 _ _) (integrable_eq_gt_spread x y).1,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => abs_nonneg _) (by fun_prop), integral_ofReal_spread_step]

theorem integral_pow_le_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ μ.real univ * ∫ ω, f ω ^ 2 ∂μ := by
  have int := hf.integrable one_le_two
  have aux22 : ∀ t : ℝ, 0 ≤ μ.real univ * (t * t) + (-2 * ∫ ω, f ω ∂μ) * t + ∫ ω, f ω ^ 2 ∂μ := fun t => by
    have expand : ∫ ω, (t * t + (-2 * t) * f ω + f ω ^ 2) ∂μ =
        μ.real univ * (t * t) + (-2 * t) * (∫ ω, f ω ∂μ) + ∫ ω, f ω ^ 2 ∂μ := by
      have lin : Integrable (fun ω => t * t + (-2 * t) * f ω) μ := (integrable_const _).add (int.const_mul _)
      rw [integral_add lin hf.integrable_sq,
        integral_add (integrable_const _) (int.const_mul _), integral_const, integral_const_mul, smul_eq_mul]
    have nonneg : 0 ≤ ∫ ω, (t * t + (-2 * t) * f ω + f ω ^ 2) ∂μ :=
      integral_nonneg fun ω => by dsimp only [Pi.zero_apply]; nlinarith [sq_nonneg (t - f ω)]
    linarith
  have := discrim_le_zero aux22
  rw [discrim] at this
  linarith

theorem spread_step_integral (x y : RFiltration L) : ∫ a, spread (x.step a) (y.step a) ≤ √(totalOf L) * sqrtMulIntegral x y := by
  have cs := integral_pow_le_real (show MemLp (fun p : ℝ × ℝ => |p.1 - p.2|) 2 (joint x y) from (memLp_eq_gt_one_sub_joint x y).abs)
  simp only [sq_abs, ← sqrtMul_pow_eq_integral_one_sub_pow, joint_real_univ_eq] at cs
  rw [integral_spread_step_eq]
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) (zero_le_sqrtMul x y))).2
  rwa [mul_pow, Real.sq_sqrt ValLattice.zero_le_totalOf]

theorem eq446 {x y : RFiltration L} (h : sqrtMulIntegral x y = 0) : x = y := by
  have zero : ∫ a, spread (x.step a) (y.step a) = 0 :=
    le_antisymm (by simpa [h] using spread_step_integral x y) (integral_nonneg fun a => zero_le_spread2 _ _)
  rw [integral_eq_zero_iff_of_nonneg (fun a => zero_le_spread2 _ _) (integrable_eq_gt_spread x y)] at zero
  exact eq344 (Measure.dense_of_ae zero) fun a ha => eq345 ha

end CoreLib.NSAbsSubAbs
