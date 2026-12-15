module

public import Arithmetic.CoreLib.Closed.TotalOfEqOne
public import Arithmetic.CoreLib.Convexity.DistZeroPow
public import Arithmetic.CoreLib.PosPath.DistPowSubDist

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib
open MetricCone Convexity RFiltration
namespace Closed2
namespace TotalOfEqOne
variable {T : Closed2}

theorem add_eq_add24 {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) :
    T.toSubUnitFintype.fn269 (A ⊔ B) + T.toSubUnitFintype.fn269 (A ⊓ B) = T.toSubUnitFintype.fn269 A + T.toSubUnitFintype.fn269 B :=
  SubUnitFintype.add_eq_add23 (N := T.toSubUnitFintype) ⟨A, hA⟩ ⟨B, hB⟩

theorem abs_one_sub_one (F G : T.toSubUnitFintype.X) : |T.toSubUnitFintype.fn269 F.pt.1 - T.toSubUnitFintype.fn269 G.pt.1| ≤ dist F G := by
  have h := (ModularVal.abs_sub_abs_le3 F.pt G.pt).trans (PosPath.spread_le F G)
  rwa [rank_unit_eq_one, Real.sqrt_one, one_mul] at h

theorem aux295 {S : T.Sub Unit} (hS : T.MemAndLe S) (F G : T.toSubUnitFintype.X) :
    |T.limUnderAtTopEqGtPow S F.pt.1 - T.limUnderAtTopEqGtPow S G.pt.1| ≤ dist F G := by
  have h₁ := limUnder_sub_limUnder_le hS F.pt.2 G.pt.2
  have h₂ := limUnder_sub_limUnder_le hS G.pt.2 F.pt.2
  have h₃ := rel_one_toReal_le_dist F G
  have h₄ := rel_one_toReal_le_dist G F
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  rw [dist_comm] at h₄
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem limUnder_eq2 {n : T.Sub Unit} (hn : n ∈ T.L Unit) : T.limUnderAtTopEqGtPow T.o n = T.toSubUnitFintype.fn269 n := by
  simpa [pow_unit_eq2] using limUnder_pow_eq_card (ι := Unit) hn

theorem bounded2_7 {φ : ℝ} (hφ : 0 ≤ φ) : T.Bounded2 T.o φ :=
  ⟨T.zeroLeImpFintypeMem φ hφ _ mem_unit4, (powerOf_zero_eq2 mem_unit4).ge.trans (powerOf_le_powerOf2 (neg_nonpos.2 hφ) mem_unit4)⟩

theorem powerOf_powerOf_eq_powerOf {S : T.Sub Unit} (hS : T.MemAndLe S) {φ M : ℝ} (h : φ ≤ M) :
    T.powerOf (-M) S ⊓ T.powerOf (-φ) T.o = T.powerOf (-φ) S := by
  have pure := hS.2.2 (M - φ) (sub_nonneg.2 h)
  rw [pow_unit_eq2] at pure
  rw [show -φ = -M + (M - φ) by ring, powerOf_add_powerOf _ _ mem_unit4, powerOf_add_powerOf _ _ hS.1,
    ← powerOf_eq_powerOf2 _ hS.1 (T.fintypeMemPowerOf _ _ mem_unit4), pure]

private theorem eq_limUnder_add_powerOf {S G n : T.Sub Unit} {φ M : ℝ} (hS : T.MemAndLe S) (hG : G ∈ T.L Unit) (hn : n ∈ T.L Unit)
    (hb : T.Bounded2 n φ) (hM : φ ≤ M) (low : T.powerOf (-φ) S ≤ G) (high : G ≤ T.powerOf (-M) S ⊔ T.powerOf φ T.o) :
    T.toSubUnitFintype.fn269 (n ⊓ G) = T.limUnderAtTopEqGtPow S n + (T.toSubUnitFintype.fn269 (G ⊓ T.powerOf φ T.o) - T.toSubUnitFintype.fn269 (T.powerOf φ T.o) +
      T.toSubUnitFintype.fn269 (T.powerOf (-φ) S ⊔ T.powerOf φ T.o) - φ * T.fn262 S) := by
  have hE : T.powerOf φ T.o ∈ T.L Unit := powerOf_mem φ mem_unit6
  have hW : T.powerOf (-φ) S ⊔ T.powerOf φ T.o ∈ T.L Unit := by
    simpa only [pow_unit_eq2] using T.fintypeMemPowerOfPowMem φ _ (T.fintypeMemPowerOf (-φ) S hS.1)
  have meet : n ⊓ G ⊔ T.powerOf φ T.o = n ⊓ (T.powerOf (-φ) S ⊔ T.powerOf φ T.o) := by
    rw [inf_sup_assoc_of_le _ hb.1]
    refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left n (sup_le_sup_right low _))
    calc n ⊓ (G ⊔ T.powerOf φ T.o) ≤ T.powerOf (-φ) T.o ⊓ (T.powerOf (-M) S ⊔ T.powerOf φ T.o) :=
          inf_le_inf hb.2 (sup_le high le_sup_right)
      _ = T.powerOf (-φ) S ⊔ T.powerOf φ T.o := by
          rw [← inf_sup_assoc_of_le _ (hb.1.trans hb.2), inf_comm, powerOf_powerOf_eq_powerOf hS hM]
  have h₁ := add_eq_add24 ((T.L Unit).inf_mem hn hG) hE
  have h₂ := add_eq_add24 hn hW
  have h₃ := (pow_powerOf_sub_mem hS hn φ).2
  rw [← limUnder_eq_pow_powerOf hS hn hb.2, pow_unit_eq2] at h₃
  rw [meet, inf_right_comm, inf_eq_right.2 hb.1, inf_comm _ G] at h₁
  rw [← sup_assoc, sup_right_comm, sup_eq_left.2 hb.1] at h₂
  linarith

variable {𝔏 : Type} [ValLattice 𝔏] {P : T.TotalOfEqOne 𝔏} {s : ℝ → 𝔏} {G n : T.Sub Unit}

theorem RangeEqGtPowerOf.sub_eq_limUnder_inclOf (h : P.RangeEqGtPowerOf s G) (hs : Struct12 s) (hn : n ∈ T.L Unit) {φ : ℝ} (hφ : 0 ≤ φ)
    (hb : T.Bounded2 n φ) (e : s (-φ) = s φ) :
    T.toSubUnitFintype.fn269 (n ⊓ G) - T.toSubUnitFintype.fn269 (T.o ⊓ G) = T.limUnderAtTopEqGtPow (P.inclOf (s φ)) n := by
  obtain ⟨R, hR, -, top⟩ := hs.and2
  have high : G ≤ T.powerOf (-(R + φ)) (P.inclOf (s φ)) ⊔ T.powerOf φ T.o := h.le110 fun β => by
    rcases le_total β (-φ) with h₁ | h₁
    · exact (((powerOf_le_powerOf_iff _ (P.inclOf_mem_unit _) mem_unit4).2 (P.inclOf_le2 _)).trans
        (powerOf_le_powerOf2 (by linarith) mem_unit4)).trans le_sup_right
    rcases le_total β R with h₂ | h₂
    · exact (((powerOf_le_powerOf_iff _ (P.inclOf_mem_unit _) (P.inclOf_mem_unit _)).2 (P.inclOf.monotone (e ▸ hs.anti h₁))).trans
        (powerOf_le_powerOf2 (by linarith) (P.inclOf_mem_unit _))).trans le_sup_left
    · rw [top β h₂, P.inclOf_bot_eq_bot, powerOf_bot_sub_eq_bot]
      exact bot_le
  have hM : φ ≤ R + φ := le_add_of_nonneg_left hR
  rw [eq_limUnder_add_powerOf (P.pure _) (h.mem53 hs) hn hb hM (h.le φ) high,
    eq_limUnder_add_powerOf (P.pure _) (h.mem53 hs) mem_unit6 (bounded2_7 hφ) hM (h.le φ) high, limUnder_eq_zero2 (P.pure _)]
  ring

variable (P) in
def limUnderInclOfStep (y : RFiltration 𝔏) (n : T.Sub Unit) (β : ℝ) : ℝ :=
  T.limUnderAtTopEqGtPow (P.inclOf (y.step β)) n - if β < 0 then T.toSubUnitFintype.fn269 n else 0

theorem limUnder_eq_zero {y : RFiltration 𝔏} (hn : n ∈ T.L Unit) {β : ℝ} (h : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥) :
    P.limUnderInclOfStep y n β = 0 := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [limUnderInclOfStep, h₂, P.inclOf_top_eq, limUnder_eq2 hn, ite_eq_left h₁, sub_self]
  · rw [limUnderInclOfStep, h₂, P.inclOf_bot_eq_bot, limUnder_bot_sub_eq hn, ite_eq_right h₁.not_gt, sub_self]

private def sub4 (F : T.toSubUnitFintype.X) (n : T.Sub Unit) (ξ : ℝ≥0) (a : ℝ) : ℝ :=
  T.toSubUnitFintype.fn269 (n ⊓ T.powerOf (ξ * a) F.pt.1) - T.toSubUnitFintype.fn269 (T.o ⊓ T.powerOf (ξ * a) F.pt.1) -
    if a < 0 then T.toSubUnitFintype.fn269 n else 0

private theorem dist_pow_sub_dist_pow_div_mul (F H : T.toSubUnitFintype.X) {ξ : ℝ≥0} (hξ : 0 < ξ) :
    (dist PosPath.o F ^ 2 - dist H F ^ 2) / (2 * ξ) = ∫ a, sub4 F H.pt.1 ξ a := by
  have h6 : (0 : ℝ) < ξ := hξ
  have comp := Measure.integral_comp_mul_left (fun β => val (H.pt ⊓ ShiftLattice.shift β F.pt) -
    val ((PosPath.o : T.toSubUnitFintype.X).pt ⊓ ShiftLattice.shift β F.pt) -
      if 0 < β then val H.pt - val (PosPath.o : T.toSubUnitFintype.X).pt else 0) (-ξ)
  rw [← PosPath.dist_pow_sub_dist, inv_neg, abs_neg, abs_of_pos (inv_pos.2 h6), smul_eq_mul] at comp
  rw [dist_comm _ F, dist_comm _ F, ← div_div, div_eq_inv_mul, ← comp]
  refine integral_congr_ae (.of_forall fun a => ?_)
  have sign : 0 < -(ξ : ℝ) * a ↔ a < 0 := by
    rw [neg_mul, neg_pos]
    exact ⟨fun h => neg_of_mul_neg_right h h6.le, mul_neg_of_pos_of_neg h6⟩
  have base : val (PosPath.o : T.toSubUnitFintype.X).pt = 0 := ShiftLattice.field102
  have shift : T.powerOf (ξ * a) F.pt.1 = (ShiftLattice.shift (-ξ * a) F.pt).1 := by rw [shift_one_eq_powerOf, neg_mul, neg_neg]
  simp only [sub4, sign, base, sub_zero, shift, ← one_eq14]
  rfl

private theorem measurable_sub (F : T.toSubUnitFintype.X) (hn : n ∈ T.L Unit) (ξ : ℝ≥0) :
    Measurable (sub4 F n ξ) := by
  have anti : ∀ m ∈ T.L Unit, Antitone fun a : ℝ => T.toSubUnitFintype.fn269 (m ⊓ T.powerOf (ξ * a) F.pt.1) := fun m hm a b h =>
    le237 ((T.L Unit).inf_mem hm (powerOf_mem _ F.pt.2)) ((T.L Unit).inf_mem hm (powerOf_mem _ F.pt.2))
      (inf_le_inf_left m (powerOf_le_powerOf2 (mul_le_mul_of_nonneg_left h ξ.coe_nonneg) (T.fintypeLe _ F.pt.2)))
  exact ((anti n hn).measurable.sub (anti _ mem_unit6).measurable).sub
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private theorem aux488 (F H : T.toSubUnitFintype.X) (ξ : ℝ≥0) (a : ℝ) :
    |sub4 F H.pt.1 ξ a| ≤ 2 * dist H PosPath.o := by
  have h₁ := (ModularVal.abs_sub_abs_le3 _ _).trans ((ModularVal.spread_le_spread4 H.pt (PosPath.o : T.toSubUnitFintype.X).pt
    ⟨_, powerOf_mem (ξ * a) F.pt.2⟩).trans (PosPath.spread_le H PosPath.o))
  have h₂ := abs_one_sub_one H PosPath.o
  rw [rank_unit_eq_one, Real.sqrt_one, one_mul] at h₁
  rw [show T.toSubUnitFintype.fn269 (PosPath.o : T.toSubUnitFintype.X).pt.1 = 0 from T.toSubUnitFintype.eq_zero109 Unit, sub_zero] at h₂
  have h₃ : |if a < 0 then T.toSubUnitFintype.fn269 H.pt.1 else 0| ≤ dist H PosPath.o := by
    split_ifs
    exacts [h₂, by simp]
  rw [sub4, ← one_eq14, two_mul]
  exact (abs_sub _ _).trans (add_le_add h₁ h₃)

variable {y : RFiltration 𝔏} {F : T.toSubUnitFintype.X} {ξ : ℝ≥0} {φ : ℝ}

private theorem sub_eq_limUnder (hy : (range y.step).Finite) (h : P.RangeEqGtPowerOf (ξ • y).step F.pt.1) (hξ : 0 < ξ)
    (hn : n ∈ T.L Unit) (hφ : 0 ≤ φ) (hb : T.Bounded2 n φ) {a : ℝ} (e₁ : y.step (a - φ / ξ) = y.step a)
    (e₂ : y.step (a + φ / ξ) = y.step a) : sub4 F n ξ a = P.limUnderInclOfStep y n a := by
  have h6 : (ξ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hξ.ne'
  have hs := struct_step (range_smul_step_finite hy ξ)
  have step : ∀ c, (ξ • y).step (c - -(ξ * a)) = y.step (a + c / ξ) := fun c => by
    rw [smul_step_step hξ.ne']
    congr 1
    field_simp
    ring
  have := (h.powerOf hs (-(ξ * a))).sub_eq_limUnder_inclOf (hs.aux36 _) hn hφ hb (by rw [step, step, e₂, neg_div, ← sub_eq_add_neg, e₁])
  rw [neg_neg, step, e₂] at this
  rw [sub4, this, limUnderInclOfStep]

variable {γ : ℝ≥0 → T.toSubUnitFintype.X} {c : ℝ}

private theorem field_eq_integral_limUnder (hy : (range y.step).Finite) (h : ∀ ξ, P.RangeEqGtPowerOf (ξ • y).step (γ ξ).pt.1)
    (h₀ : γ 0 = PosPath.o) (H : T.toSubUnitFintype.X) (hφ : 0 ≤ φ) (hb : T.Bounded2 H.pt.1 φ) :
    field5 γ H = ∫ β, P.limUnderInclOfStep y H.pt.1 β := by
  obtain ⟨R, hR, low, high⟩ := (struct_step hy).and2
  have small : Tendsto (fun ξ : ℝ≥0 => φ / ξ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
  refine field_eq (Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun ξ => sub4 (γ ξ) H.pt.1 ξ) ((Icc (-(R + φ)) (R + φ)).indicator fun _ => 2 * dist H PosPath.o)
    (.of_forall fun ξ => (measurable_sub _ H.pt.2 ξ).aestronglyMeasurable) ?_
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc) ?_))
  · filter_upwards [eventually_gt_atTop 0] with ξ hξ
    rw [distZeroPow, h₀, dist_pow_sub_dist_pow_div_mul _ _ hξ]
  · filter_upwards [eventually_ge_atTop 1] with ξ hξ
    refine .of_forall fun a => ?_
    by_cases ha : a ∈ Icc (-(R + φ)) (R + φ)
    · rw [indicator_of_mem ha]
      exact aux488 _ _ _ _
    have h₁ : φ / ξ ≤ φ := div_le_self hφ hξ
    have h₂ : 0 ≤ φ / ξ := by positivity
    rw [indicator_of_notMem ha, norm_le_zero_iff]
    rcases not_and_or.1 ha with ha | ha <;> rw [not_le] at ha
    · rw [sub_eq_limUnder hy (h ξ) (one_pos.trans_le hξ) H.pt.2 hφ hb (by rw [low, low] <;> linarith)
        (by rw [low, low] <;> linarith), limUnder_eq_zero H.pt.2 (.inl ⟨by linarith, low a (by linarith)⟩)]
    · rw [sub_eq_limUnder hy (h ξ) (one_pos.trans_le hξ) H.pt.2 hφ hb (by rw [high, high] <;> linarith)
        (by rw [high, high] <;> linarith), limUnder_eq_zero H.pt.2 (.inr ⟨by linarith, high a (by linarith)⟩)]
  · filter_upwards [step_eq_step3 hy] with a ha
    have l₁ : Tendsto (fun ξ : ℝ≥0 => a - φ / ξ) atTop (𝓝 a) := by simpa using small.const_sub a
    have l₂ : Tendsto (fun ξ : ℝ≥0 => a + φ / ξ) atTop (𝓝 a) := by simpa using small.const_add a
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l₁.eventually ha, l₂.eventually ha, eventually_gt_atTop 0] with ξ e₁ e₂ hξ
    exact (sub_eq_limUnder hy (h ξ) hξ H.pt.2 hφ hb e₁ e₂).symm

theorem integrable_limUnder (hy : (range y.step).Finite) (hn : n ∈ T.L Unit) : Integrable (P.limUnderInclOfStep y n) := by
  have int := integrable_eq_gt_step hy (fun S => T.limUnderAtTopEqGtPow (P.inclOf S) n - val S * T.toSubUnitFintype.fn269 n)
    (by rw [P.inclOf_bot_eq_bot, limUnder_bot_sub_eq hn, ValLattice.val_bot, zero_mul, sub_self])
    (by rw [P.inclOf_top_eq, limUnder_eq2 hn, ← totalOf, P.totalOf_eq_one, one_mul, sub_self])
  refine (int.add ((struct_step hy).integrable5.mul_const (T.toSubUnitFintype.fn269 n))).congr (.of_forall fun β => ?_)
  simp only [Pi.add_apply, fn162, limUnderInclOfStep, P.totalOf_eq_one]
  split_ifs <;> ring

private theorem continuous_eq_gt_integral (hy : (range y.step).Finite) :
    Continuous fun H : T.toSubUnitFintype.X => ∫ β, P.limUnderInclOfStep y H.pt.1 β := by
  obtain ⟨R, hR, low, high⟩ := (struct_step hy).and2
  refine (LipschitzWith.of_dist_le' (K := 2 * R * 2) fun H H' => ?_).continuous
  rw [dist_eq_norm, ← integral_sub (integrable_limUnder hy H.pt.2) (integrable_limUnder hy H'.pt.2)]
  refine (norm_integral_le_of_norm_le (g := (Icc (-R) R).indicator fun _ => 2 * dist H H')
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (.of_forall fun β => ?_)).trans_eq ?_
  · by_cases hβ : β ∈ Icc (-R) R
    · have h₁ := abs_le.1 (aux295 (P.pure (y.step β)) H H')
      have h₂ := abs_le.1 (abs_one_sub_one H H')
      rw [indicator_of_mem hβ, limUnderInclOfStep, limUnderInclOfStep, Real.norm_eq_abs, abs_le]
      split_ifs <;> constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, dist_nonneg (x := H) (y := H')]
    · have off : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥ := by
        rcases not_and_or.1 hβ with h | h <;> rw [not_le] at h
        exacts [.inl ⟨by linarith, low β h.le⟩, .inr ⟨by linarith, high β h.le⟩]
      rw [indicator_of_notMem hβ, limUnder_eq_zero H.pt.2 off, limUnder_eq_zero H'.pt.2 off, sub_self, norm_zero]
  · rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring

theorem field_eq_integral_limUnder_one (hy : (range y.step).Finite) (h : ∀ ξ, P.RangeEqGtPowerOf (ξ • y).step (γ ξ).pt.1)
    (fn201 : DistEqMul γ c) (h₀ : γ 0 = PosPath.o) (H : T.toSubUnitFintype.X) : field5 γ H = ∫ β, P.limUnderInclOfStep y H.pt.1 β := by
  obtain ⟨tr, e, lim, -⟩ := eq506 H
  refine tendsto_nhds_unique ((fn201.continuous_field.tendsto H).comp lim)
    ((((continuous_eq_gt_integral hy).tendsto H).comp lim).congr fun φ => ?_)
  have hb := bounded2_7 (T := T) (Nat.cast_nonneg φ)
  refine (field_eq_integral_limUnder hy h h₀ (tr φ) (Nat.cast_nonneg φ) ?_).symm
  rw [e]
  exact ⟨le_sup_right, sup_le inf_le_right (hb.1.trans hb.2)⟩

end TotalOfEqOne
end Closed2
end CoreLib
