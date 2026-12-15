module

public import Arithmetic.CoreLib.ModP.IntervalIntegrableEqGtStepVolume

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone RFiltration ModularVal

variable {L : Type*} [ValLattice L]

structure BotEqZero (D : L → ℝ≥0∞) : Prop where
  bot : D ⊥ = 0
  top : D ⊤ = 0
  sub : ∀ x y, D (x ⊔ y) + D (x ⊓ y) ≤ D x + D y
  eq73 : ∀ (x : ℕ → L) (y : L) (c : ℝ≥0∞), Tendsto (fun i => spread (x i) y) atTop (𝓝 0) → (∀ i, D (x i) ≤ c) → D y ≤ c

structure BotEqZeroTopEq (N : ℝ) (f : L → ℝ) : Prop where
  bot : f ⊥ = 0
  top : f ⊤ = 0
  sub : ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y
  subLe : ∀ x y, f x - f y ≤ N * spread x y

namespace BotEqZeroTopEq
variable {N : ℝ} {f : L → ℝ} {x y : RFiltration L} {R : ℝ}

private theorem antitone_eq_gt_step_add_mul_step (hf : BotEqZeroTopEq N f) (x : RFiltration L) : Antitone fun a => f (x.step a) + N * val (x.step a) := by
  intro a b hab
  have h := hf.subLe (x.step b) (x.step a)
  rw [spread_eq_sub (x.anti hab)] at h
  dsimp only
  linarith

private theorem antitone_eq_gt_step2 (x : RFiltration L) : Antitone fun a => val (x.step a) := fun _ _ h =>
  ModularVal.le79 (x.anti h)

theorem measurable_eq_gt_step2 (hf : BotEqZeroTopEq N f) (x : RFiltration L) : Measurable fun a => f (x.step a) := by
  simpa using (hf.antitone_eq_gt_step_add_mul_step x).measurable.fun_sub ((antitone_eq_gt_step2 x).measurable.const_mul N)

theorem intervalIntegrable_eq_gt_step3 (hf : BotEqZeroTopEq N f) (x : RFiltration L) (a b : ℝ) :
    IntervalIntegrable (fun c => f (x.step c)) volume a b := by
  simpa using (hf.antitone_eq_gt_step_add_mul_step x).intervalIntegrable.sub ((intervalIntegrable_eq_gt_step2 x a b).const_mul N)

theorem support_eq_gt_step_subset_ioc_sub (hf : BotEqZeroTopEq N f) (hx : StepSubEq x R) : (Function.support fun a => f (x.step a)) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp only [hx.aux479 h, hf.top]
  · simp only [hx.2 a h, hf.bot]

theorem integrable_eq_gt_step4 (hf : BotEqZeroTopEq N f) (hx : StepSubEq x R) : Integrable fun a => f (x.step a) :=
  (integrableOn_iff_integrable_of_support_subset (hf.support_eq_gt_step_subset_ioc_sub hx)).1 (hf.intervalIntegrable_eq_gt_step3 x (-R) R).1

private theorem integralIoi_eq_gt_sub (hf : BotEqZeroTopEq N f) (hx : StepSubEq x R) :
    integralIoiZeroStepAdd (fun S => -f S) x = -∫ a, f (x.step a) := by
  simp only [integralIoiZeroStepAdd, hf.top, neg_zero, sub_zero, integral_neg]
  rw [← neg_add, add_comm, intervalIntegral.integral_Iic_add_Ioi (hf.integrable_eq_gt_step4 hx).integrableOn
    (hf.integrable_eq_gt_step4 hx).integrableOn]

private theorem aux200 (hf : BotEqZeroTopEq N f) (hN : 0 ≤ N) (hm : totalOf L = 1) (hx : StepSubEq x R)
    (hy : StepSubEq y R) (h : ∀ a, x.step a ≤ y.step a) :
    |(∫ a, f (x.step a)) - ∫ a, f (y.step a)| ≤ N * dist y x := by
  have hR : -R ≤ R := by linarith [hx.zero_le29 hm]
  have hi := (intervalIntegrable_eq_gt_step2 y (-R) R).sub (intervalIntegrable_eq_gt_step2 x (-R) R)
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (hf.support_eq_gt_step_subset_ioc_sub hx),
    ← intervalIntegral.integral_eq_integral_of_support_subset (hf.support_eq_gt_step_subset_ioc_sub hy),
    ← intervalIntegral.integral_sub (hf.intervalIntegrable_eq_gt_step3 x _ _) (hf.intervalIntegrable_eq_gt_step3 y _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_sub_step_sub hm (hx.zero_le29 hm) hx hy) hN)
  rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hR (ae_of_all _ fun a _ => ?_) (hi.const_mul N)
  have h₁ := hf.subLe (x.step a) (y.step a)
  have h₂ := hf.subLe (y.step a) (x.step a)
  rw [spread_eq_spread2] at h₂
  rw [spread_eq_sub (h a)] at h₁ h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem integral_step_le_integral (hf : BotEqZeroTopEq N f) (hN : 0 ≤ N) (hm : totalOf L = 1) (hx : StepSubEq x R) (hy : StepSubEq y R) :
    ∫ a, f ((x ⊞₂ y).step a) ≤ (∫ a, f (x.step a)) + ∫ a, f (y.step a) := by
  have hR := hx.zero_le29 hm
  have key : ∀ δ > 0, ∫ a, f ((x ⊞₂ y).step a) ≤ (∫ a, f (x.step a)) + (∫ a, f (y.step a)) + 4 * N * δ := by
    intro δ hδ
    have hx' := hx.aux26 hδ
    have hy' := hy.aux26 hδ
    have fin := integralIoi_add_integralIoi_le (fun S => -f S) (by simp [hf.bot]) (fun a b => by linarith [hf.sub a b])
      (hx.range_aux_zero_step_finite hδ) (hy.range_aux_zero_step_finite hδ)
    rw [hf.integralIoi_eq_gt_sub hx', hf.integralIoi_eq_gt_sub hy', hf.integralIoi_eq_gt_sub (hx'.stepSub_mul hy')] at fin
    have natDegreeLe : dist x (x.aux26 δ 0 hδ) ≤ δ := by simpa [hm] using dist_aux_le_mul_sqrt_totalOf (θ := 0) hδ x
    have natDegreeLe2 : dist y (y.aux26 δ 0 hδ) ≤ δ := by simpa [hm] using dist_aux_le_mul_sqrt_totalOf (θ := 0) hδ y
    have x2 := (dist_dist2 x y _ _).trans (add_le_add natDegreeLe natDegreeLe2)
    have ex := hf.aux200 hN hm hx' (hx.fn51 (by linarith)) (aux_zero_step_le_step hδ x)
    have x3 := hf.aux200 hN hm hy' (hy.fn51 (by linarith)) (aux_zero_step_le_step hδ y)
    have mulSubEq := hf.aux200 hN hm (hx'.stepSub_mul hy') ((hx.stepSub_mul hy).fn51 (by linarith))
      (step_le_step7 (aux_zero_step_le_step hδ x) (aux_zero_step_le_step hδ y))
    linarith [(abs_le.1 ex).2, (abs_le.1 x3).2, (abs_le.1 mulSubEq).1, mul_le_mul_of_nonneg_left natDegreeLe hN,
      mul_le_mul_of_nonneg_left natDegreeLe2 hN, mul_le_mul_of_nonneg_left x2 hN]
  refine le_of_forall_pos_le_add fun ε hε => (key (ε / (4 * N + 1)) (by positivity)).trans ?_
  gcongr
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

end BotEqZeroTopEq

def iInfAddOfReal (D : L → ℝ≥0∞) (N : ℕ) (x : L) : ℝ≥0∞ := ⨅ y, D y + ENNReal.ofReal (N * spread x y)

theorem iInf_le2 (D : L → ℝ≥0∞) (N : ℕ) (x : L) : iInfAddOfReal D N x ≤ D x :=
  iInf_le_of_le x (by simp [spread_eq_zero])

theorem monotone_eq_gt_iInf (D : L → ℝ≥0∞) (x : L) : Monotone fun N => iInfAddOfReal D N x := fun _ _ h =>
  iInf_mono fun y => by gcongr; exact zero_le_spread x y

private theorem ofReal_mul_spread_add (N : ℕ) (x y x' y' : L) : ENNReal.ofReal (N * spread x y + N * spread x' y') =
    ENNReal.ofReal (N * spread x y) + ENNReal.ofReal (N * spread x' y') :=
  ENNReal.ofReal_add (mul_nonneg N.cast_nonneg (zero_le_spread _ _)) (mul_nonneg N.cast_nonneg (zero_le_spread _ _))

theorem iInf_le_iInf_add (D : L → ℝ≥0∞) (N : ℕ) (x x' : L) :
    iInfAddOfReal D N x ≤ iInfAddOfReal D N x' + ENNReal.ofReal (N * spread x x') := by
  rw [iInfAddOfReal, iInfAddOfReal, ENNReal.iInf_add]
  refine iInf_mono fun y => ?_
  rw [add_assoc, ← ofReal_mul_spread_add, ← mul_add, add_comm (spread x' y)]
  gcongr
  exact le_add18 x x' y

namespace BotEqZero
variable {D : L → ℝ≥0∞}

theorem iInf_ne (hD : BotEqZero D) (N : ℕ) (x : L) : iInfAddOfReal D N x ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [hD.bot, zero_add]; exact ENNReal.ofReal_ne_top)
    (iInf_le (fun y => D y + ENNReal.ofReal (N * spread x y)) ⊥)

private theorem iInf_add_iInf_le (hD : BotEqZero D) (N : ℕ) (x x' : L) :
    iInfAddOfReal D N (x ⊔ x') + iInfAddOfReal D N (x ⊓ x') ≤ iInfAddOfReal D N x + iInfAddOfReal D N x' := by
  refine ENNReal.le_iInf_add_iInf fun y y' => ?_
  refine (add_le_add (iInf_le _ (y ⊔ y')) (iInf_le _ (y ⊓ y'))).trans ?_
  rw [add_add_add_comm, add_add_add_comm (D y), ← ofReal_mul_spread_add, ← ofReal_mul_spread_add, ← mul_add, ← mul_add]
  exact add_le_add (hD.sub y y') (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (spread_add_spread_le_spread_add_spread x y x' y') N.cast_nonneg))

theorem botEq_eq_gt_iInf (hD : BotEqZero D) (N : ℕ) : BotEqZeroTopEq N fun x => (iInfAddOfReal D N x).toReal where
  bot := by rw [le_zero_iff.1 ((iInf_le2 D N ⊥).trans hD.bot.le), ENNReal.toReal_zero]
  top := by rw [le_zero_iff.1 ((iInf_le2 D N ⊤).trans hD.top.le), ENNReal.toReal_zero]
  sub x y := by
    rw [← ENNReal.toReal_add (hD.iInf_ne N _) (hD.iInf_ne N _),
      ← ENNReal.toReal_add (hD.iInf_ne N _) (hD.iInf_ne N _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD.iInf_ne N _, hD.iInf_ne N _⟩) (hD.iInf_add_iInf_le N x y)
  subLe x y := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD.iInf_ne N _, ENNReal.ofReal_ne_top⟩)
      (iInf_le_iInf_add D N x y)
    rw [ENNReal.toReal_add (hD.iInf_ne N _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg N.cast_nonneg (zero_le_spread _ _))] at h
    linarith

theorem iSup_iInf_eq (hD : BotEqZero D) (x : L) : ⨆ N, iInfAddOfReal D N x = D x := by
  refine le_antisymm (iSup_le fun N => iInf_le2 D N x) (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
  rcases eq_or_ne c ∞ with rfl | hc'
  · exact le_top
  choose y hy using fun N => iInf_lt_iff.1 ((le_iSup (fun N => iInfAddOfReal D N x) N).trans_lt hc)
  refine hD.eq73 y x c ?_ fun N => le_self_add.trans (hy N).le
  refine squeeze_zero' (Eventually.of_forall fun N => zero_le_spread _ _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat c.toReal)
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [le_div_iff₀ (Nat.cast_pos.2 hN), mul_comm, spread_eq_spread2]
  exact (ENNReal.ofReal_le_iff_le_toReal hc').1 (le_add_self.trans (hy N).le)

private theorem measurable_eq_gt_iInf (hD : BotEqZero D) (N : ℕ) (x : RFiltration L) :
    Measurable fun a => iInfAddOfReal D N (x.step a) := by
  simpa [ENNReal.ofReal_toReal (hD.iInf_ne N _)] using ((hD.botEq_eq_gt_iInf N).measurable_eq_gt_step2 x).ennreal_ofReal

theorem measurable_eq_gt_step2 (hD : BotEqZero D) (x : RFiltration L) : Measurable fun a => D (x.step a) := by
  simpa [hD.iSup_iInf_eq] using Measurable.iSup fun N => hD.measurable_eq_gt_iInf N x

private theorem integral_iInf_step_eq (hD : BotEqZero D) (N : ℕ) {x : RFiltration L} {R : ℝ} (hx : StepSubEq x R) :
    ∫⁻ a, iInfAddOfReal D N (x.step a) = ENNReal.ofReal (∫ a, (iInfAddOfReal D N (x.step a)).toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((hD.botEq_eq_gt_iInf N).integrable_eq_gt_step4 hx)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (hD.iInf_ne N _)]

theorem integral_step_le_integral_step_add_integral (hD : BotEqZero D) (hm : totalOf L = 1) {x y : RFiltration L} {R : ℝ} (hx : StepSubEq x R)
    (hy : StepSubEq y R) : ∫⁻ a, D ((x ⊞₂ y).step a) ≤ (∫⁻ a, D (x.step a)) + ∫⁻ a, D (y.step a) := by
  have sup : ∫⁻ a, D ((x ⊞₂ y).step a) = ⨆ N, ∫⁻ a, iInfAddOfReal D N ((x ⊞₂ y).step a) := by
    rw [← lintegral_iSup (fun N => hD.measurable_eq_gt_iInf N _) fun _ _ h a => monotone_eq_gt_iInf D _ h]
    simp only [hD.iSup_iInf_eq]
  rw [sup]
  refine iSup_le fun N => le_trans ?_
    (add_le_add (lintegral_mono fun a => iInf_le2 D N _) (lintegral_mono fun a => iInf_le2 D N _))
  rw [hD.integral_iInf_step_eq N hx, hD.integral_iInf_step_eq N hy, hD.integral_iInf_step_eq N (hx.stepSub_mul hy)]
  exact (ENNReal.ofReal_le_ofReal ((hD.botEq_eq_gt_iInf N).integral_step_le_integral N.cast_nonneg hm hx hy)).trans
    ENNReal.ofReal_add_le

end BotEqZero

end CoreLib.ModP
