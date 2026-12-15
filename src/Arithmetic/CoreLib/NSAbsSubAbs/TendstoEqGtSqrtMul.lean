module

public import Arithmetic.CoreLib.NSAbsSubAbs.IntegrableEqGtSpread

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace CoreLib.NSAbsSubAbs
open ModularVal RFiltration
variable {L : Type*} [ValLattice L]

theorem integral_ofReal_le {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (lim : ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 (g a)))
    (field34 : ∀ᶠ n in atTop, ∫⁻ a, ENNReal.ofReal (f n a) ∂μ ≤ C) : ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ C :=
  calc ∫⁻ a, ENNReal.ofReal (g a) ∂μ = ∫⁻ a, liminf (fun n => ENNReal.ofReal (f n a)) atTop ∂μ :=
        lintegral_congr_ae (lim.mono fun _ ha => (ENNReal.tendsto_ofReal ha).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ a, ENNReal.ofReal (f n a) ∂μ) atTop := lintegral_liminf_le fun n => (hf n).ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' field34.frequently

theorem integral_ofReal_spread_step_le_ofReal_sqrt (x y : RFiltration L) :
    ∫⁻ a, ENNReal.ofReal (spread (x.step a) (y.step a)) ≤ ENNReal.ofReal (√(totalOf L) * sqrtMulIntegral x y) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_eq_gt_spread x y) (.of_forall fun a => zero_le_spread2 _ _)]
  exact ENNReal.ofReal_le_ofReal (spread_step_integral x y)

theorem summable_eq_gt_spread {x y : ℕ → RFiltration L} (h : Summable fun n => sqrtMulIntegral (x n) (y n)) :
    ∀ᵐ a, Summable fun n => spread ((x n).step a) ((y n).step a) := by
  have field91 : ∀ n, Measurable fun a => ENNReal.ofReal (spread ((x n).step a) ((y n).step a)) := fun n =>
    (measurable_eq_gt_spread _ _).ennreal_ofReal
  have fin : ∫⁻ a, ∑' n, ENNReal.ofReal (spread ((x n).step a) ((y n).step a)) ≠ ∞ := by
    rw [lintegral_tsum fun n => (field91 n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => integral_ofReal_spread_step_le_ofReal_sqrt (x n) (y n))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (Real.sqrt_nonneg _) (zero_le_sqrtMul _ _)) (h.mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum field91) fin] with a ha
  simpa only [ENNReal.toReal_ofReal (zero_le_spread2 _ _)] using ENNReal.summable_toReal ha.ne

theorem strictMono_and_tendsto_eq_gt_spread_step {x : ℕ → RFiltration L} {y : RFiltration L} (h : Tendsto (fun n => sqrtMulIntegral (x n) y) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ a, Tendsto (fun n => spread ((x (k n)).step a) (y.step a)) atTop (𝓝 0) := by
  obtain ⟨k, mono, hk⟩ := extraction_forall_of_eventually
    fun n : ℕ => h.eventually_lt_const (show (0 : ℝ) < (1 / 2) ^ n by positivity)
  have sum : Summable fun n => sqrtMulIntegral (x (k n)) y :=
    .of_nonneg_of_le (fun n => zero_le_sqrtMul _ _) (fun n => (hk n).le) summable_geometric_two
  exact ⟨k, mono, (summable_eq_gt_spread (y := fun _ => y) sum).mono fun a ha => ha.tendsto_atTop_zero⟩

theorem tendsto_eq_gt_spread4 {s : ℕ → L} (h : Summable fun n => spread (s n) (s (n + 1))) :
    ∃ b, Tendsto (fun n => spread (s n) b) atTop (𝓝 0) := by
  let := ModularVal.distEqSpread (L := L)
  have c3 : CauchySeq s := cauchySeq_of_summable_dist h
  exact aux363 s (Metric.cauchySeq_iff.1 c3)

theorem antitone_and_eq_iInf {u : ℕ → RFiltration L} (h : ∀ᵐ a, ∃ s, Tendsto (fun n => spread ((u n).step a) s) atTop (𝓝 0)) :
    ∃ y : ℝ → L, Antitone y ∧ (∀ a, y a = ⨅ b ∈ Iio a, y b) ∧
      ∀ᵐ a, Tendsto (fun n => spread ((u n).step a) (y a)) atTop (𝓝 0) := by
  let D := {a | ∃ s, Tendsto (fun n => spread ((u n).step a) s) atTop (𝓝 0)}
  choose! s hs using fun a (ha : a ∈ D) => ha
  let y : ℝ → L := fun a => ⨅ b ∈ D ∩ Iio a, s b
  have anti : Antitone y := fun a a' h => biInf_mono fun b hb => ⟨hb.1, lt_of_lt_of_le hb.2 h⟩
  have below : ∀ b ∈ D, ∀ a > b, y a ≤ s b := fun b hb a ha => iInf₂_le b ⟨hb, ha⟩
  have above : ∀ a ∈ D, s a ≤ y a := fun a ha => le_iInf₂ fun b hb =>
    le160 (hs a ha) (hs b hb.1) (.of_forall fun n => (u n).anti (le_of_lt hb.2))
  refine ⟨y, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (le_iInf₂ fun b hb => ?_), ?_⟩
  · obtain ⟨c, hc, hc'⟩ := exists_between (show b < a from hb.2)
    exact (iInf₂_le c hc').trans (below b hb.1 c hc)
  · have h6 : Antitone fun a => val (y a) := fun a b h => ModularVal.le79 (anti h)
    filter_upwards [h, h6.countable_not_continuousAt.ae_notMem volume] with a ha cont
    have lim : Tendsto (fun b => val (y b)) (𝓝[>] a) (𝓝 (val (y a))) :=
      (not_not.1 cont : ContinuousAt _ a).continuousWithinAt.tendsto
    have le : val (y a) ≤ val (s a) := le_of_tendsto lim <| by
      filter_upwards [self_mem_nhdsWithin] with b hb using ModularVal.le79 (below a ha b hb)
    exact eq179 (above a ha) le ▸ hs a ha

theorem integral_ioi_zero_lawOn (x : RFiltration L) : ∫⁻ t in Ioi (0:ℝ), x.lawOn {s | t ≤ |s|} * ENNReal.ofReal t ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.lawOn) := by
  rw [← lintegral_comp_eq_lintegral_meas_le_mul x.lawOn (f := fun s => |s|) (g := fun t => t)
    (.of_forall fun s => abs_nonneg s) (by fun_prop) (fun t _ => by simp)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => le_of_lt ht),
    ofReal_integral_eq_lintegral_ofReal (memLp_lawOn x).integrable_sq (.of_forall fun s => sq_nonneg s)]
  refine lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_
  rw [integral_id, sq_abs]
  nlinarith [sq_nonneg s]

theorem integral_ioi_zero_ofReal_mul_step_le (x : RFiltration L) : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * val (x.step t)) ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.lawOn) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) (integral_ioi_zero_lawOn x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), ← real_ici_eq_step, ofReal_measureReal, mul_comm]
  exact mul_le_mul_left (measure_mono fun s hs => le_trans hs (le_abs_self s)) _

theorem integral_ioi_zero_ofReal_mul_totalOf_sub (x : RFiltration L) : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * (totalOf L - val (x.step (-t)))) ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.lawOn) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) (integral_ioi_zero_lawOn x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), ← real_iio_eq_totalOf, ofReal_measureReal, mul_comm]
  exact mul_le_mul_left (measure_mono fun s hs => le_trans (lt_neg.1 hs).le (neg_le_abs s)) _

theorem tendsto_eq_gt4 {s : ℕ → L} {b : L} (h : Tendsto (fun n => spread (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => val (s n)) atTop (𝓝 (val b)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_sub_abs_le3 _ _) h)

theorem eq_zero13 {g : ℝ → ℝ} {c : ℝ} (int : IntegrableOn (fun t => t * g t) (Ioi 0)) (hc : 0 ≤ c)
    (h : ∀ t, c ≤ g t) : c = 0 := by
  have : IntegrableOn (fun _ : ℝ => c) (Ioi 1) :=
    (int.mono_set (Ioi_subset_Ioi zero_le_one)).mono' aestronglyMeasurable_const
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg hc]; nlinarith [h t, mem_Ioi.1 ht])
  simpa using (integrableOn_const_iff).1 this

theorem antiAntitone2 {u : ℕ → RFiltration L} {y : ℝ → L} {B : ℝ} (anti : Antitone y) (left : ∀ a, y a = ⨅ b ∈ Iio a, y b)
    (lim : ∀ᵐ a, Tendsto (fun n => spread ((u n).step a) (y a)) atTop (𝓝 0)) (field34 : ∀ n, ∫ s, s ^ 2 ∂(u n).lawOn ≤ B) :
    AntiAntitoneStep y := by
  have field91 : ∀ {y : ℝ → L}, Antitone y → Measurable fun a => val (y a) := fun anti =>
    Antitone.measurable fun a b h => ModularVal.le79 (anti h)
  have finite : ∀ {g : ℝ → ℝ}, Measurable g → (∀ t, 0 ≤ g t) →
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * g t) ≤ ENNReal.ofReal B → IntegrableOn (fun t => t * g t) (Ioi 0) :=
    fun mulLogMul g₀ le => ⟨(measurable_id'.mul mulLogMul).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg (le_of_lt ht) (g₀ t))).2
        (le.trans_lt ENNReal.ofReal_lt_top)⟩
  have pos : IntegrableOn (fun t => t * val (y t)) (Ioi 0) :=
    finite (field91 anti) (fun _ => ValLattice.zero_le28 _) <| integral_ofReal_le
      (fun n => measurable_id'.mul (field91 (u n).anti))
      (ae_restrict_of_ae (lim.mono fun t ht => (tendsto_eq_gt4 ht).const_mul t))
      (.of_forall fun n => (integral_ioi_zero_ofReal_mul_step_le (u n)).trans (ENNReal.ofReal_le_ofReal (field34 n)))
  have neg : IntegrableOn (fun t => t * (totalOf L - val (y (-t)))) (Ioi 0) :=
    finite (((field91 anti).comp measurable_neg).const_sub _) (fun _ => sub_nonneg.2 (ValLattice.le_totalOf2 _)) <|
      integral_ofReal_le (fun n => measurable_id'.mul (((field91 (u n).anti).comp measurable_neg).const_sub _))
        (ae_restrict_of_ae (((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae lim).mono
          fun t ht => ((tendsto_eq_gt4 ht).const_sub _).const_mul t))
        (.of_forall fun n => (integral_ioi_zero_ofReal_mul_totalOf_sub (u n)).trans (ENNReal.ofReal_le_ofReal (field34 n)))
  refine ⟨anti, left, ValLattice.eq_top6 (sub_nonpos.1 (le_of_eq ?_)), ValLattice.eq_bot6 (le_of_eq ?_), pos, ?_⟩
  · exact eq_zero13 neg (sub_nonneg.2 (ValLattice.le_totalOf2 _))
      fun t => sub_le_sub_left (ModularVal.le79 (le_iSup y _)) _
  · exact eq_zero13 pos (ValLattice.zero_le28 _) fun t => ModularVal.le79 (iInf_le y t)
  · rw [← neg_zero] at neg
    simpa using neg.comp_neg_Iio.neg

theorem integral_pow_lawOn_le (x y : RFiltration L) : ∫ s, s ^ 2 ∂x.lawOn ≤ 2 * sqrtMulIntegral x y ^ 2 + 2 * ∫ s, s ^ 2 ∂y.lawOn := by
  have i₁ := (memLp_eq_gt_one_sub_joint x y).integrable_sq.const_mul 2
  have i₂ := (memLp_eq_gt_joint x y).integrable_sq.const_mul 2
  rw [← joint_map_eq_lawOn2 x y, ← joint_map_eq_lawOn x y, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), sqrtMul_pow_eq_integral_one_sub_pow, ← integral_const_mul, ← integral_const_mul,
    ← integral_add i₁ i₂]
  refine integral_mono (memLp_eq_gt_one x y).integrable_sq (i₁.add i₂) fun p => ?_
  dsimp only
  nlinarith [sq_nonneg (p.1 - 2 * p.2)]

theorem add_le_add_integral (x y v : RFiltration L) (r : ℝ) :
    fn87 x y r + fn87 y x r ≤ fn87 x v r + fn87 v x r + ∫ a, spread (v.step a) (y.step a) := by
  have h₁ := add_le_add7 x v y r 0
  have h₂ := add_le_add7 y v x 0 r
  have h₃ := integral_add (integrable_eq_gt_rel2 v y 0) (integrable_eq_gt_rel2 y v 0)
  simp only [add_zero, zero_add, sub_zero, ← spread_eq_rel_add, fn87] at *
  linarith

theorem integral_ioi_zero_ofReal_add_eq_ofReal (x y : RFiltration L) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (fn87 x y r + fn87 y x r) = ENNReal.ofReal (sqrtMulIntegral x y ^ 2 / 2) := by
  have int : IntegrableOn (fun r => fn87 x y r + fn87 y x r) (Ioi 0) := (integrableOn_ioi_zero3 x y).add (integrableOn_ioi_zero3 y x)
  rw [← ofReal_integral_eq_lintegral_ofReal int (.of_forall fun r => add_nonneg (zero_le63 _ _ _) (zero_le63 _ _ _)),
    sqrtMul_pow_eq_mul, integral_add (integrableOn_ioi_zero3 x y) (integrableOn_ioi_zero3 y x), mul_div_cancel_left₀ _ two_ne_zero]

theorem sqrtMul_le {x y : RFiltration L} {v : ℕ → RFiltration L} {C : ℝ} (hC : 0 ≤ C)
    (lim : Tendsto (fun n => ∫ a, spread ((v n).step a) (y.step a)) atTop (𝓝 0))
    (field34 : ∀ᶠ n in atTop, sqrtMulIntegral x (v n) ≤ C) : sqrtMulIntegral x y ≤ C := by
  have conv : ∀ r, Tendsto (fun n => fn87 x (v n) r + fn87 (v n) x r) atTop (𝓝 (fn87 x y r + fn87 y x r)) := fun r => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    have h₁ := add_le_add_integral x y (v n) r
    have h₂ := add_le_add_integral x (v n) y r
    simp only [spread_eq_spread2 (y.step _)] at h₂
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have h6 := integral_ofReal_le (μ := volume.restrict (Ioi 0)) (C := ENNReal.ofReal (C ^ 2 / 2))
    (fun n => (antitone8 x (v n)).measurable.fun_add (antitone8 (v n) x).measurable) (.of_forall conv)
    (field34.mono fun n hn => by
      rw [integral_ioi_zero_ofReal_add_eq_ofReal]
      exact ENNReal.ofReal_le_ofReal (by gcongr; exact zero_le_sqrtMul _ _))
  rw [integral_ioi_zero_ofReal_add_eq_ofReal, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
  exact (abs_le_of_sq_le_sq' (by linarith) hC).2

theorem tendsto_eq_gt_spread6 (p : L) {s : ℕ → L} {b : L} (h : Tendsto (fun n => spread (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => spread p (s n)) atTop (𝓝 (spread p b)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h)
  have h₁ := le_add18 p (s n) b
  have h₂ := le_add18 p b (s n)
  rw [spread_eq_spread2 b] at h₂
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

theorem tendsto_eq_gt_sqrtMul (u : ℕ → RFiltration L) (h : ∀ N n m, N ≤ n → N ≤ m → sqrtMulIntegral (u n) (u m) < (1 / 2) ^ N) :
    ∃ y, Tendsto (fun n => sqrtMulIntegral (u n) y) atTop (𝓝 0) := by
  have sum : Summable fun n => sqrtMulIntegral (u n) (u (n + 1)) :=
    .of_nonneg_of_le (fun n => zero_le_sqrtMul _ _) (fun n => (h n _ _ le_rfl n.le_succ).le) summable_geometric_two
  obtain ⟨s, anti, left, lim⟩ := antitone_and_eq_iInf ((summable_eq_gt_spread sum).mono fun a => tendsto_eq_gt_spread4)
  have field34 : ∀ n, ∫ s, s ^ 2 ∂(u n).lawOn ≤ 2 * 1 ^ 2 + 2 * ∫ s, s ^ 2 ∂(u 0).lawOn := fun n => by
    refine (integral_pow_lawOn_le (u n) (u 0)).trans ?_
    gcongr
    exacts [zero_le_sqrtMul _ _, by simpa using (h 0 n 0 n.zero_le le_rfl).le]
  let y : RFiltration L := .ofData s (antiAntitone2 anti left lim field34)
  have imp2 : ∀ n, ∀ᶠ m in atTop, sqrtMulIntegral (u n) (u m) ≤ (1 / 2) ^ n := fun n =>
    (eventually_ge_atTop n).mono fun m hm => (h n n m le_rfl hm).le
  have geodPt : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := summable_geometric_two.tendsto_atTop_zero
  have one : ∀ n, ∫ a, spread ((u n).step a) (y.step a) ≤ √(totalOf L) * (1 / 2) ^ n := fun n => by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal (integrable_eq_gt_spread _ y) (.of_forall fun a => zero_le_spread2 _ _)]
    refine integral_ofReal_le (fun m => measurable_eq_gt_spread (u n) (u m)) (lim.mono fun a => tendsto_eq_gt_spread6 _)
      ((imp2 n).mono fun m hm => (integral_ofReal_spread_step_le_ofReal_sqrt _ _).trans (ENNReal.ofReal_le_ofReal (by gcongr)))
  have l1 : Tendsto (fun n => ∫ a, spread ((u n).step a) (y.step a)) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg fun a => zero_le_spread2 _ _) one (by simpa using geodPt.const_mul √(totalOf L))
  exact ⟨y, squeeze_zero (fun n => zero_le_sqrtMul _ _) (fun n => sqrtMul_le (by positivity) l1 (imp2 n)) geodPt⟩

end CoreLib.NSAbsSubAbs
