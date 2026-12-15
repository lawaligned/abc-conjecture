module

public import Arithmetic.CoreLib.ProjLine.ConstInnerFinEqInner

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

abbrev auxOneZeroOne_posTheorem (z : M.F) (θ : ℝ) : M.F := (z.aux30 θ).aux26 1 0 one_pos

theorem auxOne_step_eq_step_sub (z : M.F) (θ a : ℝ) : (auxOneZeroOne_posTheorem z θ).step a = z.step (⌈a⌉ - θ) := by simp

theorem integralIn_auxOne_aux (z : M.F) (θ : ℝ) (n : ℕ) : IntegralIn ((auxOneZeroOne_posTheorem z θ).aux11 n) n := by
  refine ⟨fun a => ?_, (RFiltration.aux323 _ n).low _ le_rfl, (RFiltration.aux323 _ n).high _ (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -n ↔ a ≤ -n := by exact_mod_cast Int.ceil_le (z := -n)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le (z := n)
  simp only [RFiltration.aux_step_eq_le, auxOne_step_eq_step_sub, NNReal.coe_natCast, low, high, Int.ceil_intCast]

theorem aux_step_le_aux {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (A : ℝ≥0) (a : ℝ) :
    (z.aux11 A).step a ≤ (z'.aux11 A).step a := by
  simp only [RFiltration.aux_step_eq_le]
  split_ifs
  exacts [le_rfl, h a, le_rfl]

theorem nrm_auxOne_aux_le (z : M.F) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    nrm ((auxOneZeroOne_posTheorem z θ).aux11 n) ≤ √M.totalOf + (nrm z + √M.totalOf) := by
  have clip := (RFiltration.lipschitzWith_one_aux (n : ℝ≥0)).dist_le_mul (auxOneZeroOne_posTheorem z θ) 0
  rw [(RFiltration.zero_rFiltration_zero.mono (NNReal.coe_nonneg _)).aux_eq4, NNReal.coe_one, one_mul] at clip
  have round := RFiltration.dist_aux_le_mul_sqrt_totalOf (θ := 0) one_pos (z.aux30 θ)
  rw [one_mul, dist_comm] at round
  have const : nrm ((0 : M.F).aux30 θ) ≤ √M.totalOf := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [RFiltration.zero_rFiltration_aux_eq]
    have := RFiltration.nrm_pow_le_pow (x := (RFiltration.const θ : M.F)) (R := 1)
      (RFiltration.const_rFiltration_step_eq_top (by linarith [hθ.1])) fun a ha => RFiltration.const_rFiltration_step_eq (hθ.2.trans_lt ha)
    rwa [one_pow, one_mul] at this
  exact clip.trans ((dist_triangle4 _ (z.aux30 θ) ((0 : M.F).aux30 θ) _).trans
    ((add_assoc _ _ _).trans_le (add_le_add round (add_le_add (RFiltration.dist_aux_eq_dist2 z 0 θ).le const))))

namespace SatIsSaturatedNamespace
variable (𝔟 : SatIsSaturatedNamespace M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem eqEq_eq_sub {z : M.F} {R : ℕ} (hz : IntegralIn z R) : 𝔟.eqEq3 g z = 𝔟.sub3 g z R := by
  rw [𝔟.eqEq_eq_integral_sub hg (aux110 hz), intervalIntegral.integral_congr_ae (g := fun _ => 𝔟.sub3 g z R)
    (.of_forall fun a ha => ?_)]
  · simp
  rw [Set.uIoc_of_le (by linarith)] at ha
  have step : ∀ i : ℕ, z.step (a - i) = z.step (R - i) := fun i => by
    rw [hz.1, Int.ceil_sub_natCast, show ⌈a⌉ = R from Int.ceil_eq_iff.2 (by exact_mod_cast ha)]
    norm_cast
  simp only [eqGtStep, step]
  rfl

theorem eqEq_le_eqEq2 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.eqEq3 g z ≤ 𝔟.eqEq3 g z' :=
  le_of_tendsto_of_tendsto' (𝔟.tendsto_eq_gt_innerFin hg z) (𝔟.tendsto_eq_gt_innerFin hg z') fun q =>
    div_le_div_of_nonneg_right (𝔟.innerFin_le_innerFin h q) q.cast_nonneg

theorem eqEq_zero_eq_zero : 𝔟.eqEq3 g 0 = 0 :=
  tendsto_nhds_unique (𝔟.tendsto_eq_gt_innerFin hg 0) (by simp [innerFin_zero_eq_zero])

theorem tendsto_eq_gt_eqEq_aux_eqEq (z : M.F) : Tendsto (fun n : ℕ => 𝔟.eqEq3 g (z.aux11 n)) atTop (𝓝 (𝔟.eqEq3 g z)) := by
  have lim := (RFiltration.tendsto_eq_gt_dist_aux_atTop_zero z).const_mul √𝔟.fn262
  rw [mul_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
  rw [dist_comm]
  exact 𝔟.abs_eqEq_sub_eqEq hg _ _

theorem eqEq_aux_eq_integral (z : M.F) (n : ℕ) :
    𝔟.eqEq3 g (z.aux11 n) = ∫ θ in (0 : ℝ)..1, 𝔟.eqEq3 g ((auxOneZeroOne_posTheorem z θ).aux11 n) := by
  have flip := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun a => 𝔟.eqGtStep g (2 * n) (z.aux11 n) a - n * 𝔟.fn262) n
  rw [sub_zero] at flip
  rw [𝔟.eqEq_eq_integral_sub hg (R := n) (RFiltration.aux323 z n), ← flip]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with θ h1 hθ
  rw [Set.uIoc_of_le zero_le_one] at hθ
  have lt : θ < 1 := hθ.2.lt_of_ne h1
  rw [𝔟.eqEq_eq_sub hg (integralIn_auxOne_aux z θ n), sub3, eqGtStep, dimOfEqBoxProd, boxProdFinMulEqGt]
  congr 4
  funext i
  have hi : ((i : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast i.2
  have i0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  simp only [RFiltration.aux_step_eq_le, auxOne_step_eq_step_sub, NNReal.coe_natCast]
  rw [ite_eq_right (by linarith), ite_eq_left (by linarith [hθ.1]), ite_eq_right (by linarith),
    ite_eq_left (by linarith), Int.ceil_sub_natCast, Int.ceil_natCast]
  congr 1
  push_cast
  ring

theorem eqEq_eq_integral_zero (z : M.F) : 𝔟.eqEq3 g z = ∫ θ in (0 : ℝ)..1, 𝔟.eqEq3 g (auxOneZeroOne_posTheorem z θ) := by
  refine tendsto_nhds_unique (𝔟.tendsto_eq_gt_eqEq_aux_eqEq hg z) ?_
  simp only [𝔟.eqEq_aux_eq_integral hg z]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => √𝔟.fn262 * (√M.totalOf + (nrm z + √M.totalOf))) (.of_forall fun n => ?_)
    (.of_forall fun n => .of_forall fun θ hθ => ?_) intervalIntegrable_const
    (.of_forall fun θ _ => 𝔟.tendsto_eq_gt_eqEq_aux_eqEq hg _)
  · refine (Monotone.measurable fun θ θ' h => 𝔟.eqEq_le_eqEq2 hg (aux_step_le_aux (fun a => ?_) _)).aestronglyMeasurable
    rw [auxOne_step_eq_step_sub, auxOne_step_eq_step_sub]
    exact z.anti (sub_le_sub_left h _)
  · rw [Set.uIoc_of_le zero_le_one] at hθ
    have := 𝔟.abs_eqEq_sub_eqEq hg ((auxOneZeroOne_posTheorem z θ).aux11 n) 0
    rw [𝔟.eqEq_zero_eq_zero hg, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (nrm_auxOne_aux_le z hθ n) (Real.sqrt_nonneg _))

theorem eqEq_eq_inner__indic {z : M.F} (h₀ : ∀ a ≤ 0, z.step a = ⊤) (h₁ : ∀ a > 1, z.step a = ⊥) :
    𝔟.eqEq3 g z = inner_ (RFiltration.indic (𝔟.eq20 (subZeroOne g))) z := by
  have hz : z.Eq5 (1 : ℕ) := ⟨fun a ha => h₀ a (by simp at ha; linarith), fun a ha => h₁ a (by simpa using ha)⟩
  rw [𝔟.eqEq_eq_integral_sub hg hz, RFiltration.inner__indic_eq_integral_step_sub_le, Nat.cast_one, sub_self,
    intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => ?_)
  · rw [eqGtStep, 𝔟.dimOf_add_one_eq hg (q := 1) (h₀ _ (by simpa using ha.2)), 𝔟.dimOf_one_eq_dimOf hg,
      ite_eq_right ha.1.not_ge]
    simp [FinSystem.eq_dimOf]
  · rcases le_or_gt a 0 with h | h
    · rw [h₀ a h, inf_top_eq, ite_eq_left h, sub_self]
    · rw [h₁ a (not_le.1 fun h' => ha ⟨h, h'⟩), inf_bot_eq, ite_eq_right h.not_ge, ValLattice.val_bot, sub_zero]

end SatIsSaturatedNamespace

theorem Struct21.innerFin_eq_sub (c : Struct21 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) (q : ℕ) :
    Integrable (fun a => (c.step a).inner_FinEqIndic g z q - if a ≤ 0 then z.average * q else 0) ∧
    inner_ (finEqGtAuxDef z q) (c.fn125 g hg q) - inner_ (finEqGtAuxDef (0 : M.F) q) (c.fn125 g hg q) =
      ∫ a, ((c.step a).inner_FinEqIndic g z q - if a ≤ 0 then z.average * q else 0) := by
  have mean : (finEqGtAuxDef z q).average - (finEqGtAuxDef (0 : M.F) q).average = z.average * q := by
    have := SatIsSaturatedNamespace.const_innerFin_eq_inner_ hg ⊤ z q
    rw [SatIsSaturatedNamespace.inner_FinEqIndic, SatIsSaturatedNamespace.const_eq_boxProd_eq_gt _ hg, boxProd_eq_gt_top, inner__eq_inner_, inner__eq_inner_ (finEqGtAuxDef 0 q)] at this
    simpa only [RFiltration.indic_top_eq_const, RFiltration.inner__const_eq_mul, one_mul] using this
  have e : ∀ a, ((c.step a).inner_FinEqIndic g z q - if a ≤ 0 then z.average * q else 0) =
      (inner_ (RFiltration.indic ((c.fn125 g hg q).step a)) (finEqGtAuxDef z q) - if a ≤ 0 then (finEqGtAuxDef z q).average else 0) -
      (inner_ (RFiltration.indic ((c.fn125 g hg q).step a)) (finEqGtAuxDef 0 q) - if a ≤ 0 then (finEqGtAuxDef (0 : M.F) q).average else 0) := by
    intro a
    rw [SatIsSaturatedNamespace.inner_FinEqIndic, inner__eq_inner_, inner__eq_inner_ (finEqGtAuxDef 0 q), ← mean]
    change _ = inner_ (RFiltration.indic ((c.step a).fn125 g q)) _ - _ - (inner_ (RFiltration.indic ((c.step a).fn125 g q)) _ - _)
    split_ifs <;> ring
  simp only [e]
  refine ⟨(RFiltration.integrable_eq_gt3 _ _).sub (RFiltration.integrable_eq_gt3 _ _), ?_⟩
  rw [integral_sub (RFiltration.integrable_eq_gt3 _ _) (RFiltration.integrable_eq_gt3 _ _), ← RFiltration.inner__eq_inner__indic_step_sub, ← RFiltration.inner__eq_inner__indic_step_sub,
    inner__eq_inner_, inner__eq_inner_ (finEqGtAuxDef 0 q)]

theorem Struct21.tendsto_eq_gt_integral_step_innerFin_sub (c : Struct21 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    Tendsto (fun q : ℕ => ∫ a, ((c.step a).inner_FinEqIndic g z q - if a ≤ 0 then z.average * q else 0) / q) atTop
      (𝓝 (c.eqEq3 g z)) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have e : c.eqEq3 g z = ∫ a, ((c.step a).eqEq3 g z - if a ≤ 0 then z.average else 0) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    simp only [le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]
  have div : ∀ q : ℕ, 0 < q → ∀ a, ((c.step a).inner_FinEqIndic g z q - if a ≤ 0 then z.average * q else 0) / q =
      (c.step a).inner_FinEqIndic g z q / q - if a ≤ 0 then z.average else 0 := fun q hq a => by
    rw [sub_div, ite_div, zero_div, mul_div_cancel_right₀ _ (by positivity)]
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence
    ((Set.Icc (min lo 0) (max hi 1)).indicator fun _ => √M.totalOf * nrm z + |z.average|)
    (.of_forall fun q => ((c.innerFin_eq_sub hg z q).1.div_const _).aestronglyMeasurable) ?_
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc) (.of_forall fun a => ?_)
  · filter_upwards [eventually_gt_atTop 0] with q hq
    refine .of_forall fun a => ?_
    by_cases ha : a ∈ Set.Icc (min lo 0) (max hi 1)
    · have subLe := (c.step a).aux182 hg z 0 q
      rw [SatIsSaturatedNamespace.innerFin_zero_eq_zero, zero_div, sub_zero] at subLe
      rw [div q hq, Set.indicator_of_mem ha]
      refine (abs_sub _ _).trans (add_le_add (subLe.trans ?_) (by split_ifs <;> simp))
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (c.step a).le_totalOf) dist_nonneg
    rw [Set.indicator_of_notMem ha, norm_le_zero_iff, div_eq_zero_iff]
    left
    rcases not_and_or.1 ha with h | h
    · rw [not_le, lt_min_iff] at h
      have top : c.step a = SatIsSaturatedNamespace.const ⊤ :=
        le_antisymm (fun e => le_top.trans (SatIsSaturatedNamespace.const_top_sub_unit e).ge) (hlo ▸ c.anti h.1.le)
      rw [top, SatIsSaturatedNamespace.const_innerFin_eq_inner_ hg, ite_eq_left h.2.le, RFiltration.indic_top_eq_const, RFiltration.inner__const_eq_mul, one_mul, sub_self]
    · rw [not_le, max_lt_iff] at h
      have bot : c.step a = SatIsSaturatedNamespace.const ⊥ := le_antisymm (hhi ▸ c.anti h.1.le) fun e => (SatIsSaturatedNamespace.const_bot_sub_unit e).le.trans bot_le
      rw [bot, SatIsSaturatedNamespace.const_innerFin_eq_inner_ hg, ite_eq_right (by linarith [h.2]), RFiltration.indic_bot_eq_zero, inner__zero_eq_zero4, zero_mul, sub_self]
  · refine (((c.step a).tendsto_eq_gt_innerFin hg z).sub_const _).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq using (div q hq a).symm

end ProjLine
end CoreLib
