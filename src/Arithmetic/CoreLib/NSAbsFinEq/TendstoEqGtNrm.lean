module

public import Arithmetic.CoreLib.NSAbsFinEq.SurjExistsFamFinPointOf
public import Arithmetic.CoreLib.NSAbsFinEq.TendstoFilterAtTop

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq

theorem fn3.IsValid.tendsto_eq_gt_log_div_filter_depth {R : UltrafilterFilterLeAtTopImp} {𝔭 : fn3} (h : 𝔭.IsValid R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := h.2.1.tendsto_eq_gt_log_eq.1

theorem fn3.IsValid.zero_lt_log2 {R : UltrafilterFilterLeAtTopImp} {𝔭 : fn3} (h : 𝔭.IsValid R) : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (𝔭.u i) :=
  h.1.mono fun _ hi => Real.log_pos (by exact_mod_cast hi)

namespace ImpImp5
variable {R : UltrafilterFilterLeAtTopImp} (S : ImpImp5 R)

theorem tendsto_eq_gt_lam_filter_atTop : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.tendstoLamAtTop).mono_left R.hU

theorem one_le_lam_and : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i ∧ 1 ≤ R.J i :=
  (S.tendsto_eq_gt_lam_filter_atTop.eventually_ge_atTop 1).and (R.tendsto_filter_atTop.eventually_ge_atTop 1)

theorem tendsto_eq_gt_div8 {𝔭 : fn3} (h : 𝔭.IsValid R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / (Real.log (𝔭.u i) * (S.lam i : ℝ) ^ 2)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (𝔭.depth R * b)) := by
  refine (h.tendsto_eq_gt_log_div_filter_depth.mul hf).congr' ?_
  filter_upwards [h.zero_lt_log2, S.one_le_lam_and] with i hu ⟨h₁, h₂⟩
  field_simp

theorem tendsto_eq_gt_div_lam_pow_mul {𝔭 : fn3} (h : 𝔭.IsValid R) (hd : 0 < 𝔭.depth R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * Real.log (𝔭.u i))) (R.U : Filter ℕ) (𝓝 (b / 𝔭.depth R)) := by
  refine (hf.div h.tendsto_eq_gt_log_div_filter_depth hd.ne').congr' ?_
  filter_upwards [h.zero_lt_log2, S.one_le_lam_and] with i hu ⟨h₁, h₂⟩
  simp only [Pi.div_apply]
  field_simp

variable {S}
theorem Struct41.tendsto_eq_gt_nrm {x : S.X} {y} (h : S.Struct41 y x.1) :
    Tendsto (fun i => MetricCone.nrm (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (nrm x)) := (Struct41.tendsto_eq_gt_nrm2 h).1

theorem Struct41.tendsto_eq_gt_dist_div_lam_filter {x z : S.X} {y y'} (h : S.Struct41 y x.1) (h' : S.Struct41 y' z.1) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := Struct41.tendsto_eq_gt_dist2 h h'

theorem struct_one_and_eq_and_integralIn_mul {a : ℝ≥0} {x : S.X} (hx : x ∈ S.fn189 a) {c : ℕ} (hc : a ≤ c) :
    ∃ y, S.Struct41 y x.1 ∧ S.ht y = S.D x ∧ ∀ i, ProjLine.IntegralIn (y i) (c * S.lam i) := by
  obtain ⟨y, hy, ht, int⟩ := S.struct_one_and_eq2 (a := c) (x := x) (Pred23.mono hx hc)
  refine ⟨y, hy, ht, fun i => ?_⟩
  have := int i
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast] at this

theorem aux_mem_mul (a : ℝ≥0) (x : S.X) : S.aux11 a x ∈ S.fn189 (2 * a) := S.eqGt_mem_pred_mul a x.1 x.2

namespace MetricSpaceConvexityMulAction.Struct52
variable {v : S.MetricSpaceConvexityMulAction} (h : v.Struct52)
include h

theorem field_zero_eq_zero (p : v.B) : v.field5 0 p = 0 := by
  simpa [MetricSpaceZeroMulAction.zero_smul'] using h.smulEq 0 0 p

theorem field_sub_field_le_dist_mul_dist (x y : S.X) (p q : v.B) :
    v.field5 x p - v.field5 y q ≤ dist x y * dist p (v.ν 0) + nrm y * dist p q := by
  have h₁ := h.sub8 x y p (v.ν 0)
  have h₂ := h.sub8 y 0 p q
  rw [h.eqZero, h.eqZero] at h₁
  rw [h.field_zero_eq_zero, h.field_zero_eq_zero] at h₂
  rw [nrm]
  linarith

theorem tendsto_eq_gt10 {α : Type*} {l : Filter α} {x : α → S.X} {p : α → v.B} {x₀ p₀} (hx : Tendsto x l (𝓝 x₀))
    (hp : Tendsto p l (𝓝 p₀)) : Tendsto (fun a => v.field5 (x a) (p a)) l (𝓝 (v.field5 x₀ p₀)) := by
  have natDegreeLe := tendsto_iff_dist_tendsto_zero.1 hx
  have dp := tendsto_iff_dist_tendsto_zero.1 hp
  have up := (natDegreeLe.mul (hp.dist (tendsto_const_nhds (x := v.ν 0)))).add (dp.const_mul (nrm x₀))
  have low := (natDegreeLe.mul_const (dist p₀ (v.ν 0))).add ((hx.dist (tendsto_const_nhds (x := 0))).mul dp)
  simp only [zero_mul, mul_zero, add_zero] at up low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using low.const_sub (v.field5 x₀ p₀))
    (by simpa using up.const_add (v.field5 x₀ p₀)) (fun a => ?_) fun a => ?_
  · have := h.field_sub_field_le_dist_mul_dist x₀ (x a) p₀ (p a)
    rw [dist_comm x₀, dist_comm p₀ (p a), nrm] at this
    linarith
  · linarith [h.field_sub_field_le_dist_mul_dist (x a) x₀ (p a) p₀]

theorem continuous10 : Continuous v.ν :=
  (LipschitzWith.mk_one h.distLeDist).continuous

theorem tendsto_eq_gt_field (ξ : ℝ≥0) (y z : S.X) :
    Tendsto (fun a => v.field5 (S.aux11 a y) (v.ν (ξ • S.aux11 a z))) atTop (𝓝 (v.field5 y (v.ν (ξ • z)))) :=
  h.tendsto_eq_gt10 (S.tendstoEqGtAtTop y) ((h.continuous10.tendsto _).comp
    ((MetricSpaceZeroMulAction.continuous_ge_zero_eq.tendsto (ξ, z)).comp (tendsto_const_nhds.prodMk_nhds (S.tendstoEqGtAtTop z))))
end MetricSpaceConvexityMulAction.Struct52
end ImpImp5

end CoreLib.NSAbsFinEq
