module

public import Arithmetic.CoreLib.ProjLine.EqSwapUnit
public import Arithmetic.CoreLib.RFiltration.StepLeStepAdd
public import Arithmetic.CoreLib.RFiltration.TendstoEqGtDistAuxAtTopZero

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity LatticeSystem LatticeSystem.Sub
namespace ProjLine.NSDimOfEq
variable {K : Type} [Field K] {M : FinSystem.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SatIsSaturatedNamespace M) (c : OppositePair M)

theorem struct_unit (y : M.F) : Struct39 c.z c.z' (c.eq54.unit2 y) := (c.opposite2.eq_pred_iff _).1 fun _ => c.pred_unit4 _

theorem pred_unit5 (y : M.F) : RFiltration.Pred64 c.z c.z' (c.eq54.unit2 y ⊞₂ c.z') :=
  (c.opposite2.eq_pred_iff _).2 (Struct39.box c.opposite2 (struct_unit c y) (struct50 (swap c).opposite2).symm)

theorem integralIn_unit2 {y : M.F} {S : ℕ} (hy : IntegralIn y S) : IntegralIn (c.eq54.unit2 y) S :=
  ⟨fun a => congrArg (c.eq50 Unit) (hy.1 a), (congrArg (c.eq50 Unit) hy.2.1).trans (c.top_eq_top2 _),
    (congrArg (c.eq50 Unit) hy.2.2).trans (c.bot_eq_bot3 _)⟩

private theorem dimOf_eq_le_dimOf_eq {U : M.Sub Unit} (hU : RFiltration.Pred37 c.z c.z' U) :
    FinSystem.dimOf (M := M) (fn108 𝔟 g c ⊓ U) ≤ FinSystem.dimOf (M := M) (𝔟.fn275 g c ⊓ U) := by
  rw [← (swap c).dimOf_eq_dimOf5, eq_swap_unit]
  refine FinSystem.dimOf_le_dimOf2 (le_inf ((swap c).monotone24 _ inf_le_left) ?_)
  exact ((swap c).monotone24 _ inf_le_right).trans ((swap c).unit_eq7 (pred_swap_iff_pred.2 hU)).le

variable {n : ℕ} {N L : ℤ}
include hg

private theorem dimOf_eqGt_sub_dimOf_eqGt_add_one (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    FinSystem.dimOf (eq19 𝔟 (eqGt4 c.z) g n N) - FinSystem.dimOf (eq19 𝔟 (eqGt4 c.z) g n (N + 1)) = 𝔟.fn262 := by
  rw [← dimOf_eq2 𝔟 hg c, ← lead_eqGt_eq 𝔟 hg h₀ h₁, dimOf_lead_eq_dimOf (le_window2 _ _), eq19, inf_assoc,
    inf_eq_right.2 (window_add_one_le (antitone_eqGt _) _ _), eq19]

private theorem dimOf_eqGt_sub_dimOf (h₀ : (c.R : ℤ) ≤ N) (D : ℕ) (h₁ : N + D + c.R ≤ n) :
    FinSystem.dimOf (eq19 𝔟 (eqGt4 c.z) g n N) - FinSystem.dimOf (eq19 𝔟 (eqGt4 c.z) g n (N + D)) = D * 𝔟.fn262 := by
  induction D with
  | zero => simp
  | succ D ih =>
    have := dimOf_eqGt_sub_dimOf_eqGt_add_one hg 𝔟 c (n := n) (N := N + D) (by omega) (by omega)
    rw [Nat.cast_succ, Nat.cast_succ, ← add_assoc]
    linarith [ih (by omega)]

private theorem dimOf_eq_eqGt_eqGt_sub_dimOf (y : M.F) (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    FinSystem.dimOf (M := M) (eq19 𝔟 (eqGt4 y) g n L ⊓ window (eqGt4 c.z) n N) -
        FinSystem.dimOf (M := M) (eq19 𝔟 (eqGt4 y) g n L ⊓ window (eqGt4 c.z) n (N + 1)) ≤
      FinSystem.dimOf (M := M) (𝔟.fn275 g c ⊓ eqGt4 (c.eq54.unit2 y ⊞₂ c.z') (L - N)) := by
  have fn256 := dimOf_lead_eq_dimOf (S := eq19 𝔟 (eqGt4 y) g n L ⊓ window (eqGt4 c.z) n N) inf_le_right
  rw [inf_assoc, inf_eq_right.2 (window_add_one_le (antitone_eqGt _) _ _)] at fn256
  rw [← fn256]
  refine (FinSystem.dimOf_le_dimOf2 (le_inf ?_ ?_)).trans (dimOf_eq_le_dimOf_eq 𝔟 c (pred_unit5 c y _))
  · exact (lead_le_lead (inf_le_inf_right _ inf_le_left)).trans (lead_eqGt_eq 𝔟 hg h₀ h₁).le
  · refine le229 fun w hw => ?_
    obtain ⟨x, hx, rfl⟩ := (mem_lead_oneComap_iff inf_le_right).1 hw
    refine Submodule.sum_mem _ fun i _ => ?_
    have box := RFiltration.step_le_step_add (c.eq54.unit2 y) c.z' ((L - i : ℤ) : ℝ) ((-(N - i) : ℤ) : ℝ)
    rw [show ((L - i : ℤ) : ℝ) + ((-(N - i) : ℤ) : ℝ) = (L - N : ℤ) by push_cast; ring] at box
    exact oneComap_le_oneComap box (mem_oneComap_iff_mem_oneComap_and_mem.2 ⟨prOf_mem_unit_oneComap (aux384.1 hx.1.2 i) (aux384.1 hx.2 i), prOf_mem_eqGt_sub c _ _⟩)

omit hg in
private theorem window_eqGt_le_window {y y' : M.F} {S S' : ℕ} (hy : IntegralIn y S) (hy' : IntegralIn y' S') {N' : ℤ}
    (h : N' + S + S' ≤ N) : window (eqGt4 y) n N ≤ window (eqGt4 y') n N' := window_le_window3 fun i => by
  rcases lt_or_ge (S : ℤ) (N - i) with hi | hi
  · rw [eqGt_eq_bot2 hy hi]; exact bot_le
  · rw [eqGt_eq_top hy' (by omega)]; exact le_top

theorem eqEq_sub_eqEq_le {y : M.F} {S : ℕ} (hy : IntegralIn y S) :
    𝔟.eqEq3 g y - 𝔟.eqEq3 g c.z ≤ inner_ (RFiltration.indic (𝔟.fn275 g c)) (c.eq54.unit2 y ⊞₂ c.z') := by
  obtain ⟨D, hD⟩ : ∃ D, D = S + c.R := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = D + c.R + 1 := ⟨_, rfl⟩
  let F : ℕ → ℝ := fun i => FinSystem.dimOf (M := M) (eq19 𝔟 (eqGt4 y) g (2 * L) L ⊓ window (eqGt4 c.z) (2 * L) (L - D + i))
  have first : F 0 = FinSystem.dimOf (eq19 𝔟 (eqGt4 y) g (2 * L) L) :=
    congrArg FinSystem.dimOf (inf_eq_left.2 ((le_window2 _ _).trans (window_eqGt_le_window hy c.int (by omega))))
  have last : F (2 * D) = FinSystem.dimOf (eq19 𝔟 (eqGt4 c.z) g (2 * L) (L + D)) := by
    simp only [F, show (L : ℤ) - D + (2 * D : ℕ) = L + D by omega, eq19]
    rw [inf_assoc, inf_eq_right.2 (window_eqGt_le_window c.int hy (by omega))]
  have botLe_pow_eqGt_eqEq : F 0 - F (2 * D) ≤ ∑ i ∈ Finset.range (2 * D),
      FinSystem.dimOf (M := M) (𝔟.fn275 g c ⊓ (c.eq54.unit2 y ⊞₂ c.z').step (D - i)) := by
    rw [← Finset.sum_range_sub']
    refine Finset.sum_le_sum fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [step_eq_eqGt _ (m := L - (L - D + i)) (by push_cast; ring)]
    simp only [F, Nat.cast_succ, ← add_assoc]
    exact dimOf_eq_eqGt_eqGt_sub_dimOf hg 𝔟 c y (by omega) (by omega)
  have steps := dimOf_eqGt_sub_dimOf hg 𝔟 c (n := 2 * L) (N := L) (by omega) D (by omega)
  have total := IntegralIn.inner__indic_eq2 (hD ▸ (integralIn_unit2 c hy).box c.integralIn2) (𝔟.fn275 g c)
  rw [dimOf_eq4 hg] at total
  rw [𝔟.eqEq_eq_sub2 hg (hy.mono (R' := L) (by omega)), 𝔟.eqEq_eq_sub2 hg (c.int.mono (R' := L) (by omega)),
    SatIsSaturatedNamespace.sub3, SatIsSaturatedNamespace.sub3, boxProd_eq_window_eqGt, boxProd_eq_window_eqGt]
  simp only [eq19] at first last steps
  linarith

open MeasureTheory Filter Topology

private theorem eqEq_sub_eqEq_le_sqrt_mul_dist (y y' : M.F) : 𝔟.eqEq3 g y - 𝔟.eqEq3 g y' ≤ √𝔟.fn262 * dist y y' := by
  have hr : 0 ≤ 𝔟.fn262 := dimOf_eq2 𝔟 hg ⟨0, 0, 0, zero_eq 0, IntegralIn.trivObj⟩ ▸ FinSystem.zero_le_dimOf _
  refine le_of_tendsto ((𝔟.tendsto_eq_gt14 hg y).sub (𝔟.tendsto_eq_gt14 hg y')) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have e : nrm (RFiltration.indic (𝔟.fn125 g q)) * dist (finEqGtAuxDef y q) (finEqGtAuxDef y' q) = √𝔟.fn262 * dist y y' * q := by
    refine (sq_eq_sq₀ (mul_nonneg (zero_le_nrm _) dist_nonneg) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, mul_pow, RFiltration.nrm_indic_pow_eq, FinSystem.eq_dimOf, 𝔟.dimOf_eq_mul hg, dist_finEq_pow_eq, Real.sq_sqrt hr]
    ring
  rw [← sub_div, sub_sub_sub_cancel_right, div_le_iff₀ (Nat.cast_pos.2 hq), ← e, inner__eq_inner_, inner__eq_inner_ (finEqGtAuxDef y' q)]
  exact inner__sub_inner__le_nrm_mul_dist _ _ _

private theorem continuous_eqEq : Continuous (𝔟.eqEq3 g) :=
  (LipschitzWith.of_le_add_mul' √𝔟.fn262 fun y y' => sub_le_iff_le_add'.1 (eqEq_sub_eqEq_le_sqrt_mul_dist hg 𝔟 y y')).continuous

private theorem intervalIntegrable_eq_gt_eqEq (x : M.F) :
    IntervalIntegrable (fun θ : ℝ => 𝔟.eqEq3 g ((x.aux30 θ).aux26 1 0 one_pos)) volume 0 1 :=
  Monotone.intervalIntegrable fun _ _ h => 𝔟.eqEq_le_eqEq5 hg fun _ => x.anti (sub_le_sub_left h _)

omit hg in
private theorem integralIn_aux_one_zero (y : M.F) (A : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IntegralIn (((y.aux11 A).aux30 θ).aux26 1 0 one_pos) (A + 1) := by
  have step : ∀ m : ℤ, (((y.aux11 A).aux30 θ).aux26 1 0 one_pos).step m = (y.aux11 A).step (m - θ) := by simp
  refine ⟨fun a => by simp, ?_, ?_⟩
  · rw [show -((A + 1 : ℕ) : ℝ) = (-(A + 1) : ℤ) by simp, step, RFiltration.aux_step_eq_le, ite_eq_left]
    push_cast
    linarith [hθ.1]
  · rw [show ((A + 1 : ℕ) : ℝ) + 1 = (A + 2 : ℤ) by push_cast; ring, step, RFiltration.aux_step_eq_le, ite_eq_right,
      ite_eq_right] <;> push_cast <;> linarith [hθ.2, (Nat.cast_nonneg A : (0 : ℝ) ≤ A)]

private theorem inner__indic_unit_eq (y : M.F) : inner_ (RFiltration.indic (𝔟.fn275 g c)) (c.eq54.unit2 y ⊞₂ c.z') =
    (SatIsSaturatedNamespace.const (𝔟.fn275 g c)).eqEq3 g (c.eq54.unit2 y) + inner_ (RFiltration.indic (𝔟.fn275 g c)) c.z' := by
  rw [SatIsSaturatedNamespace.const_eqEq_eq_inner_ hg]
  exact Struct39.inner__add_inner__inner_ (swap c).opposite2 (struct_unit c y).symm (Struct39.symm (pred89 𝔟 g c))

private theorem eqEq_aux_sub_eqEq (y : M.F) (A : ℕ) :
    𝔟.eqEq3 g (y.aux11 A) - 𝔟.eqEq3 g c.z ≤ inner_ (RFiltration.indic (𝔟.fn275 g c)) (c.eq54.unit2 (y.aux11 A) ⊞₂ c.z') := by
  have int := intervalIntegrable_eq_gt_eqEq hg (SatIsSaturatedNamespace.const (𝔟.fn275 g c)) (c.eq54.unit2 (y.aux11 A))
  have mean := intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_eq_gt_eqEq hg 𝔟 (y.aux11 A))
    (int.add (intervalIntegrable_const (c := inner_ (RFiltration.indic (𝔟.fn275 g c)) c.z' + 𝔟.eqEq3 g c.z))) fun θ hθ => by
      have := eqEq_sub_eqEq_le hg 𝔟 c (integralIn_aux_one_zero y A hθ)
      rw [inner__indic_unit_eq hg, sub_le_iff_le_add, add_assoc] at this
      exact this
  rw [intervalIntegral.integral_add int intervalIntegrable_const, ← SatIsSaturatedNamespace.eqEq_eq_integral_zero_one_eqEq_aux hg,
    ← SatIsSaturatedNamespace.eqEq_eq_integral_zero_one_eqEq_aux hg, intervalIntegral.integral_const, sub_zero, one_smul] at mean
  rw [inner__indic_unit_eq hg]
  linarith

theorem eqEq_sub_eqEq_le_inner_ (y : M.F) :
    𝔟.eqEq3 g y - 𝔟.eqEq3 g c.z ≤ inner_ (RFiltration.indic (𝔟.fn275 g c)) (c.eq54.unit2 y ⊞₂ c.z') := by
  have lim : Tendsto (fun A : ℕ => y.aux11 A) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_comm y] using RFiltration.tendsto_eq_gt_dist_aux_atTop_zero y)
  have eq53 : Continuous c.eq54.unit2 :=
    (RFiltration.lipschitzWith_one_pushforward _ (c.eq54.dimOfEqDimOf Unit) (c.eq54.top_eq Unit)).continuous
  have right : Continuous fun y => inner_ (RFiltration.indic (𝔟.fn275 g c)) (c.eq54.unit2 y ⊞₂ c.z') :=
    continuous_eq_gt_inner__one.comp (continuous_const.prodMk (continuous_eq_gt_one.comp (eq53.prodMk continuous_const)))
  exact le_of_tendsto_of_tendsto' ((((continuous_eqEq hg 𝔟).tendsto y).comp lim).sub_const _)
    ((right.tendsto y).comp lim) (eqEq_aux_sub_eqEq hg 𝔟 c y)

end ProjLine.NSDimOfEq
end CoreLib
