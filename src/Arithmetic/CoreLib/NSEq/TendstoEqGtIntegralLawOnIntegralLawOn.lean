module

public import Arithmetic.CoreLib.NSEq.ClsEqGt
public import Arithmetic.CoreLib.RFiltration.IntegrableEqGtStepSubLtZero

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.NSEq18
universe u
open MetricCone RFiltration

section One
variable {L : Type*} [ValLattice L]

theorem integral_lawOn_eq_integral (x : RFiltration L) {f : ℝ → ℝ} (hf : Continuous f) : ∫ a, f a ∂x.lawOn = ∫ p, f p.1 ∂joint x x := by
  rw [← joint_map_eq_lawOn2 x x, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

theorem struct8 : Struct34 id := ⟨monotone_id, 1, fun a => by simp⟩

theorem eq_gt_mul (t : ℝ≥0) : Struct34 fun a => t * a :=
  ⟨monotone_id.const_mul t.coe_nonneg, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by linarith) t.coe_nonneg⟩

theorem struct_eq_gt_max_sub_min (A : ℝ≥0) : Struct34 fun a => max (-A) (min A a) :=
  ⟨monotone_const.max (monotone_const.min monotone_id), A, fun a => by
    have h : |max (-(A : ℝ)) (min A a)| ≤ A :=
      abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self A.coe_nonneg) (min_le_left _ _)⟩
    nlinarith [mul_nonneg A.coe_nonneg (abs_nonneg a)]⟩

theorem dist_comp_pow_eq {φ : ℝ → ℝ} (h : Struct34 φ) (x y : RFiltration L) :
    dist (comp φ h x) y ^ 2 = ∫ p, (φ p.1 - p.2) ^ 2 ∂joint x y := by
  have hm := h.mono.measurable
  conv_lhs => rw [← comp_eq3 struct8 y]
  rw [dist_pow_eq_integral_pow, joint_comp_eq_joint_map_eq_gt, integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem dist_aux_le_abs_sub_abs_mul (x : RFiltration L) (c d : ℝ) : dist (x.aux30 c) (x.aux30 d) ≤ |c - d| * √(totalOf L) :=
  dist_le_mul_sqrt_totalOf (abs_nonneg _) (fun a => x.anti (by linarith [le_abs_self (c - d)]))
    fun a => x.anti (by linarith [neg_abs_le (c - d)])

theorem nrm_pow_eq_inner_ (x y : RFiltration L) : nrm (x ⊞₂ y) ^ 2 = inner_ (x ⊞₂ y) x + inner_ (x ⊞₂ y) y := by
  have h₁ := dist_eq_nrm2 x y
  have h₂ := dist_eq_nrm2 y x
  rw [eq70 y x] at h₂
  rw [inner_, inner_, dist_comm _ x, dist_comm _ y, h₁, h₂]
  ring
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, ValLattice (L i)] {N : Type u} [ValLattice N]
  {U : ValLattice.Struct29 𝒰 L N} {x y : ∀ i, RFiltration (L i)} {z w : RFiltration N}

namespace Eq12

theorem tendsto_eq_gt_integral_lawOn_integral_lawOn (hx : Eq12 U x z) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ a, |f a| ≤ C * (1 + a ^ 2)) :
    Tendsto (fun i => ∫ a, f a ∂(x i).lawOn) 𝒰 (𝓝 (∫ a, f a ∂z.lawOn)) := by
  have h6 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  simp only [integral_lawOn_eq_integral _ hf]
  exact hx.tendsto_eq_gt_integral_joint_integral_joint hx (hf.comp continuous_fst) (C := C) fun p =>
    (hC p.1).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) h6)

theorem tendsto_eq_gt_inner__inner_ (hx : Eq12 U x z) (hy : Eq12 U y w) : Tendsto (fun i => inner_ (x i) (y i)) 𝒰 (𝓝 (inner_ z w)) := by
  simp only [inner__eq]
  refine hx.tendsto_eq_gt_integral_joint_integral_joint hy (by fun_prop) (C := 1) fun p => abs_le.2 ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (p.1 + p.2), sq_nonneg p.1, sq_nonneg p.2]
  · nlinarith [sq_nonneg (p.1 - p.2), sq_nonneg p.1, sq_nonneg p.2]

theorem tendsto_eq_gt_nrm2 (hx : Eq12 U x z) : Tendsto (fun i => nrm (x i)) 𝒰 (𝓝 (nrm z)) := by
  simpa only [inner__eq_nrm_pow2, Real.sqrt_sq (zero_le_nrm _)] using (hx.tendsto_eq_gt_inner__inner_ hx).sqrt

theorem tendsto_eq_gt_dist2 (hx : Eq12 U x z) (hy : Eq12 U y w) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist z w)) := by
  simpa only [inner__eq_nrm_pow2, ← dist_pow_eq_pow_add, Real.sqrt_sq dist_nonneg] using
    (((hx.tendsto_eq_gt_inner__inner_ hx).add (hy.tendsto_eq_gt_inner__inner_ hy)).sub ((hx.tendsto_eq_gt_inner__inner_ hy).const_mul 2)).sqrt

theorem tendsto_eq_gt_average2 (hx : Eq12 U x z) : Tendsto (fun i => (x i).average) 𝒰 (𝓝 z.average) :=
  hx.tendsto_eq_gt_integral_lawOn_integral_lawOn continuous_id' (C := 1) fun a => by
    rw [← sq_abs a]; nlinarith [sq_nonneg (|a| - 1)]

theorem congr (hx : Eq12 U x z) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : Eq12 U y z :=
  ⟨hx.gtZero.congr h, fun a => (hx.step a).trans <| iInf_congr fun b => iInf_congr fun _ =>
    U.eq405 (h.mono fun i hi => by rw [hi])⟩

theorem aux282 (hx : GtZeroExistsZero 𝒰 x) (h : ∀ a, clsEqGt U x a = z.step a) : Eq12 U x z :=
  ⟨hx, fun a => by simp only [iInfMemIio, h, ← z.left]⟩

theorem aux361 (hx : Eq12 U x z) (h : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0)) : Eq12 U y z := by
  obtain ⟨w, hy⟩ := aux422 U (x := y) <| GtZeroExistsZero.aux474 fun ε hε =>
    ⟨x, hx.gtZero, (h.eventually (ge_mem_nhds hε)).mono fun i hi => dist_comm (x i) _ ▸ hi⟩
  rwa [dist_eq_zero.1 (tendsto_nhds_unique (hx.tendsto_eq_gt_dist2 hy) h)]

theorem indic (U : ValLattice.Struct29 𝒰 L N) (S : ∀ i, L i) : Eq12 U (fun i => indic (S i)) (indic (U.cls S)) := by
  refine aux282 (GtZeroExistsZero.aux406 (R := 1) (.of_forall fun i => ⟨fun a ha => indic_step_eq_top _ (by linarith),
    fun a ha => indic_step_eq_bot _ ha⟩)) fun a => ?_
  simp only [clsEqGt, indic_step_eq_le]
  split_ifs
  exacts [U.top_eq_top, rfl, U.eq_bot_eq_bot]

theorem const (U : ValLattice.Struct29 𝒰 L N) (c : ℝ) : Eq12 U (fun _ => const c) (const c) := by
  refine aux282 (GtZeroExistsZero.aux406 (R := |c|) (.of_forall fun i =>
    ⟨fun a ha => const_rFiltration_step_eq_top (ha.trans (neg_abs_le c)),
      fun a ha => const_rFiltration_step_eq ((le_abs_self c).trans_lt ha)⟩)) fun a => ?_
  simp only [clsEqGt, const_rFiltration_step_eq_le_top_bot]
  split_ifs
  exacts [U.top_eq_top, U.eq_bot_eq_bot]

theorem box (hx : Eq12 U x z) (hy : Eq12 U y w) : Eq12 U (fun i => x i ⊞₂ y i) (z ⊞₂ w) := by
  obtain ⟨v, fn94⟩ := aux422 U (hx.gtZero.box hy.gtZero)
  have norm : nrm v ^ 2 = nrm (z ⊞₂ w) ^ 2 := by
    refine tendsto_nhds_unique (fn94.tendsto_eq_gt_nrm2.pow 2) ?_
    simp only [nrm_pow_eq_nrm_pow_add_nrm]
    exact ((hx.tendsto_eq_gt_nrm2.pow 2).add (hy.tendsto_eq_gt_nrm2.pow 2)).add ((hx.tendsto_eq_gt_inner__inner_ hy).const_mul 2)
  have prod : nrm v ^ 2 = inner_ v z + inner_ v w := by
    refine tendsto_nhds_unique (fn94.tendsto_eq_gt_nrm2.pow 2) ?_
    simp only [nrm_pow_eq_inner_]
    exact (fn94.tendsto_eq_gt_inner__inner_ hx).add (fn94.tendsto_eq_gt_inner__inner_ hy)
  rwa [← eq298 ((sq_le_sq₀ (zero_le_nrm _) (zero_le_nrm _)).1 norm.le) (norm.symm.trans prod).le]

theorem comp (hx : Eq12 U x z) {φ : ℝ → ℝ} (h : Struct34 φ) (hc : Continuous φ) :
    Eq12 U (fun i => (x i).comp φ h) (z.comp φ h) := by
  obtain ⟨v, fn94⟩ := aux422 U (hx.gtZero.comp h)
  obtain ⟨C, hC⟩ := h.field116
  have lim := hx.tendsto_eq_gt_integral_joint_integral_joint fn94 (f := fun p => (φ p.1 - p.2) ^ 2) (by fun_prop) (C := 4 * C ^ 2 + 2) fun p => by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hC p.1) 2
    have h₂ : (1 + |p.1|) ^ 2 ≤ 2 * (1 + p.1 ^ 2) := by rw [← sq_abs p.1]; nlinarith [sq_nonneg (|p.1| - 1)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg C)
    rw [sq_abs, mul_pow] at h₁
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (φ p.1 + p.2), sq_nonneg p.1, mul_nonneg (sq_nonneg C) (sq_nonneg p.2)]
  simp only [← dist_comp_pow_eq h, dist_self] at lim
  rwa [dist_eq_zero.1 ((sq_eq_sq₀ dist_nonneg le_rfl).1 (tendsto_nhds_unique lim tendsto_const_nhds))]

theorem aux11 (hx : Eq12 U x z) (A : ℝ≥0) : Eq12 U (fun i => (x i).aux11 A) (z.aux11 A) := by
  simpa only [aux_eq_comp2 A (struct_eq_gt_max_sub_min A)] using hx.comp (struct_eq_gt_max_sub_min A) (by fun_prop)

theorem smul (hx : Eq12 U x z) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    Eq12 U (fun i => t i • x i) (τ • z) := by
  have fixed : Eq12 U (fun i => τ • x i) (τ • z) := by
    simpa only [smul_eq_comp τ (eq_gt_mul τ)] using hx.comp (eq_gt_mul τ) (by fun_prop)
  refine fixed.aux361 ?_
  simpa only [MetricCone.geZeroDist, sub_self, abs_zero, zero_mul, nrm] using
    ((NNReal.tendsto_coe.2 ht).const_sub (τ : ℝ)).abs.mul hx.tendsto_eq_gt_nrm2

theorem aux30 (hx : Eq12 U x z) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    Eq12 U (fun i => (x i).aux30 (c i)) (z.aux30 γ) := by
  have fixed : Eq12 U (fun i => (x i).aux30 γ) (z.aux30 γ) := by
    simpa only [const_eq_aux] using hx.box (const U γ)
  refine fixed.aux361 (squeeze_zero (fun _ => dist_nonneg) (fun i => dist_aux_le_abs_sub_abs_mul _ _ _) ?_)
  simpa only [sub_self, abs_zero, zero_mul] using (hc.const_sub γ).abs.mul U.tendsto_eq_gt_totalOf.sqrt

theorem pushforward {L' : I → Type u} [∀ i, ValLattice (L' i)] {N' : Type u} [ValLattice N'] (U' : ValLattice.Struct29 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (fn94 : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : Eq12 U x z) : Eq12 U' (fun i => pushforward (f i) (fn94 i) (ht i) (x i)) (pushforward F hV hT z) := by
  refine ⟨hx.gtZero.aux461 (.of_forall fun i => pushforward_lawOn_eq_lawOn _ _ _ _), fun a => ?_⟩
  have dir : Directed (· ≥ ·) fun b : Iio a => clsEqGt U x b :=
    Antitone.directed_ge fun _ _ h => antitone_clsEq U x h
  rw [pushforward_step_eq_step, hx.step, iInfMemIio, iInfMemIio, iInf_subtype', iInf_subtype',
    ValLattice.iInf_eq_iInf3 F.mono (C := 1) (fun a b _ => by rw [hV, hV, one_mul]) dir]
  exact iInf_congr fun b => hF _

theorem aux140 {L₀ : Type*} [ValLattice L₀] (f : ∀ i, L₀ →o L i) (fn94 : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : RFiltration L₀) :
    Eq12 U (fun i => RFiltration.pushforward (f i) (fn94 i) (ht i) z) (RFiltration.pushforward F hV hT z) :=
  aux282 (GtZeroExistsZero.gtZero15 (.of_forall fun _ => pushforward_lawOn_eq_lawOn _ _ _ _)) fun _ => (hF _).symm

end Eq12
end CoreLib.NSEq18
