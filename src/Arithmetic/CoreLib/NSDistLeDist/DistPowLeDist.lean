module

public import Arithmetic.CoreLib.RFiltration.TendstoEqGtDistAuxAtTopZero
public import Arithmetic.CoreLib.RFiltration.PushforwardSmulEqSmul

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.NSDistLeDist
open MetricCone ModularVal RFiltration
variable {L L' : Type*} [ValLattice L] [ValLattice L']

private theorem le252 {x y : RFiltration L} {x' y' : RFiltration L'} {R δ : ℝ} (hx : x.Eq5 R) (hy : y.Eq5 R)
    (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) {r : ℝ} (hr : 0 < r) :
    fn87 x y r ≤ fn87 x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r := by
  have high : ∀ a, R < a → rel (x.step a) (y.step (a - r)) = 0 := fun a ha => rel2 ((hx.high a ha).trans_le bot_le)
  have low : ∀ a, a - r ≤ -R → rel (x.step a) (y.step (a - r)) = 0 := fun a ha =>
    rel2 (le_top.trans_eq (hy.low _ ha).symm)
  rcases le_or_gt r (2 * R) with h₂ | h₂
  · have int : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    have val : ∫ a, (Ioc (-R) R).indicator (fun _ : ℝ => δ) a = 2 * R * δ := by
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      ring
    rw [indicator_of_mem (show r ∈ Ioc 0 (2 * R) from ⟨hr, h₂⟩), ← val, fn87, fn87,
      ← integral_add (integrable_eq_gt_rel2 x' y' r hr.le) int]
    refine integral_mono (integrable_eq_gt_rel2 x y r hr.le) ((integrable_eq_gt_rel2 x' y' r hr.le).add int) fun a => ?_
    by_cases ha : a ∈ Ioc (-R) R
    · simpa only [indicator_of_mem ha] using h a (a - r)
    · have zero : rel (x.step a) (y.step (a - r)) = 0 := by
        rcases not_and_or.1 ha with h' | h'
        exacts [low a (by linarith [not_lt.1 h']), high a (not_le.1 h')]
      simpa only [indicator_of_notMem ha, add_zero, zero] using zero_le_rel _ _
  · rw [indicator_of_notMem (fun h' => h₂.not_ge h'.2), add_zero]
    refine integral_mono (integrable_eq_gt_rel2 x y r hr.le) (integrable_eq_gt_rel2 x' y' r hr.le) fun a => ?_
    have zero : rel (x.step a) (y.step (a - r)) = 0 := (lt_or_ge R a).elim (high a) fun h' => low a (by linarith)
    simpa only [zero] using zero_le_rel _ _

private theorem integral_ioi_zero_le_integral_ioi_zero {x y : RFiltration L} {x' y' : RFiltration L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.Eq5 R)
    (hy : y.Eq5 R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) :
    ∫ r in Ioi 0, fn87 x y r ≤ (∫ r in Ioi 0, fn87 x' y' r) + 4 * R ^ 2 * δ := by
  have int : IntegrableOn ((Ioc 0 (2 * R)).indicator fun _ : ℝ => 2 * R * δ) (Ioi 0) :=
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
  have val : ∫ r in Ioi 0, (Ioc 0 (2 * R)).indicator (fun _ : ℝ => 2 * R * δ) r = 4 * R ^ 2 * δ := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring
  rw [← val, ← integral_add (integrableOn_ioi_zero3 x' y') int]
  exact setIntegral_mono_on (integrableOn_ioi_zero3 x y) ((integrableOn_ioi_zero3 x' y').add int) measurableSet_Ioi
    fun r hr => le252 hx hy h hr

private theorem dist_pow_eq_mul_integral_ioi_zero (x y : RFiltration L) :
    dist x y ^ 2 = 2 * ((∫ r in Ioi 0, fn87 x y r) + ∫ r in Ioi 0, fn87 y x r) := by
  have nonneg : ∀ x y : RFiltration L, 0 ≤ ∫ r in Ioi 0, fn87 x y r := fun x y =>
    integral_nonneg fun r => integral_nonneg fun a => zero_le_rel _ _
  rw [dist_eq_sqrt_mul_integral_ioi_zero, integral_add (integrableOn_ioi_zero3 x y) (integrableOn_ioi_zero3 y x),
    Real.sq_sqrt (by linarith [nonneg x y, nonneg y x])]

theorem dist_pow_le_dist_pow_add_mul {x y : RFiltration L} {x' y' : RFiltration L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.Eq5 R)
    (hy : y.Eq5 R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ)
    (h' : ∀ a b, rel (y.step a) (x.step b) ≤ rel (y'.step a) (x'.step b) + δ) :
    dist x y ^ 2 ≤ dist x' y' ^ 2 + 16 * R ^ 2 * δ := by
  rw [dist_pow_eq_mul_integral_ioi_zero, dist_pow_eq_mul_integral_ioi_zero]
  linarith [integral_ioi_zero_le_integral_ioi_zero hR hx hy h, integral_ioi_zero_le_integral_ioi_zero hR hy hx h']

theorem rel_le_rel_eqLe (O S T : L) : rel S T ≤ rel (eqLe_sup_rightSup_le O ⊤ S) (eqLe_sup_rightSup_le O ⊤ T) + val O := by
  have e : rel (eqLe_sup_rightSup_le O ⊤ S) (eqLe_sup_rightSup_le O ⊤ T) = rel (S ⊔ O) (T ⊔ O) := by
    change val (S ⊓ ⊤ ⊔ O) - val O - (val ((S ⊓ ⊤ ⊔ O) ⊓ (T ⊓ ⊤ ⊔ O)) - val O) = _
    rw [inf_top_eq, inf_top_eq, rel]
    ring
  have h₁ := rel_le_rel_add_rel S (T ⊔ O) T
  have h₂ := rel_le_rel7 (le_sup_left : S ≤ S ⊔ O) (T ⊔ O)
  have h₃ := rel_le_rel_add4 T O T
  have h₄ := ValLattice.zero_le28 (O ⊓ T)
  rw [rel2 le_rfl, zero_add] at h₃
  rw [e]
  linarith [show rel O T = val O - val (O ⊓ T) from rfl]

theorem dist_le_dist_top (x y : RFiltration L) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : L, val O ≤ δ →
    dist x y ≤ dist (eq52 O ⊤ x) (eq52 O ⊤ y) + ε := by
  have imp2 : ∀ z : RFiltration L, ∀ᶠ R : ℝ≥0 in atTop, dist (aux11 R z) z < ε / 5 := fun z =>
    Metric.tendsto_nhds.1 (tendsto_eq_gt_aux_atTop z) _ (by positivity)
  obtain ⟨R, hx, hy⟩ := ((imp2 x).and (imp2 y)).exists
  refine ⟨(ε / 5) ^ 2 / (16 * R ^ 2 + 1), by positivity, fun O hO => ?_⟩
  have small : 16 * (R : ℝ) ^ 2 * val O ≤ (ε / 5) ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at hO
    nlinarith [ValLattice.zero_le28 O]
  have sq := dist_pow_le_dist_pow_add_mul (x' := eq52 O ⊤ (aux11 R x)) (y' := eq52 O ⊤ (aux11 R y)) R.coe_nonneg
    (aux323 x R) (aux323 y R) (fun _ _ => rel_le_rel_eqLe O _ _) fun _ _ => rel_le_rel_eqLe O _ _
  have bounded : dist (aux11 R x) (aux11 R y) ≤ dist (eq52 O ⊤ (aux11 R x)) (eq52 O ⊤ (aux11 R y)) + ε / 5 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have := mul_nonneg (dist_nonneg (x := eq52 O ⊤ (aux11 R x)) (y := eq52 O ⊤ (aux11 R y))) hε.le
    linarith [add_sq (dist (eq52 O ⊤ (aux11 R x)) (eq52 O ⊤ (aux11 R y))) (ε / 5)]
  have subLe : ∀ z z' : RFiltration L, dist (eq52 O ⊤ z) (eq52 O ⊤ z') ≤ dist z z' := fun z z' => by
    simpa using (lipschitzWith_one O ⊤).dist_le_mul z z'
  have h₁ := dist_triangle4 x (aux11 R x) (aux11 R y) y
  have h₂ := dist_triangle4 (eq52 O ⊤ (aux11 R x)) (eq52 O ⊤ x) (eq52 O ⊤ y) (eq52 O ⊤ (aux11 R y))
  have h₃ := subLe y (aux11 R y)
  rw [dist_comm x (aux11 R x)] at h₁
  rw [dist_comm y (aux11 R y)] at h₃
  linarith [subLe (aux11 R x) x]

theorem dist_pow_le_dist {X Y : Type*} [MetricSpace X] [MetricCone X] [Convexity X] [MetricSpace Y] [MetricCone Y]
    [Convexity Y] {f : X → Y} (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x)
    (x y : X) : dist (f (x ⊞₂ y)) (f x ⊞₂ f y) ^ 2 ≤ dist x y ^ 2 - dist (f x) (f y) ^ 2 := by
  have fn230 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h₁ := (hf _ _).trans_eq ((dist_comm _ _).trans (Convexity.dist_geodPt_eq_mul_dist x y fn230))
  have h₂ := (hf _ _).trans_eq (Convexity.dist_geodPt_eq_one_sub_mul_dist x y fn230)
  have cn := Convexity.dist_mid_pow_le_dist_pow_add (f x) (f y) (f (Convexity.geodPt x y (1 / 2)))
  have s₁ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have s₂ := pow_le_pow_left₀ dist_nonneg h₂ 2
  rw [box, box, hs, MetricCone.dist_smul_eq_mul_dist, Convexity.mid, NNReal.coe_ofNat]
  nlinarith

end CoreLib.NSDistLeDist
