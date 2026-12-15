module

public import Arithmetic.CoreLib.ExistsZeroLt.NonemptySetFlatImports
public import Arithmetic.CoreLib.Networks.DirProj
import Arithmetic.CoreLib.Networks.DirProjLeMaxDirProj

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
open Flat (halfPerimeter)
variable {V V' : Type} [Fintype V] [Fintype V']

theorem halfPerimeter_eq_mul_range2 (y : V → Plane) : halfPerimeter y = mul6 (Set.range y) := by
  simp only [halfPerimeter, mul6, NSAbsDirProj.range_eq_iSup_zero]

theorem integralZero_add_integralMul_eq (y : V → Plane) : integralZeroRange y + integralMulRange y = halfPerimeter y := by
  have hc := NSAbsDirProj.continuous_range y
  rw [halfPerimeter_eq_mul_range2, integralZeroRange, integralMulRange, mul6, ← add_div,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

section sets
variable {K K' : Set Plane}

theorem continuous7 (hK : Bornology.IsBounded K) : Continuous (fn191 K) := NSAbsDirProj.continuous7 hK

theorem mul_eq_zero19 (p : Plane) : mul6 {p} = 0 := by
  simp only [mul6, NSAbsDirProj.eq_dirProj2, NSAbsDirProj.integral_zero_mul_dirProj, zero_div]

private theorem mul_empty_eq_zero : mul6 ∅ = 0 := by simp [mul6, NSAbsDirProj.empty_eq_gt_zero]

private theorem mul_le_mul11 (h : K ⊆ K') (h6 : K.Nonempty) (hK' : Bornology.IsBounded K') :
    mul6 K ≤ mul6 K' := by
  simpa using NSAbsDirProj.mul_le_mul_add_mul (hK'.subset h) hK' 0 0 fun θ => by
    simpa [NSAbsDirProj.dirProj_zero_eq_zero] using NSAbsDirProj.le264 h h6 hK' θ

theorem zero_le_mul (hK : Bornology.IsBounded K) : 0 ≤ mul6 K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact mul_empty_eq_zero.ge
  · exact mul_eq_zero19 p ▸ mul_le_mul11 (Set.singleton_subset_iff.2 hp) (Set.singleton_nonempty p) hK

theorem mul_le_mul10 (h : K ⊆ K') (hK' : Bornology.IsBounded K') : mul6 K ≤ mul6 K' := by
  rcases K.eq_empty_or_nonempty with rfl | h6
  · exact mul_empty_eq_zero ▸ zero_le_mul hK'
  · exact mul_le_mul11 h h6 hK'

theorem mul_convexHull_eq_mul (hK : Bornology.IsBounded K) : mul6 (convexHull ℝ K) = mul6 K := by
  rw [mul6, mul6, NSAbsDirProj.convexHull_eq hK]

private theorem mul_range_eq_dist (p q : Plane) : mul6 (Set.range ![p, q]) = dist p q := by
  simp only [mul6, NSAbsDirProj.range_eq_max_dirProj2, NSAbsDirProj.integral_zero_mul_max]
  ring

theorem dist_le_mul3 (hK : Bornology.IsBounded K) {p q : Plane} (hp : p ∈ K) (hq : q ∈ K) : dist p q ≤ mul6 K := by
  rw [← mul_range_eq_dist]
  refine mul_le_mul10 ?_ hK
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [hp, hq]

open Pointwise in
theorem mul_add_eq_mul4 (hK : Bornology.IsBounded K) (hK' : Bornology.IsBounded K') (h : K.Nonempty) (h' : K'.Nonempty) :
    mul6 (K + K') = mul6 K + mul6 K' := by
  simp only [mul6, NSAbsDirProj.add_eq_add14 hK hK' h h']
  rw [intervalIntegral.integral_add ((continuous7 hK).intervalIntegrable _ _)
    ((continuous7 hK').intervalIntegrable _ _), add_div]

open Pointwise in
theorem mul_smul_eq_mul (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0 ≤ t) : mul6 (t • K) = t * mul6 K := by
  have _ := hK
  simp only [mul6, NSAbsDirProj.smul_eq_mul3 K ht, intervalIntegral.integral_const_mul, mul_div_assoc]

theorem mul_le_mul_add (hK' : Bornology.IsBounded K') {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ) :
    mul6 K ≤ mul6 K' + Real.pi * δ := by
  rcases K.eq_empty_or_nonempty with rfl | h6
  · exact mul_empty_eq_zero ▸ add_nonneg (zero_le_mul hK') (mul_nonneg Real.pi_pos.le hδ)
  have hK : Bornology.IsBounded K := (hK'.cthickening (δ := δ)).subset fun p hp =>
    let ⟨q, hq, hpq⟩ := h p hp
    Metric.mem_cthickening_of_dist_le p q δ K' hq hpq
  refine NSAbsDirProj.mul_le_mul_add_mul hK hK' 0 δ fun θ => NSAbsDirProj.le206 h6 fun p hp => ?_
  obtain ⟨q, hq, hpq⟩ := h p hp
  rw [NSAbsDirProj.dirProj_zero_eq_zero]
  linarith [NSAbsDirProj.dirProj_le_dirProj_add_dist θ p q, NSAbsDirProj.dirProj_le hK' hq θ]

theorem nonempty_and_set_plane (hK : Bornology.IsBounded K) (h6 : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset Plane, S.Nonempty ∧ (S : Set Plane) ⊆ K ∧ mul6 K - ε ≤ mul6 S := by
  have t3 : TotallyBounded K := hK.isCompact_closure.totallyBounded.subset subset_closure
  have hδ : 0 < ε / Real.pi := div_pos hε Real.pi_pos
  obtain ⟨S, hSK, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded t3 _ hδ
  have h9 : ∀ p ∈ K, ∃ q ∈ S, dist p q ≤ ε / Real.pi := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcover hp)
    exact ⟨q, hq, (Metric.mem_ball.1 hpq).le⟩
  lift S to Finset Plane using hfin
  obtain ⟨p, hp⟩ := h6
  obtain ⟨q, hq, -⟩ := h9 p hp
  refine ⟨S, ⟨q, hq⟩, hSK, ?_⟩
  have h := mul_le_mul_add S.finite_toSet.isBounded hδ.le h9
  rw [mul_div_cancel₀ _ Real.pi_ne_zero] at h
  linarith

end sets

theorem zero_le_halfPerimeter (y : V → Plane) : 0 ≤ halfPerimeter y := halfPerimeter_eq_mul_range2 y ▸ zero_le_mul (NSAbsDirProj.isBounded_range2 y)

theorem halfPerimeter_le_halfPerimeter (y : V → Plane) (y' : V' → Plane) (h : ∀ v, y v ∈ convexHull ℝ (Set.range y')) :
    halfPerimeter y ≤ halfPerimeter y' := by
  rw [halfPerimeter_eq_mul_range2, halfPerimeter_eq_mul_range2, ← mul_convexHull_eq_mul (NSAbsDirProj.isBounded_range2 y')]
  exact mul_le_mul10 (Set.range_subset_iff.2 h) (isBounded_convexHull.2 (NSAbsDirProj.isBounded_range2 y'))

theorem halfPerimeter_eq_halfPerimeter (y : V → Plane) (y' : V' → Plane) (h : Set.range y = Set.range y') : halfPerimeter y = halfPerimeter y' := by
  rw [halfPerimeter_eq_mul_range2, halfPerimeter_eq_mul_range2, h]

theorem halfPerimeter_eq_gt_smul (y : V → Plane) {t : ℝ} (ht : 0 ≤ t) : halfPerimeter (fun v => t • y v) = t * halfPerimeter y := by
  rw [halfPerimeter_eq_mul_range2, halfPerimeter_eq_mul_range2, ← mul_smul_eq_mul (NSAbsDirProj.isBounded_range2 y) ht, Set.smul_set_range]

theorem halfPerimeter_eq_gt_add_eq_halfPerimeter (y : V → Plane) (c : Plane) : halfPerimeter (fun v => y v + c) = halfPerimeter y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact halfPerimeter_eq_halfPerimeter _ _ (by rw [Set.range_eq_empty, Set.range_eq_empty])
  simp only [halfPerimeter_eq_mul_range2, mul6, NSAbsDirProj.range_eq_gt_add]
  rw [intervalIntegral.integral_add ((NSAbsDirProj.continuous_range y).intervalIntegrable _ _)
    ((NSAbsDirProj.continuous_eq_gt_dirProj c).intervalIntegrable _ _), NSAbsDirProj.integral_zero_mul_dirProj, add_zero]

theorem halfPerimeter_eq_gt_eq_zero (p : Plane) : halfPerimeter (fun _ : V => p) = 0 := by
  refine le_antisymm ?_ (zero_le_halfPerimeter _)
  rw [halfPerimeter_eq_mul_range2, ← mul_eq_zero19 p]
  exact mul_le_mul10 Set.range_const_subset Bornology.isBounded_singleton

theorem halfPerimeter_le_halfPerimeter_add (y y' : V → Plane) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ v, dist (y v) (y' v) ≤ δ) :
    halfPerimeter y ≤ halfPerimeter y' + Real.pi * δ := by
  rw [halfPerimeter_eq_mul_range2, halfPerimeter_eq_mul_range2]
  refine mul_le_mul_add (NSAbsDirProj.isBounded_range2 y') hδ ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨y' v, ⟨v, rfl⟩, h v⟩

theorem halfPerimeter_eq_dist (p q : Plane) : halfPerimeter ![p, q] = dist p q := by rw [halfPerimeter_eq_mul_range2, mul_range_eq_dist]

theorem halfPerimeter_eq_dist_add (p q r : Plane) : halfPerimeter ![p, q, r] = (dist p q + dist q r + dist r p) / 2 := by
  have hint : ∀ d : Plane, IntervalIntegrable (fun θ => |dirProj θ d|) MeasureTheory.volume 0 (0 + Real.pi) :=
    fun d => (NSAbsDirProj.continuous_eq_gt_dirProj d).abs.intervalIntegrable _ _
  have h := NSAbsDirProj.mul_eq_integral_zero (NSAbsDirProj.isBounded_range2 ![p, q, r])
  simp only [NSAbsDirProj.range_add_range_add_eq_abs_dirProj] at h
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add ((hint _).add (hint _)) (hint _),
    intervalIntegral.integral_add (hint _) (hint _), NSAbsDirProj.integral_add_abs_dirProj, NSAbsDirProj.integral_add_abs_dirProj,
    NSAbsDirProj.integral_add_abs_dirProj] at h
  rw [halfPerimeter_eq_mul_range2, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith

private theorem dist_eq_dist3 (a b c d : ℝ) : dist (!₂[a, b] : Plane) !₂[c, d] = √((d - b) ^ 2 + (a - c) ^ 2) := by
  rw [dist_eq_norm, NSAbsDirProj.norm_eq_sqrt_zero]
  congr 1
  simp; ring

theorem halfPerimeter_zero_eq_sub {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (hL : 0 ≤ L) :
    halfPerimeter ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] =
      ((a' - a) + (c' - c) + √(L ^ 2 + (a - c) ^ 2) + √(L ^ 2 + (a' - c') ^ 2)) / 2 := by
  have _ := hL
  have hπ := Real.pi_pos
  have h := NSAbsDirProj.mul_eq_integral_add (NSAbsDirProj.isBounded_range2 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) (-(Real.pi / 2))
  rw [NSAbsDirProj.integral_eq_integral2 (by linarith) fun θ hθ => NSAbsDirProj.range_zero_eq_max_dirProj_zero_dirProj (L := L) ha hc
      (Real.cos_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩),
    NSAbsDirProj.integral_eq_integral2 (by linarith) fun θ hθ => NSAbsDirProj.range_zero_eq_max (L := L) ha hc
      (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])),
    NSAbsDirProj.integral_add_max_dirProj, NSAbsDirProj.integral_add_max_dirProj, dist_eq_dist3, dist_eq_dist3, Real.sin_add_pi, Real.cos_add_pi] at h
  simp only [Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two, sub_zero,
    Matrix.cons_val_zero] at h
  rw [halfPerimeter_eq_mul_range2]
  linarith

theorem add_pow_div_mul {L x : ℝ} (hL : 0 < L) :
    L + x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) ≤ √(L ^ 2 + x ^ 2) ∧ √(L ^ 2 + x ^ 2) ≤ L + x ^ 2 / (2 * L) := by
  obtain ⟨s, hs⟩ : ∃ s, √(L ^ 2 + x ^ 2) = L + s := ⟨√(L ^ 2 + x ^ 2) - L, by ring⟩
  have hs0 : 0 ≤ s := by
    have : L ≤ √(L ^ 2 + x ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg x])
    linarith
  have hx : x ^ 2 = 2 * L * s + s ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ L ^ 2 + x ^ 2)
    rw [hs] at this
    linarith
  have h9 : x ^ 2 / (2 * L) = s + s ^ 2 / (2 * L) := by rw [hx]; field_simp
  have h10 : 0 ≤ s ^ 2 / (2 * L) := by positivity
  have h11 : x ^ 4 / (8 * L ^ 3) = (x ^ 2 / (2 * L)) ^ 2 / (2 * L) := by field_simp; ring
  have hsq : s ^ 2 / (2 * L) ≤ (x ^ 2 / (2 * L)) ^ 2 / (2 * L) := by
    gcongr
    linarith
  rw [hs, h11]
  constructor <;> linarith

theorem one_le_integralZero (k : V → Plane) (i : V) : k i 1 ≤ integralZeroRange k := by
  have h := NSAbsDirProj.integral_le_integral Real.pi_pos.le (NSAbsDirProj.continuous_eq_gt_dirProj (k i)) (NSAbsDirProj.continuous_range k)
    fun θ _ => NSAbsDirProj.dirProj_le_range k i θ
  rw [NSAbsDirProj.integral_zero_dirProj_eq] at h
  unfold integralZeroRange
  linarith

theorem sub_one_le_integralMul (k : V → Plane) (i : V) : -k i 1 ≤ integralMulRange k := by
  have h := NSAbsDirProj.integral_le_integral (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
    (NSAbsDirProj.continuous_eq_gt_dirProj (k i)) (NSAbsDirProj.continuous_range k) fun θ _ => NSAbsDirProj.dirProj_le_range k i θ
  rw [NSAbsDirProj.integral_mul_dirProj_eq] at h
  unfold integralMulRange
  linarith

theorem integralZero_eq_gt_add [Nonempty V] (k : V → Plane) (c : Plane) : integralZeroRange (fun v => k v + c) = integralZeroRange k + c 1 := by
  simp only [integralZeroRange, NSAbsDirProj.range_eq_gt_add]
  rw [intervalIntegral.integral_add ((NSAbsDirProj.continuous_range k).intervalIntegrable _ _)
    ((NSAbsDirProj.continuous_eq_gt_dirProj c).intervalIntegrable _ _), NSAbsDirProj.integral_zero_dirProj_eq]
  ring

theorem halfPerimeter_elim_sub_eq (k : V → Plane) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') :
    halfPerimeter (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = integralZeroRange k + d + (a' - a) / 2 := by
  have hπ := Real.pi_pos
  have h9 : a ≤ a' := (h ha.choose).1.trans (h ha.choose).2.1
  have h10 : integralZeroRange (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = integralZeroRange k := by
    rw [integralZeroRange, integralZeroRange, NSAbsDirProj.integral_eq_integral2 hπ.le fun θ hθ => NSAbsDirProj.range_elim_sub_eq_range k (fun i => (h i).2.2) ha ha'
      (Real.sin_nonneg_of_mem_Icc hθ)]
  have h8 : integralMulRange (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = d + (a' - a) / 2 := by
    have h11 : ∀ θ ∈ Set.Icc Real.pi (Real.pi + Real.pi), Real.sin θ ≤ 0 := fun θ hθ => by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - Real.pi) (by linarith [hθ.1]) (by linarith [hθ.2])
      rwa [Real.sin_sub_pi, neg_nonneg] at this
    rw [integralMulRange, two_mul Real.pi, NSAbsDirProj.integral_eq_integral2 (by linarith) fun θ hθ => NSAbsDirProj.range_elim_sub_eq k h (h11 θ hθ),
      NSAbsDirProj.integral_add_max_dirProj, dist_eq_dist3, sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs,
      abs_of_nonpos (sub_nonpos.2 h9)]
    simp; ring
  rw [← integralZero_add_integralMul_eq, h10, h8, add_assoc]

theorem halfPerimeter_option_eq_gt (base : V → Plane) (k : V' → Plane) {ϖ Y H δ : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hb : ∀ v, base v 1 = 0 ∧ -ϖ ≤ base v 0 ∧ base v 0 ≤ Y) (h0 : ∃ i, k i = 0)
    (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) :
    halfPerimeter (fun o : Option V => o.elim !₂[0, H] base) + integralZeroRange k - δ * (Y / H) ^ 2 - δ * (ϖ / H) ≤
      halfPerimeter (Sum.elim base fun i => !₂[0, H] + k i) := by
  have h6 : Nonempty V' := ⟨h0.choose⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hk h0.choose).2
  have hπ := Real.pi_div_two_pos
  have hmono := NSAbsDirProj.range_option_eq_gt base k !₂[0, H] h0
  set A : Option V → Plane := fun o => o.elim !₂[0, H] base with hA
  set B : V ⊕ V' → Plane := Sum.elim base fun i => !₂[0, H] + k i with hB
  set f : ℝ → ℝ := fun θ => fn191 (Set.range B) θ - fn191 (Set.range A) θ - fn191 (Set.range k) θ with hf
  have x2 := NSAbsDirProj.continuous_range A
  have x3 := NSAbsDirProj.continuous_range B
  have x4 := NSAbsDirProj.continuous_range k
  have hcf : Continuous f := (x3.fun_sub x2).fun_sub x4
  set φ := min (Y / H) (Real.pi / 2) with hφ
  set ψ := min (ϖ / H) (Real.pi / 2) with hψ
  have h9 : 0 ≤ φ := le_min (div_nonneg hY hH.le) hπ.le
  have h10 : 0 ≤ ψ := le_min (div_nonneg hϖ hH.le) hπ.le
  have hφ1 : φ ≤ Y / H := min_le_left _ _
  have h11 : ψ ≤ ϖ / H := min_le_left _ _
  have hφ2 : φ ≤ Real.pi / 2 := min_le_right _ _
  have h14 : ψ ≤ Real.pi / 2 := min_le_right _ _
  have x5 := NSAbsDirProj.sub_mul_le_integral2 (c := -(δ * (Y / H))) h9 hcf fun θ hθ => by
    linarith [hmono θ, NSAbsDirProj.range_le_mul hk hθ.1 (hθ.2.trans hφ1) (hθ.2.trans hφ2)]
  have x6 := NSAbsDirProj.sub_mul_le_integral2 (a := φ) (b := Real.pi - ψ) (c := 0) (by linarith) hcf fun θ hθ => by
    linarith [NSAbsDirProj.range_option_eq_gt_elim_add_range base k !₂[0, H] fun v => NSAbsDirProj.dirProj_le_dirProj_zero hH hϖ hY (hb v) hθ.1 hθ.2]
  have x7 := NSAbsDirProj.sub_mul_le_integral2 (a := Real.pi - ψ) (b := Real.pi) (c := -δ) (by linarith) hcf fun θ _ => by
    linarith [hmono θ, NSAbsDirProj.range_le (fun i => (hk i).2) θ]
  have hsum : ∫ θ in (0 : ℝ)..Real.pi, f θ = 2 * (integralZeroRange B - integralZeroRange A - integralZeroRange k) := by
    rw [intervalIntegral.integral_sub ((x3.fun_sub x2).intervalIntegrable _ _) (x4.intervalIntegrable _ _),
      intervalIntegral.integral_sub (x3.intervalIntegrable _ _) (x2.intervalIntegrable _ _), integralZeroRange, integralZeroRange, integralZeroRange]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable 0 φ) (hcf.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable φ (Real.pi - ψ))
      (hcf.intervalIntegrable _ _)] at hsum
  have h8 : integralMulRange A ≤ integralMulRange B :=
    div_le_div_of_nonneg_right (NSAbsDirProj.integral_le_integral (by linarith) x2 x3 fun θ _ => hmono θ) zero_le_two
  have e1 : φ * (δ * (Y / H)) ≤ Y / H * (δ * (Y / H)) :=
    mul_le_mul_of_nonneg_right hφ1 (mul_nonneg hδ (h9.trans hφ1))
  have e2 : ψ * δ ≤ ϖ / H * δ := mul_le_mul_of_nonneg_right h11 hδ
  have h15 : 0 ≤ φ * (δ * (Y / H)) := mul_nonneg h9 (mul_nonneg hδ (h9.trans hφ1))
  have h16 : 0 ≤ ψ * δ := mul_nonneg h10 hδ
  rw [← integralZero_add_integralMul_eq, ← integralZero_add_integralMul_eq]
  linarith

theorem halfPerimeter_option_eq_gt_elim_sub (y : V → Plane) {u v : V} {H : ℝ} (hu : y u = 0) (fn94 : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : Plane) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) :
    halfPerimeter (fun o : Option V => o.elim b y) - halfPerimeter y = halfPerimeter ![0, !₂[0, H], b] - H := by
  have h9 : halfPerimeter ![0, !₂[0, H]] = H := by
    rw [halfPerimeter_eq_dist, dist_zero_left, NSAbsDirProj.norm_eq_sqrt_zero]
    simpa using Real.sqrt_sq (hb.2.1.trans hb.2.2)
  have h := NSAbsDirProj.range_option_eq_gt_elim_sub_range y hu fn94 hy b hb
  conv_rhs => enter [2]; rw [← h9]
  simp only [halfPerimeter_eq_mul_range2]
  exact le_antisymm
    (NSAbsDirProj.mul_sub_mul_le_mul_sub_mul (NSAbsDirProj.isBounded_range2 _) (NSAbsDirProj.isBounded_range2 _) (NSAbsDirProj.isBounded_range2 _)
      (NSAbsDirProj.isBounded_range2 _) fun θ => (h θ).le)
    (NSAbsDirProj.mul_sub_mul_le_mul_sub_mul (NSAbsDirProj.isBounded_range2 _) (NSAbsDirProj.isBounded_range2 _) (NSAbsDirProj.isBounded_range2 _)
      (NSAbsDirProj.isBounded_range2 _) fun θ => (h θ).ge)

theorem pred_and_struct_plane (F : Flat) (h : F.Pred35) : ∃ G : Flat, G.Pred35 ∧
    ∀ x : Struct33 Plane, G.val x = F.val { x with y := fun v => !₂[x.y v 0, -x.y v 1] } := by
  let σ : Plane → Plane := fun p => !₂[p 0, -p 1]
  have hdist : ∀ p q, dist (σ p) (σ q) = dist p q := fun p q => by
    rw [dist_eq_dist3, dist_eq_norm, NSAbsDirProj.norm_eq_sqrt_zero, PiLp.sub_apply, PiLp.sub_apply]
    congr 1
    ring
  have h9 : ∀ (t : ℝ) p, σ (t • p) = t • σ p := fun t p => by
    ext i
    fin_cases i <;> simp [σ]
  refine ⟨⟨F.toImpZeroImp.pullback σ, fun p q => by rw [ImpZeroImp.pullback_eq, F.eqDist, hdist]⟩, fun x t ht => ?_, fun _ => rfl⟩
  have hx := h { x with y := fun v => σ (x.y v) } t ht
  simp only [← h9] at hx
  exact hx

end CoreLib.Networks
