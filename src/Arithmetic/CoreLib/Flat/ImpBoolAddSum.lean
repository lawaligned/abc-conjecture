module

public import Arithmetic.CoreLib.Plane
import Arithmetic.CoreLib.NSAbsSumMem.MemConvexHull
import Arithmetic.CoreLib.NSAbsSumMem.SumMemRangeAbs

@[expose] public section

open Finset Filter Topology

namespace CoreLib

namespace Flat
open Networks Networks.NSAbsDirProj NSAbsSumMem.NSPred Real
variable {V : Type} [Fintype V] [Nonempty V]

omit [Nonempty V] in
private theorem halfPerimeter_eq_mul_range (y : V → Plane) : halfPerimeter y = mul6 (Set.range y) := by
  simp only [halfPerimeter, mul6, range_eq_iSup_zero]

private theorem range_eq_gt_sub (y : V → Plane) (θ : ℝ) :
    fn191 (Set.range fun v => -y v) θ = fn191 (Set.range y) (θ + π) := by
  have h : ∀ v, dirProj θ (-y v) = dirProj (θ + π) (y v) := fun v => by
    rw [dirProj_add_eq_sub, ← zero_sub, dirProj_sub_eq_dirProj, dirProj_zero_eq_zero, zero_sub]
  exact le_antisymm (range_le2 fun v => h v ▸ dirProj_le_range y v _)
    (range_le2 fun v => h v ▸ dirProj_le_range (fun v => -y v) v θ)

theorem halfPerimeter_eq_gt_sub (y : V → Plane) : halfPerimeter (fun v => -y v) = halfPerimeter y := by
  have h := mul_eq_integral_add (isBounded_range2 y) π
  have hc := continuous_range y
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)] at h
  rw [halfPerimeter_eq_mul_range, halfPerimeter_eq_mul_range, mul6]
  simp only [range_eq_gt_sub]
  rw [intervalIntegral.integral_comp_add_right (fn191 (Set.range y)), zero_add,
    show 2 * π + π = π + π + π by ring, ← h]
  ring

private noncomputable def fn134 (y : V → Plane) (δ : ℝ) (q : V × Bool × Bool) : Plane :=
  y q.1 + !₂[if q.2.1 then δ else -δ, if q.2.2 then δ else -δ]

omit [Nonempty V] in
private theorem dirProj_add_le_range (y : V → Plane) {δ : ℝ} (hδ : 0 ≤ δ) (v : V) (θ : ℝ) :
    dirProj θ (y v) + δ ≤ fn191 (Set.range (fn134 y δ)) θ := by
  refine le_trans ?_ (dirProj_le_range (fn134 y δ) (v, decide (0 ≤ cos θ), decide (0 ≤ sin θ)) θ)
  have habs : ∀ x : ℝ, (if decide (0 ≤ x) then δ else -δ) * x = δ * |x| := fun x => by
    by_cases hx : 0 ≤ x
    · simp [hx, abs_of_nonneg hx]
    · simp [hx, abs_of_neg (not_le.1 hx)]
  have h8 : 1 ≤ |cos θ| + |sin θ| := by
    have h1 : cos θ ^ 2 ≤ |cos θ| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one θ)
    have h2 : sin θ ^ 2 ≤ |sin θ| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ)
    linarith [cos_sq_add_sin_sq θ]
  rw [fn134, dirProj_add_eq_dirProj, dirProj_eq_mul_cos, habs, habs]
  linarith [mul_le_mul_of_nonneg_left h8 hδ]

private theorem mul_range_le_mul (y : V → Plane) {δ : ℝ} (hδ : 0 ≤ δ) :
    mul6 (Set.range (fn134 y δ)) ≤ mul6 (Set.range y) + π * (2 * δ) := by
  have hle : ∀ (b : Bool) (x : ℝ), |x| ≤ 1 → (if b then δ else -δ) * x ≤ δ := fun b x hx => by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hx).1 hδ
    have h2 := mul_le_mul_of_nonneg_left (abs_le.1 hx).2 hδ
    split_ifs <;> linarith
  refine mul_le_mul_add_mul (isBounded_range2 _) (isBounded_range2 y) 0 _ fun θ => range_le2 fun q => ?_
  rw [fn134, dirProj_add_eq_dirProj, dirProj_eq_mul_cos, dirProj_zero_eq_zero]
  linarith [dirProj_le_range y q.1 θ, hle q.2.1 _ (abs_cos_le_one θ), hle q.2.2 _ (abs_sin_le_one θ)]

theorem range_subset_convexHull_iic (y : V → Plane) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (v : ℕ → Plane),
    Set.range y ⊆ convexHull ℝ (v '' Set.Iic n) ∧
    ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) ≤ 2 * (halfPerimeter y + ε) := by
  have hδ : 0 < ε / (2 * π) := div_pos hε two_pi_pos
  obtain ⟨n, p, hclosed, h6, x2⟩ := eq_zero_and_sum (fn134 y (ε / (2 * π))) hδ
  refine ⟨n, p, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine mem_convexHull ((Set.finite_Iic n).image p) fun θ => ?_
    obtain ⟨i, hi, h⟩ := x2 θ
    exact ⟨p i, ⟨i, hi, rfl⟩, by linarith [dirProj_add_le_range y hδ.le v θ]⟩
  · have h1 := sum_mem_range_norm (isBounded_range2 _) h6
    have h2 := mul_range_le_mul y hδ.le
    rw [show π * (2 * (ε / (2 * π))) = ε by field_simp] at h2
    simp only [dist_comm (p _) (p (_ + 1)), dist_eq_norm (p (_ + 1))]
    rw [hclosed, dist_self, halfPerimeter_eq_mul_range]
    linarith

private theorem range_add_range_add (y : V → Plane) (θ : ℝ) : ∃ q : V × V,
    fn191 (Set.range y) θ + fn191 (Set.range y) (θ + π) = 2 * dirProj θ (midpoint ℝ (y q.1) (-y q.2)) := by
  obtain ⟨P, hP, -⟩ := zero_eq7 y
  obtain ⟨u, hu⟩ := (hP θ).1
  obtain ⟨v, fn94⟩ := (hP (θ + π)).1
  refine ⟨(u, v), ?_⟩
  rw [(hP θ).eq_dirProj, (hP (θ + π)).eq_dirProj, ← hu, ← fn94, dirProj_add_eq_sub, midpoint_eq_smul_add, dirProj_smul_eq_mul,
    ← sub_eq_add_neg (y u), dirProj_sub_eq_dirProj, invOf_eq_inv]
  ring

omit [Fintype V] [Nonempty V] in
private theorem mul_dirProj_sub_sum {n : ℕ} (e : Fin n → Plane) (b : Fin n → Bool) (θ : ℝ) :
    4 * dirProj θ (-(∑ i, (1 / 4 : ℝ) • e i) + ∑ i, (if b i then (1 / 2 : ℝ) • e i else 0)) ≤
      ∑ i, |dirProj θ (e i)| := by
  have hsum : ∀ f : Fin n → Plane, dirProj θ (∑ i, f i) = ∑ i, dirProj θ (f i) := fun f =>
    map_sum (⟨⟨dirProj θ, dirProj_zero_eq_zero θ⟩, dirProj_add_eq_dirProj θ⟩ : Plane →+ ℝ) f univ
  rw [neg_add_eq_sub, dirProj_sub_eq_dirProj, hsum, hsum, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs
  · rw [dirProj_smul_eq_mul, dirProj_smul_eq_mul]
    linarith [le_abs_self (dirProj θ (e i))]
  · rw [dirProj_smul_eq_mul, dirProj_zero_eq_zero]
    linarith [neg_le_abs (dirProj θ (e i))]

theorem imp_bool_add_sum (y : V → Plane) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (c : Plane) (s : Fin n → Plane),
    (∀ b : Fin n → Bool, c + ∑ i, (if b i then s i else 0) ∈
      convexHull ℝ (Set.range fun p : V × V => midpoint ℝ (y p.1) (-y p.2))) ∧ halfPerimeter y - ε ≤ ∑ i, ‖s i‖ := by
  obtain ⟨n, p, hclosed, h6, x2⟩ := eq_zero_and_sum y (div_pos hε pi_pos)
  let e : ℕ → Plane := fun i => p (i + 1) - p i
  refine ⟨n, -(∑ i : Fin n, (1 / 4 : ℝ) • e i), fun i => (1 / 2 : ℝ) • e i, fun b => ?_, ?_⟩
  · refine mem_convexHull (Set.finite_range _) fun θ => ?_
    obtain ⟨q, hq⟩ := range_add_range_add y θ
    have h1 := mul_dirProj_sub_sum (fun i : Fin n => e i) b θ
    rw [Fin.sum_univ_eq_sum_range (fun i => |dirProj θ (e i)|)] at h1
    exact ⟨_, ⟨q, rfl⟩, by linarith [h6 θ]⟩
  · have hlen := mul_le_sum_mem (isBounded_range2 y) (n := n) (e := e) (δ := 4 * (ε / π)) fun φ => by
      obtain ⟨i, hi, h1⟩ := x2 φ
      obtain ⟨j, hj, h2⟩ := x2 (φ + π)
      have h3 := mul_abs_sub_abs (fun i => dirProj φ (p i)) (congrArg _ hclosed) hi hj
      rw [dirProj_add_eq_sub] at h2
      simp only [e, dirProj_sub_eq_dirProj]
      linarith [le_abs_self (dirProj φ (p i) - dirProj φ (p j))]
    rw [show π * (4 * (ε / π)) / 2 = 2 * ε by field_simp; ring] at hlen
    simp only [norm_smul, Real.norm_eq_abs, abs_one_div, abs_two, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => ‖e i‖), halfPerimeter_eq_mul_range]
    linarith

end Flat

end CoreLib
