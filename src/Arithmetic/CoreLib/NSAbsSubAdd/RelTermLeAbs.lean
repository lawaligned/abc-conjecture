module

public import Arithmetic.CoreLib.PosPath.ContinuousEqGtShift
import Arithmetic.CoreLib.NSAbsSubAdd.TendstoEqGtIntegralZeroSubMul

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace CoreLib.NSAbsSubAdd
open PosPath ShiftLattice ModularVal
variable {L : Type*} [Lattice L] [ShiftLattice L] (F G H : PosPath L)

def fn237 (β γ : ℝ) : PosPath L := (F.shift β).aux41 (G.shift γ)
def term (τ s : ℝ) : PosPath L := fn237 F G (τ * s) (-(1 - τ) * s)
def fn196 (τ a δ : ℝ) : ℕ → PosPath L
  | 0 => term F G τ a
  | k + 1 => (fn196 τ a δ k).aux20 (term F G τ (a + (k + 1) * δ))
def zero3 (s : ℝ) : ℝ := ((F.shift s).aux41 G).fn269
def field18 (τ s : ℝ) : ℝ :=
  dist H ((F.shift s).aux41 G) ^ 2 - 2 * (1 - τ) * (s * zero3 F G s - ∫ r in (0:ℝ)..s, zero3 F G r)

theorem eq_shift (β γ : ℝ) : (fn237 F G β γ).pt = ShiftLattice.shift β F.pt ⊓ ShiftLattice.shift γ G.pt := rfl

theorem eq_shift_sub_aux (β γ : ℝ) : fn237 F G β γ = ((F.shift (β - γ)).aux41 G).shift γ :=
  PosPath.ext (by simp only [eq_shift, shift_eq2, aux_eq6, OrderIso.map_inf, ← shift_add, add_sub_cancel])

theorem dist_pow_eq_dist_shift_sub_aux (β γ : ℝ) : dist H (fn237 F G β γ) ^ 2 = dist H ((F.shift (β - γ)).aux41 G) ^ 2 +
    2 * γ * (zero3 F G (β - γ) - H.fn269) + γ ^ 2 * rank L := by
  rw [eq_shift_sub_aux, dist_comm, dist_shift_pow_eq, dist_comm, zero3]

theorem dist_term_pow_eq (τ s : ℝ) : dist H (term F G τ s) ^ 2 = dist H ((F.shift s).aux41 G) ^ 2 -
    2 * (1 - τ) * s * (zero3 F G s - H.fn269) + ((1 - τ) * s) ^ 2 * rank L := by
  rw [term, dist_pow_eq_dist_shift_sub_aux, show τ * s - -(1 - τ) * s = s by ring]; ring

theorem zero_eq_zero11 (s : ℝ) : zero3 F G s = G.fn269 - fn87 G F s := by
  simp only [zero3, fn269, fn87, rel, aux_eq6, shift_eq2, inf_comm G.pt, sub_sub_cancel]

theorem shift_sub_aux_eq (r : ℝ) : (F.shift (-r)).aux41 G = ((G.shift r).aux41 F).shift (-r) :=
  PosPath.ext (by simp only [shift_eq2, aux_eq6, OrderIso.map_inf, shift_sub_shift_eq, inf_comm])

theorem zero_sub_eq_zero (r : ℝ) : zero3 F G (-r) = zero3 G F r - r * rank L := by
  rw [zero3, shift_sub_aux_eq, shift_eq_add_mul, zero3]; ring

theorem monotone_zero : Monotone (zero3 F G) := fun _ _ h => le79 (inf_le_inf_right _ (F.monotone_eq_gt_shift2 h))

theorem continuous_zero : Continuous (zero3 F G) := continuous_posPath_imp.comp (continuous_eq_gt_shift F G)

theorem continuous_field2 (τ : ℝ) : Continuous (field18 F G H τ) := by
  have h₁ := continuous_eq_gt_shift F G
  have h₂ := continuous_zero F G
  have h₃ : Continuous fun s => ∫ r in (0:ℝ)..s, zero3 F G r :=
    continuous_iff_continuousAt.2 fun s => (h₂.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt
  unfold field18
  fun_prop

theorem continuous_eq_gt_dist (τ : ℝ) : Continuous fun s => dist H (term F G τ s) ^ 2 := by
  have h₁ := continuous_eq_gt_shift F G
  have h₂ := continuous_zero F G
  simp only [dist_term_pow_eq]
  fun_prop

variable {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)

theorem term_add_mul_le (τ a δ : ℝ) {j k : ℕ} (h : j ≤ k) : (term F G τ (a + j * δ)).pt ≤ (fn196 F G τ a δ k).pt := by
  induction k, h using Nat.le_induction with
  | base =>
    rcases j with _ | j
    · simp [fn196]
    · rw [Nat.cast_succ]; exact le_sup_right
  | succ k _ ih => exact ih.trans le_sup_left

theorem le73 {τ a δ : ℝ} {k : ℕ} {x : L} (h : ∀ j ≤ k, (term F G τ (a + j * δ)).pt ≤ x) :
    (fn196 F G τ a δ k).pt ≤ x := by
  induction k with
  | zero => simpa [fn196] using h 0 le_rfl
  | succ k ih => exact sup_le (ih fun j hj => h j (hj.trans k.le_succ)) (by simpa using h (k + 1) le_rfl)

include hτ

theorem aux_term_add_one (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    (fn196 F G τ a δ k).aux41 (term F G τ (a + (k + 1) * δ)) =
      fn237 F G (τ * (a + k * δ)) (-(1 - τ) * (a + (k + 1) * δ)) := by
  have upper : (fn196 F G τ a δ k).pt ≤ ShiftLattice.shift (τ * (a + k * δ)) F.pt := le73 F G fun j hj =>
    inf_le_left.trans (F.monotone_eq_gt_shift2 (by have := hτ.1; gcongr))
  refine PosPath.ext (le_antisymm (inf_le_inf upper inf_le_right)
    (le_inf (le_trans ?_ (term_add_mul_le F G τ a δ le_rfl)) ?_))
  · exact inf_le_inf_left _ (G.monotone_eq_gt_shift2 (by nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) hδ]))
  · exact inf_le_inf_right _ (F.monotone_eq_gt_shift2 (by nlinarith [mul_nonneg hτ.1 hδ]))

theorem aux504 (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : dist H (term F G τ s) ^ 2 -
    dist H (fn237 F G (τ * (s - δ)) (-(1 - τ) * s)) ^ 2 ≤ field18 F G H τ s - field18 F G H τ (s - τ * δ) := by
  have t₀ : 0 ≤ τ * δ := mul_nonneg hτ.1 hδ
  have int := fun a b => (monotone_zero F G).intervalIntegrable (μ := volume) (a := a) (b := b)
  have low : ∫ _ in (s - τ * δ)..s, zero3 F G (s - τ * δ) ≤ ∫ r in (s - τ * δ)..s, zero3 F G r :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (int ..) fun r hr => monotone_zero F G hr.1
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul,
    ← intervalIntegral.integral_interval_sub_left (int 0 s) (int 0 _)] at low
  rw [dist_term_pow_eq, dist_pow_eq_dist_shift_sub_aux, show τ * (s - δ) - -(1 - τ) * s = s - τ * δ by ring, field18, field18]
  nlinarith [mul_le_mul_of_nonneg_left low (sub_nonneg.2 hτ.2)]

theorem dist_pow_le_dist_term_pow_add (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    dist H (fn196 F G τ a δ k) ^ 2 ≤ dist H (term F G τ a) ^ 2 +
      ∑ j ∈ Finset.range k, (field18 F G H τ (a + (j + 1) * δ) - field18 F G H τ (a + (j + 1) * δ - τ * δ)) := by
  induction k with
  | zero => simp [fn196]
  | succ k ih =>
    have sub := dist_aux_pow_add H (fn196 F G τ a δ k) (term F G τ (a + (k + 1) * δ))
    have step := aux504 F G H hτ (a + (k + 1) * δ) hδ
    rw [show a + (k + 1) * δ - δ = a + k * δ by ring] at step
    rw [aux_term_add_one F G hτ a hδ] at sub
    rw [Finset.sum_range_succ, fn196]
    linarith

theorem rel_term_le_abs (s t : ℝ) : rel (term F G τ s).pt (term F G τ t).pt ≤ |s - t| * rank L := by
  have h₁ := (rel_le_rel7 (inf_le_left : (term F G τ s).pt ≤ _) _).trans (rel_shift_le_abs F (τ * s) (τ * t))
  have h₂ := (rel_le_rel7 (inf_le_right : (term F G τ s).pt ≤ _) _).trans
    (rel_shift_le_abs G (-(1 - τ) * s) (-(1 - τ) * t))
  rw [← mul_sub, abs_mul, abs_of_nonneg hτ.1] at h₁
  rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.2 hτ.2)] at h₂
  exact (rel_le_rel_add_rel4 ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

omit hτ

theorem dist_term_sub_pow (τ c : ℝ) : dist H (term F G τ (-c)) ^ 2 + τ * (field18 F G H τ c - field18 F G H τ (-c)) =
    (1 - τ) * dist H ((G.shift c).aux41 F) ^ 2 + τ * dist H ((F.shift c).aux41 G) ^ 2 - τ * (1 - τ) *
      (2 * (((∫ r in (0:ℝ)..c, fn87 F G r) - c * fn87 F G c) + ((∫ r in (0:ℝ)..c, fn87 G F r) - c * fn87 G F c))) := by
  have right : ∀ F G : PosPath L, ∫ r in (0:ℝ)..c, zero3 F G r = c * G.fn269 - ∫ r in (0:ℝ)..c, fn87 G F r := fun F G => by
    simp only [zero_eq_zero11]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (antitone8 G F).intervalIntegrable]
    simp
  have left : ∫ r in (0:ℝ)..(-c), zero3 F G r = c ^ 2 / 2 * rank L - ∫ r in (0:ℝ)..c, zero3 G F r := by
    have flip := intervalIntegral.integral_comp_neg (a := 0) (b := c) (zero3 F G)
    simp only [zero_sub_eq_zero] at flip
    rw [intervalIntegral.integral_sub (monotone_zero G F).intervalIntegrable
      ((continuous_mul_const (rank L)).intervalIntegrable ..), intervalIntegral.integral_mul_const,
      integral_id, neg_zero, intervalIntegral.integral_symm 0 (-c)] at flip
    linarith
  have field35 : dist H ((F.shift (-c)).aux41 G) ^ 2 =
      dist H ((G.shift c).aux41 F) ^ 2 - 2 * c * (zero3 G F c - H.fn269) + c ^ 2 * rank L := by
    rw [shift_sub_aux_eq, dist_comm, dist_shift_pow_eq, dist_comm, zero3]; ring
  rw [dist_term_pow_eq, field18, field18, field35, left, right, right, zero_sub_eq_zero, zero_eq_zero11, zero_eq_zero11]
  ring

theorem tendsto_eq_gt12 (τ : ℝ) :
    Tendsto (fun c => dist H (term F G τ (-c)) ^ 2 + τ * (field18 F G H τ c - field18 F G H τ (-c))) atTop
      (𝓝 ((1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2)) := by
  have tail := fun F G : PosPath L => tendsto_eq_gt_integral_zero_sub_mul (antitone8 F G) (zero_le63 F G) (integrableOn_ioi_zero3 F G)
  have imp2 := fun F G : PosPath L => (tendsto_const_nhds (x := H).dist (tendsto_eq_gt_shift F G)).pow 2
  simp only [dist_term_sub_pow]
  rw [dist_pow_eq_integral_pow F G, integral_add (integrableOn_ioi_zero3 F G) (integrableOn_ioi_zero3 G F)]
  exact (((imp2 G F).const_mul _).add ((imp2 F G).const_mul _)).sub
    ((((tail F G).add (tail G F)).const_mul 2).const_mul _)

end CoreLib.NSAbsSubAdd
