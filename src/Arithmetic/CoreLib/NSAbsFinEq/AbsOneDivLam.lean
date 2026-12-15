module

public import Arithmetic.CoreLib.NSAbsFinEq.ExistsStructLam

@[expose] public section

open Filter Topology Asymptotics
noncomputable section

namespace CoreLib.NSAbsFinEq.NSAbsDivLam
variable {R : UltrafilterFilterLeAtTopImp} (S : ImpImp5 R) {f : ℕ → ℝ}

theorem tendstoLamAtTop : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendstoLamAtTop.mono_left R.hU)

theorem one_le_lam : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := (tendstoLamAtTop S).eventually_ge_atTop 1

theorem one_le11 (R : UltrafilterFilterLeAtTopImp) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i :=
  (R.tendstoAtTop.mono_left R.hU).eventually_ge_atTop 1

theorem zero_lt_lam_mul : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) ^ 2 * R.J i := by
  filter_upwards [one_le_lam S, one_le11 R] with i h h'
  positivity

theorem eq_filter_eq_gt (h : Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    f =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  isLittleO_of_tendsto' ((one_le_lam S).mono fun _ h₁ h₀ => absurd (h₀ ▸ h₁) (by norm_num)) h

theorem tendsto_eq_gt_div_lam_filter_zero {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ c) :
    Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := c).div_atTop (tendstoLamAtTop S))
  filter_upwards [h] with i hi
  rw [norm_div, Real.norm_natCast]
  exact div_le_div_of_nonneg_right hi (Nat.cast_nonneg _)

theorem eq_gt_eq_filter_eq_gt_pow (R : UltrafilterFilterLeAtTopImp) (c : ℝ) :
    (fun _ => c) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound |c| ?_
  filter_upwards [one_le11 R] with i hi
  exact le_mul_of_one_le_right (abs_nonneg c) ((Real.one_le_rpow hi (by norm_num)).trans (le_abs_self _))

theorem eq_gt_lam_eq_filter_eq_gt : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.atTopLamLe, one_le11 R] with i hi tendstoAtTop
  rw [Real.norm_natCast]
  exact hi.trans ((Real.rpow_le_rpow_of_exponent_le tendstoAtTop (by norm_num)).trans (le_abs_self _))

theorem eq_gt_add_eq (h₀ : ∀ i, 0 ≤ f i) (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) (c : ℕ) :
    (fun i => ((⌈f i⌉₊ + c : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) (h.add (eq_gt_eq_filter_eq_gt_pow R (1 + c)))
  rw [Real.norm_natCast, Nat.cast_add]
  exact le_trans (by linarith [Nat.ceil_lt_add_one (h₀ i)]) (le_abs_self _)

theorem eq_gt_pow_eq (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    (fun i => f i ^ 2) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have power : (fun i => (R.J i ^ (1 / 10 : ℝ)) ^ 2) =o[(R.U : Filter ℕ)] R.J := by
    have base : (fun x : ℝ => x ^ (1 / 5 : ℝ)) =o[atTop] fun x => x ^ (1 : ℝ) := by
      refine isLittleO_of_tendsto' ((eventually_gt_atTop 0).mono fun x hx h => absurd h (by positivity)) ?_
      refine (tendsto_rpow_neg_atTop (show (0 : ℝ) < 4 / 5 by norm_num)).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_sub hx]
      norm_num
    refine (base.comp_tendsto (R.tendstoAtTop.mono_left R.hU)).congr' ?_ (.of_forall fun i => Real.rpow_one _)
    filter_upwards [one_le11 R] with i hi
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  refine ((h.pow 2).trans_isLittleO power).trans_isBigO (.of_bound' ?_)
  filter_upwards [one_le_lam S, one_le11 R] with i h₁ h₂
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)]
  exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ h₁)

theorem abs_div_lam_pow (h : f =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |f i / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ C := by
  obtain ⟨C, hC⟩ := h.bound
  refine ⟨C, ?_⟩
  filter_upwards [hC, zero_lt_lam_mul S] with i hi pos
  rwa [abs_div, div_le_iff₀ (abs_pos.2 pos.ne')]

theorem abs_one_div_lam (i : ℕ) (a : ℝ) : |1 / (S.lam i : ℝ)| * a = a / S.lam i := by
  rw [abs_of_nonneg (by positivity), one_div, inv_mul_eq_div]

end CoreLib.NSAbsFinEq.NSAbsDivLam
