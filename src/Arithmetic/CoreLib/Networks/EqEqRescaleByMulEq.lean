module

public import Arithmetic.CoreLib.Networks.PairedEqBoolNeZero
public import Arithmetic.CoreLib.Networks.EqOptionTrivObjEqvEq
import Arithmetic.CoreLib.Networks.EqOptionRescaleByOne

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks
open NSAddOneMul2

variable {F : Flat} {I : Finset BitIdx} {x : VarPath BitIdx} {b ε δ : ℝ}

private theorem eqEq_rescaleBy_mul_eq_zero (hF : F.Pred35) (hδ : 0 ≤ δ) (Ξ j : ℕ) : ((eqEqBoolRescaleBy F I x b ε Ξ j).rescaleBy δ).mul2 F = 0 := by
  rw [rescaleBy_mul_eq_mul F hF hδ, eqEq_eq_eqBool_eqOption, mul_eq_mul_add3, add_neg_cancel, mul_zero]

private theorem paired_eqEq_rescaleBy_ne {Ξ j : ℕ} [Nonempty (CMFieldProperties I j)] {u : LabelledNetwork (CMFieldProperties I j)} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (paired s ((eqEqBoolRescaleBy F I x b ε Ξ j).rescaleBy δ) u).T ≠ 0 := by
  have h := paired_eqBool_ne_zero (eqOptionRescaleByOne I x ε Ξ j) (fn78 (field41 I x) b Ξ) (δ := 1) (h := ε) (eqOption_ne_zero x) hu s
  rw [eqEq_eq_eqBool_eqOption]
  exact h

private theorem paired_eqEq_rescaleBy_eqOption_rescaleBy_le (hF : F.Pred35) (hδ : 0 ≤ δ) {Ξ j : ℕ} [Nonempty (CMFieldProperties I j)] (s a : ℝ) :
    (paired s ((eqEqBoolRescaleBy F I x b ε Ξ j).rescaleBy δ) ((eqOptionExistsMemAbbrev I j x).rescaleBy a)).fn243 F ≤
      (paired s (LabelledNetwork.eqEq8 _) ((eqOptionExistsMemAbbrev I j x).rescaleBy a)).fn243 F := by
  have h := paired_le_paired_eqEq_add_mul F s (τ := (eqEqBoolRescaleBy F I x b ε Ξ j).rescaleBy δ) (u := (eqOptionExistsMemAbbrev I j x).rescaleBy a)
    (paired_eqEq_rescaleBy_ne (eqOption_ne_zero x) s) (eqOption_ne_zero x) (paired_eqEq_rescaleBy_ne eqEq_ne_zero3 0)
  rwa [eqEq_rescaleBy_mul_eq_zero hF hδ, add_zero] at h

theorem eqEq_rescaleBy_mul_eq (hF : F.Pred35) (hδ : 0 ≤ δ) (Ξ : ℕ) {j : ℕ} (hj : #I ≤ j) :
    ((eqEqBoolRescaleBy F I x b ε Ξ j).rescaleBy δ).mul2 F = 0 := eqEq_rescaleBy_mul_eq_zero hF hδ Ξ j

theorem eqEq_field_le_add (hε : 0 ≤ ε) (Ξ : ℕ) : ∀ᶠ j in atTop, (eqEqBoolRescaleBy F I x b ε Ξ j).field23 ≤ 2 + ε := by
  filter_upwards [(tendsto_eq_gt_eqOption_rescaleBy_field_atTop I x (a := (1 + ε) * Ξ) (by positivity)).eventually_le_const one_pos,
    eventually_ge_atTop #I] with j h1 h2
  have := CMFieldProperties.nonempty6 h2
  have h3 := eqBool_field_le_add (eqOptionRescaleByOne I x ε Ξ j) (fn78 (field41 I x) b Ξ) zero_le_one hε
  rw [eqEq_eq_eqBool_eqOption]
  exact h3.trans (by linarith)

private theorem paired_one_eqEq_le (hF : F.Pred35) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {Ξ j : ℕ} [Nonempty (CMFieldProperties I j)] :
    (paired 1 (eqEqBoolRescaleBy F I x b ε Ξ j) (LabelledNetwork.eqEq8 _)).fn243 F ≤
      (paired 1 ((eqEqBoolRescaleBy F I x b ε Ξ j).rescaleBy δ) (LabelledNetwork.eqEq8 _)).fn243 F := by
  have conv := paired_one_sub_mul F (paired_eqEq_rescaleBy_ne (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (eqEq_ne_zero3 (A := CMFieldProperties I j)) 0) 0 1 δ δ ⟨hδ.1.le, hδ.2⟩
  have sc := paired_mul_rescaleBy_eq_mul_paired F hF 1 hδ.1.le (eqEqBoolRescaleBy F I x b ε Ξ j) (LabelledNetwork.eqEq8 _)
  have h0 : (paired 0 ((eqEqBoolRescaleBy F I x b ε Ξ j).rescaleBy δ) (LabelledNetwork.eqEq8 _)).fn243 F = 0 := eqEq_rescaleBy_mul_eq_zero hF hδ.1.le Ξ j
  simp only [eqEq_rescaleBy_eq_eqEq2, mul_zero, zero_add] at conv sc
  rw [sc, h0, mul_zero, zero_add] at conv
  exact le_of_mul_le_mul_left conv hδ.1

theorem le_paired_one_eqEq (hF : F.Pred35) (hx : field45 I x) (hσ : 0 < field41 I x) (fn94 : OneGeZero F I x) (hε : 0 < ε)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {p : ℝ} (hp : p < (1 - gaussianRealZeroOne2 (field41 I x) b) ^ (1 + ε)) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (hyperfilterDefFinsetBit : Filter ℕ), p ≤ (paired 1 ((eqEqBoolRescaleBy F I x b ε Ξ j).rescaleBy δ) (LabelledNetwork.eqEq8 _)).ex F 1 := by
  rcases le_or_gt p 0 with hp0 | hp0
  · exact .of_forall fun _ => .of_forall fun _ => hp0.trans (Network.zero_le14 F _ _)
  have hl : 0 < 1 + ε := by positivity
  have hΦ := sub_pos.2 (gaussianReal_lt_one hσ b)
  have h6 : Real.log p / (1 + ε) < Real.log (1 - gaussianRealZeroOne2 (field41 I x) b) := by
    rw [div_lt_iff₀' hl, ← Real.log_rpow hΦ]
    exact Real.log_lt_log hp0 hp
  obtain ⟨t, x3, x4⟩ := exists_between h6
  have hm : Real.log p < (1 + ε) * Real.log (Real.exp t) := by rwa [Real.log_exp, ← div_lt_iff₀' hl]
  filter_upwards [le_paired_one_eqEq2 hF hx.1.1 hσ fn94 hε (Real.exp_pos t) ((Real.lt_log_iff_exp_lt hΦ).1 x4) hm] with Ξ x2
  filter_upwards [x2, nonempty_cMFieldProperties I] with j h1 h2
  rw [eq_exp_div2 F (paired_eqEq_rescaleBy_ne eqEq_ne_zero3 1), div_one, ← Real.log_le_iff_le_exp hp0]
  exact h1.trans (paired_one_eqEq_le hF hδ)

private theorem paired_eqEq_rescaleBy_eqOption (hF : F.Pred35) (hx : x.IsTame) (hσ : 0 < field41 I x) (fn94 : OneGeZero F I x) (hε : 0 < ε)
    (hδ : 0 < δ) {y m : ℝ} (hy0 : 0 ≤ y) (hm : y * b < m) : ∀ᶠ Ξ in atTop, ∀ᶠ j in (hyperfilterDefFinsetBit : Filter ℕ),
      (paired δ ((eqEqBoolRescaleBy F I x b ε Ξ j).rescaleBy δ) ((eqOptionExistsMemAbbrev I j x).rescaleBy y)).fn243 F ≤ m := by
  obtain ⟨C, hC⟩ := paired_one_eqEq_eqOption (b := b) hF hx hσ fn94 hε
  have hinv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h6 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have x3 := (((h6.add (hinv.const_mul (C / ε))).const_add b).const_mul y).eventually_lt_const
    (u := m) (by simpa using hm)
  have x4 := (tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hδ hε)).eventually_ge_atTop y
  filter_upwards [hC, x3, x4, eventually_gt_atTop 0] with Ξ h1 h2 h3 h4
  have hpos : 0 < δ * ε * Ξ := by positivity
  set θ := y / (δ * ε * Ξ) with hθ
  have h8 : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hpos).2 h3⟩
  have hlim := ((tendsto_eq_gt_paired_eqEq_eqOption_rescaleBy hF hx fn94 hδ le_rfl).const_mul (1 - θ)).add_const
    (θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)))
  have h9 : θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) = y * (b + (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹)) := by
    rw [hθ]
    field_simp
    ring
  filter_upwards [h1, nonempty_cMFieldProperties I, hlim.eventually_lt_const (u := m) (by simpa [h9] using h2)]
    with j h5 x5 h7
  have conv := paired_one_sub_mul F (paired_eqEq_rescaleBy_ne (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (eqOption_ne_zero (I := I) (j := j) x) 0) δ δ (δ * 0) (δ * (ε * Ξ)) h8
  have hs : (1 - θ) * δ + θ * δ = δ := by ring
  have ha : (1 - θ) * (δ * 0) + θ * (δ * (ε * Ξ)) = y := by
    rw [hθ]
    field_simp
    ring
  have sc := paired_mul_rescaleBy_eq_mul_paired F hF 1 hδ.le (eqEqBoolRescaleBy F I x b ε Ξ j) ((eqOptionExistsMemAbbrev I j x).rescaleBy (ε * Ξ))
  rw [mul_one, rescaleBy_eq_rescaleBy_mul] at sc
  rw [hs, ha, sc] at conv
  have low := mul_le_mul_of_nonneg_left
    (paired_eqEq_rescaleBy_eqOption_rescaleBy_le (I := I) (x := x) (b := b) (ε := ε) (Ξ := Ξ) (j := j) hF hδ.le δ (δ * 0)) (sub_nonneg.2 h8.2)
  have high := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hδ.le) h8.1
  linarith

theorem paired_one_eqEq_rescaleBy (hF : F.Pred35) (hx : field45 I x) (hσ : 0 < field41 I x) (fn94 : OneGeZero F I x) (hε : 0 < ε)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {y : ℝ} (hy0 : 0 ≤ y) {p : ℝ} (hp : Real.exp (y * b) < p) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (hyperfilterDefFinsetBit : Filter ℕ),
      (paired 1 ((eqEqBoolRescaleBy F I x b ε Ξ j).rescaleBy δ) (eqOptionExistsMemAbbrev I j (aux48 x y))).ex F 1 ≤ p := by
  have hp0 := (Real.exp_pos _).trans hp
  obtain ⟨m, hm1, x3⟩ := exists_between ((Real.lt_log_iff_exp_lt hp0).2 hp)
  set K := y ^ 2 * field41 I x ^ 2 / 2 / δ + 1 with hK
  have hcont : Tendsto (fun θ : ℝ => (1 - θ) * m + θ * K) (𝓝[>] 0) (𝓝 ((1 - 0) * m + 0 * K)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  obtain ⟨θ, x4, hθ⟩ := ((hcont.eventually_lt_const (u := Real.log p) (by simpa using x3)).and
    (Ioc_mem_nhdsGT one_pos)).exists
  set S := δ + (1 - δ) / θ with hS
  have h8 : δ ≤ S := le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hδ.2) hθ.1.le)
  have hS0 := hδ.1.trans_le h8
  have h9 := tendsto_eq_gt_paired_eqEq_eqOption_rescaleBy hF hx.1.1 fn94 hS0 (div_nonneg hy0 hS0.le)
  rw [mul_div_cancel₀ _ hS0.ne'] at h9
  have hlt : S * ((y / S) ^ 2 * field41 I x ^ 2 / 2) < K := by
    have h1 : S * ((y / S) ^ 2 * field41 I x ^ 2 / 2) = y ^ 2 * field41 I x ^ 2 / 2 / S := by field_simp
    have h2 := div_le_div_of_nonneg_left (a := y ^ 2 * field41 I x ^ 2 / 2) (by positivity) hδ.1 h8
    linarith
  filter_upwards [paired_eqEq_rescaleBy_eqOption hF hx.1.1 hσ fn94 hε hδ.1 hy0 hm1] with Ξ x2
  filter_upwards [x2, nonempty_cMFieldProperties I, h9.eventually_lt_const hlt] with j h1 h2 h3
  have conv := paired_one_sub_mul F (paired_eqEq_rescaleBy_ne (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (eqOption_ne_zero (I := I) (j := j) x) 0) δ S y y ⟨hθ.1.le, hθ.2⟩
  have hs : (1 - θ) * δ + θ * S = 1 := by
    rw [hS, mul_add, mul_div_cancel₀ _ hθ.1.ne']
    ring
  have ha : (1 - θ) * y + θ * y = y := by ring
  rw [hs, ha] at conv
  have imp2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hθ.2)
  have field35 := mul_le_mul_of_nonneg_left ((paired_eqEq_rescaleBy_eqOption_rescaleBy_le (b := b) (ε := ε) (Ξ := Ξ) hF hδ.1.le S y).trans h3.le) hθ.1.le
  refine (Network.Eq16.le257 F (paired2 (LabelledNetwork.Eq16.aux37 _) (eqOption_aux_eqv_eqOption_rescaleBy hx.1.1 hy0).1) one_pos).trans ?_
  rw [eq_exp_div2 F (paired_eqEq_rescaleBy_ne (by exact eqOption_ne_zero x) 1), div_one, ← Real.le_log_iff_exp_le hp0]
  linarith

end CoreLib.Networks
