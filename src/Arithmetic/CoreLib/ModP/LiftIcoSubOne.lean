module

public import Arithmetic.CoreLib.ModP.IntegrableEqGtMulOnePow

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace CoreLib.ModP.NSClosed2
open ImpGeZeroDivMeasurable

section Sec158
variable {T a : ℝ} [Fact (0 < T)]
theorem integral_sub_pow_lt (L : Set C(AddCircle T, ℝ)) (hL : closure L = ⊤) {m : Measure ℝ} [IsFiniteMeasure m]
    (h : m (Ico a (a + T))ᶜ = 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ μ ∈ Ico a (a + T), |f μ| ≤ C)
    {ε : ℝ} (hε : 0 < ε) : ∃ θ ∈ L, ∫ μ, (f μ - θ μ) ^ 2 ∂m < ε := by
  set F : AddCircle T → ℝ := AddCircle.liftIco T a f
  have hF : Measurable F := (hf.comp measurable_subtype_coe).comp (AddCircle.measurableEquivIco T a).measurable
  set n : Measure (AddCircle T) := m.map (↑)
  have hF₂ : MemLp F 2 n := .of_bound hF.aestronglyMeasurable C (.of_forall fun z => hC _ (AddCircle.equivIco T a z).2)
  have dense := (ContinuousMap.toLp_denseRange ℝ n (p := 2) ℝ ENNReal.ofNat_ne_top).dense_image
    (ContinuousMap.toLp 2 n ℝ).continuous (dense_iff_closure_eq.2 hL)
  obtain ⟨_, ⟨θ, hθ, rfl⟩, hd⟩ := dense.exists_dist_lt (hF₂.toLp F) (Real.sqrt_pos.2 hε)
  refine ⟨θ, hθ, ?_⟩
  have e₁ : ∫ μ, (f μ - θ μ) ^ 2 ∂m = ∫ z, (F z - θ z) ^ 2 ∂n := by
    rw [integral_map (f := fun z => (F z - θ z) ^ 2) AddCircle.measurable_mk'.aemeasurable
      ((hF.sub θ.continuous.measurable).pow_const 2).aestronglyMeasurable]
    refine integral_congr_ae ((show ∀ᵐ μ ∂m, μ ∈ Ico a (a + T) from h).mono fun μ hμ => ?_)
    simp only [F, AddCircle.liftIco_coe_apply hμ]
  have e₂ : ∫ z, (F z - θ z) ^ 2 ∂n = dist (hF₂.toLp F) (ContinuousMap.toLp 2 n ℝ θ) ^ 2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hF₂.toLp F) (ContinuousMap.toLp 2 n ℝ θ), hF₂.coeFn_toLp,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) n θ] with z h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [e₁, e₂]
  exact (Real.lt_sqrt dist_nonneg).1 hd
end Sec158

variable {p : ℕ} (R : ImpGeZeroDivMeasurable (p := p) → ImpGeZeroDivMeasurable (p := p) → Prop)
def Struct41 (θ : ℝ → ℝ) : Prop := ∃ γ γ', R γ γ' ∧ ∀ μ ∈ Ico (1 : ℝ) p, θ μ = γ.1 μ - γ'.1 μ
structure Closed2 [Fact p.Prime] : Prop where
  add : ∀ γ γ' δ δ', R γ γ' → R δ δ' → R (γ.add δ) (γ'.add δ')
  smul : ∀ c γ γ', R γ γ' → R (γ.smul c) (γ'.smul c)
  neg : ∀ γ γ', R γ γ' → R γ' γ
  pos : ∀ γ γ', R γ γ' → R (γ.defEqZeroEq γ') (.const 0)
  one : R (.const 1) (.const 0)
  star : ∀ l, 0 < l → R ((const l).defEqSmulAdd.add (const l).smulAddOne) (.const 0)
variable {R} [Fact p.Prime] (H : Closed2 R) {θ θ' : ℝ → ℝ}
omit [Fact p.Prime] in
theorem Struct41.congr (h : Struct41 R θ) (e : ∀ μ ∈ Ico (1 : ℝ) p, θ' μ = θ μ) : Struct41 R θ' :=
  let ⟨γ, γ', hR, h⟩ := h
  ⟨γ, γ', hR, fun μ hμ => (e μ hμ).trans (h μ hμ)⟩
namespace Closed2
include H
theorem struct_eq_gt_add (h : Struct41 R θ) (h' : Struct41 R θ') : Struct41 R fun μ => θ μ + θ' μ := by
  obtain ⟨γ, γ', hR, h⟩ := h
  obtain ⟨δ, δ', hR', h'⟩ := h'
  refine ⟨_, _, H.add _ _ _ _ hR hR', fun μ hμ => ?_⟩
  change θ μ + θ' μ = (γ.1 μ + δ.1 μ : ℝ) - (γ'.1 μ + δ'.1 μ : ℝ)
  rw [h μ hμ, h' μ hμ]
  ring
theorem eq_gt_sub (h : Struct41 R θ) : Struct41 R fun μ => -θ μ :=
  let ⟨_, _, hR, h⟩ := h
  ⟨_, _, H.neg _ _ hR, fun μ hμ => (congrArg Neg.neg (h μ hμ)).trans (neg_sub _ _)⟩
theorem struct_eq_gt_mul (c : ℝ≥0) (h : Struct41 R θ) : Struct41 R fun μ => c * θ μ := by
  obtain ⟨γ, γ', hR, h⟩ := h
  refine ⟨_, _, H.smul c _ _ hR, fun μ hμ => ?_⟩
  change c * θ μ = (c * γ.1 μ : ℝ) - (c * γ'.1 μ : ℝ)
  rw [h μ hμ, mul_sub]
theorem struct_eq_gt_mul3 (c : ℝ) (h : Struct41 R θ) : Struct41 R fun μ => c * θ μ := by
  rcases le_total 0 c with hc | hc
  · exact H.struct_eq_gt_mul ⟨c, hc⟩ h
  · exact (H.struct_eq_gt_mul ⟨-c, neg_nonneg.2 hc⟩ (H.eq_gt_sub h)).congr fun μ _ => (neg_mul_neg c (θ μ)).symm
theorem struct_eq_gt_max (h : Struct41 R θ) : Struct41 R fun μ => max (θ μ) 0 := by
  obtain ⟨γ, γ', hR, h⟩ := h
  refine ⟨_, _, H.pos _ _ hR, fun μ hμ => ?_⟩
  change max (θ μ) 0 = ((γ.1 μ - γ'.1 μ : ℝ≥0) : ℝ) - 0
  rw [h μ hμ, sub_zero, NNReal.coe_sub_def]
theorem struct_eq_gt_max2 (h : Struct41 R θ) (h' : Struct41 R θ') : Struct41 R fun μ => max (θ μ) (θ' μ) :=
  (H.struct_eq_gt_add (H.struct_eq_gt_max (H.struct_eq_gt_add h (H.eq_gt_sub h'))) h').congr fun μ _ => by
    rw [← max_add_add_right, neg_add_cancel_right, zero_add]
theorem struct_eq_gt_min (h : Struct41 R θ) (h' : Struct41 R θ') : Struct41 R fun μ => min (θ μ) (θ' μ) :=
  (H.eq_gt_sub (H.struct_eq_gt_max2 (H.eq_gt_sub h) (H.eq_gt_sub h'))).congr fun μ _ => by rw [max_neg_neg, neg_neg]
theorem struct_eq_gt (c : ℝ) : Struct41 R fun _ => c :=
  (H.struct_eq_gt_mul3 c (θ := fun _ => 1) ⟨_, _, H.one, fun _ _ => (sub_zero _).symm⟩).congr fun _ _ => (mul_one c).symm
theorem struct_mul {l : ℝ} (hl : 0 < l) : Struct41 R (mul5 p l) := by
  lift l to ℝ≥0 using hl.le
  refine ⟨_, _, H.star l hl, fun μ hμ => ?_⟩
  have hc : 0 ≤ eqZeroMul p l μ := hl.le.trans (le_eqZero_and_eqZero2 hl (one_pos.trans_le hμ.1)).1
  change mul5 p l μ = (((eqZeroMul p l μ).toNNReal - (p + 1) / 2 * l : ℝ≥0) : ℝ) +
    (((p + 1) / 2 * l - (eqZeroMul p l μ).toNNReal : ℝ≥0) : ℝ) - 0
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def, Real.coe_toNNReal _ hc, sub_zero, mul5]
  push_cast
  rw [mul_div_right_comm, ← max_zero_add_max_neg_zero_eq_abs_self, neg_sub, add_comm]
end Closed2

instance factZeroLtSubInst : Fact (0 < (p : ℝ) - 1) := ⟨sub_pos.2 one_lt2⟩
def liftIcoSubOne {l : ℝ} (hl : 0 ≤ l) : C(AddCircle ((p : ℝ) - 1), ℝ) :=
  ⟨AddCircle.liftIco ((p : ℝ) - 1) 1 (mul5 p l), AddCircle.liftIco_continuous
    (by rw [add_sub_cancel, mul5, mul5, ← eqZero_mul_eq_eqZero one_pos hl, mul_one])
    ((continuousOn_mul_ioi_zero hl).mono fun _ hμ => one_pos.trans_le hμ.1)⟩
theorem liftIco_eq_mul {l μ : ℝ} (hl : 0 ≤ l) (hμ : μ ∈ Ico (1 : ℝ) p) : liftIcoSubOne (p := p) hl μ = mul5 p l μ :=
  AddCircle.liftIco_coe_apply (a := (1 : ℝ)) (p := (p : ℝ) - 1) (f := mul5 p l) (by rwa [add_sub_cancel])
theorem mul_div_add_one {μ ν : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) (hν : ν ∈ Ico (1 : ℝ) p) :
    mul5 p (2 * μ / (p + 1)) ν = 0 ↔ ν = μ := by
  have hp : (1 : ℝ) < p := one_lt2
  have hμ₀ : 0 < μ := one_pos.trans_le hμ.1
  have hl : 0 < 2 * μ / (p + 1) := by positivity
  rw [mul5, abs_eq_zero, sub_eq_zero, show (p + 1) * (2 * μ / (p + 1)) / 2 = μ by field_simp]
  constructor
  · intro e
    rw [eqZero_eq_mul_pow hl] at e
    have h₀ := NSEq2.eq301 hp (one_pos.trans_le hν.1) (t := 1) (m := ⌈Real.logb p (2 * μ / (p + 1) / ν)⌉)
      (n := 0) (by rw [← e, mul_one]; exact hμ) ⟨by simpa using hν.1, by simpa using hν.2⟩
    rw [e, h₀, zpow_zero, mul_one]
  · rintro rfl
    refine (eqZero_eq2 hl ?_ ?_).symm
    · rw [div_le_iff₀ (by positivity)]; nlinarith
    · rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]; nlinarith

theorem Closed2.closure_addCircle_sub_one (H : Closed2 R) :
    closure {θ : C(AddCircle ((p : ℝ) - 1), ℝ) | Struct41 R fun μ => θ μ} = ⊤ := by
  refine ContinuousMap.sublattice_closure_eq_top _ ⟨.const _ 0, H.struct_eq_gt 0⟩ (fun f hf g hg => H.struct_eq_gt_min hf hg)
    (fun f hf g hg => H.struct_eq_gt_max2 hf hg) fun v x y => ?_
  rcases eq_or_ne x y with rfl | hxy
  · exact ⟨.const _ (v x), H.struct_eq_gt _, rfl, rfl⟩
  have lift : ∀ z : AddCircle ((p : ℝ) - 1), ∃ μ ∈ Ico (1 : ℝ) p, (μ : AddCircle ((p : ℝ) - 1)) = z := fun z =>
    ⟨_, by simpa using (AddCircle.equivIco _ 1 z).2, (AddCircle.equivIco _ 1).symm_apply_apply z⟩
  obtain ⟨μ, hμ, rfl⟩ := lift x
  obtain ⟨ν, hν, rfl⟩ := lift y
  have hl : 0 < 2 * μ / (p + 1) := div_pos (by linarith [hμ.1]) (by positivity)
  have h6 : mul5 p (2 * μ / (p + 1)) ν ≠ 0 := fun e => hxy (by rw [(mul_div_add_one hμ hν).1 e])
  refine ⟨.const _ (v μ) + ((v ν - v μ) / mul5 p (2 * μ / (p + 1)) ν) • liftIcoSubOne hl.le,
    H.struct_eq_gt_add (H.struct_eq_gt _) (H.struct_eq_gt_mul3 _ ((H.struct_mul hl).congr fun _ h => liftIco_eq_mul _ h)), ?_, ?_⟩
  · change v μ + _ * liftIcoSubOne hl.le μ = _
    rw [liftIco_eq_mul _ hμ, (mul_div_add_one hμ hμ).2 rfl, mul_zero, add_zero]
  · change v μ + _ * liftIcoSubOne hl.le ν = _
    rw [liftIco_eq_mul _ hν, div_mul_cancel₀ _ h6, add_sub_cancel]

theorem Closed2.aux85 (H : Closed2 R) {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
    (γ γ' : ImpGeZeroDivMeasurable (p := p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ δ', R δ δ' ∧ ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε := by
  obtain ⟨C, hC⟩ := γ.2.2
  obtain ⟨C', hC'⟩ := γ'.2.2
  obtain ⟨θ, ⟨δ, δ', hR, hθ⟩, hε⟩ := integral_sub_pow_lt (a := 1) _ H.closure_addCircle_sub_one (m := m)
    (by rwa [add_sub_cancel]) (γ.2.1.coe_nnreal_real.sub γ'.2.1.coe_nnreal_real) (C := C + C') (fun μ hμ => by
      rw [add_sub_cancel] at hμ
      have h₁ : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
      have h₂ : (γ'.1 μ : ℝ) ≤ C' := hC' ⟨μ, hμ, rfl⟩
      refine (abs_sub _ _).trans ?_
      rw [NNReal.abs_eq, NNReal.abs_eq]
      exact add_le_add h₁ h₂) hε
  refine ⟨δ, δ', hR, lt_of_eq_of_lt (integral_congr_ae ?_) hε⟩
  exact (show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h).mono fun μ hμ => by simp only [← hθ μ hμ, Pi.sub_apply]

end CoreLib.ModP.NSClosed2
