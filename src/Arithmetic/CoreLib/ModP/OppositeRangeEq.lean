module

public import Arithmetic.CoreLib.ModP.IccSubTheorem
public import Arithmetic.CoreLib.RFiltration.DistAuxEqAbs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
open ProjLine
variable {K : Type} [Field K] {M N : FinSystem.{0} K}

structure OppositeRangeEq (n n' : M.F) (κ : ℝ≥0) (θ : ℝ) (R : ℕ) (c : ProjLine.OppositePair M) : Prop where
  opposite2 : RFiltration.Opposite n n'
  range : c.R = R
  z : c.z = fn54 R ((κ • n).aux30 θ)
  pred6 : ∀ S, RFiltration.Pred37 n n' S → RFiltration.Pred37 c.z c.z' S

theorem oppositeRange {n n' : M.F} (h : RFiltration.Opposite n n') {κ : ℝ≥0} (hκ : κ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c, OppositeRangeEq n n' κ θ R c := by
  obtain ⟨c, h₁, h₂, h₃⟩ := aux489 h (inv_ne_zero hκ) θ R
  exact ⟨c, h, h₁, by rwa [inv_inv] at h₂, h₃⟩

theorem oppositeRange_ge_zero_pow (p : ℕ) [Fact p.Prime] {n n' : M.F} (h : RFiltration.Opposite n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ) :
    OppositeRangeEq n n' ((p : ℝ≥0) ^ j) θ (ϱ * p ^ j) (mulPowDefOppositePairSub p h j θ ϱ) := by
  obtain ⟨h₁, h₂, h₃⟩ := (aux489 h (ge_zero_pow_inv p j) θ (ϱ * p ^ j)).choose_spec
  exact ⟨h, h₁, h₂.trans (by rw [inv_inv]), h₃⟩

theorem pushforward_smul_aux_eq (f : M.Sub Unit →o N.Sub Unit) (fn94 ht) (R : ℕ) (κ : ℝ≥0) (θ : ℝ) (n : M.F) :
    RFiltration.pushforward f fn94 ht (fn54 R ((κ • n).aux30 θ)) = fn54 R ((κ • RFiltration.pushforward f fn94 ht n).aux30 θ) := by
  rw [← RFiltration.pushforward_smul_eq_smul]
  exact congrArg (RFiltration.aux26 1 0 one_pos) (RFiltration.pushforward_aux_eq_aux f fn94 ht R ((κ • n).aux30 θ))

namespace OppositeRangeEq
variable {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : ProjLine.OppositePair M} (h : OppositeRangeEq n n' κ θ R c)
include h
theorem pred5 {x} (hx : RFiltration.Pred64 n n' x) : RFiltration.Pred64 c.z c.z' x := fun a => h.pred6 _ (hx a)

theorem aux25 : RFiltration.Pred64 n n' c.z ∧ RFiltration.Pred64 n n' c.z' :=
  h.opposite2.pred_and_pred5 c.opposite2 (h.pred5 h.opposite2.pred87) (h.pred5 h.opposite2.pred81)

theorem pred_and_pred6 {u u'} (hu : RFiltration.Opposite u u') (h₁ : RFiltration.Pred64 u u' n) (h₂ : RFiltration.Pred64 u u' n') :
    RFiltration.Pred64 u u' c.z ∧ RFiltration.Pred64 u u' c.z' :=
  have := h.opposite2.pred_and_pred5 hu h₁ h₂
  hu.pred_and_pred5 c.opposite2 (h.pred5 this.1) (h.pred5 this.2)

theorem eq391 {y} (hy : RFiltration.Opposite c.z y) (hk : RFiltration.Pred64 n n' y) : c.z' = y := (c.opposite2.eq315 hy (h.pred5 hk)).symm

theorem step_eq_top_or (hκ : κ ≠ 0) (a : ℝ) : c.z.step a = ⊤ ∨ c.z.step a = ⊥ ∨ ∃ b, c.z.step a = n.step b := by
  rw [h.z, fn54, RFiltration.aux_step_eq_step_add_mul_sub, RFiltration.aux_step_eq_le]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, RFiltration.smul_step_step hκ _ _⟩), .inr (.inl rfl)]

theorem dist_le4 (hM : M.totalOf = 1) (hκ : κ ≠ 0) (hθ : |θ| ≤ 1) {ϱ : ℝ≥0} (hR : (R : ℝ≥0) = κ * ϱ) :
    dist (κ⁻¹ • c.z) n ≤ dist n (n.aux11 ϱ) + 2 / κ ∧ dist (κ⁻¹ • c.z') n' ≤ dist n (n.aux11 ϱ) + 2 / κ := by
  have hM' : totalOf (M.Sub Unit) = 1 := hM
  have e : dist (κ⁻¹ • c.z') n' = dist (κ⁻¹ • c.z) n := by
    refine RFiltration.Opposite.dist_eq_dist10 (smul_zero2 c.opposite2 _) h.opposite2 ((h.opposite2.eq_pred_iff _).2 ?_) fun a => ?_
    · exact Struct39.smul ((h.opposite2.eq_pred_iff _).1 h.aux25.2) _
    · exact (h.pred5 h.opposite2.pred87 a).smul _
  rw [e, and_self]
  have h₁ : dist c.z (((κ • n).aux30 θ).aux11 R) ≤ 1 := by
    simpa only [h.z, fn54, hM', Real.sqrt_one, mul_one, dist_comm] using
      RFiltration.dist_aux_le_mul_sqrt_totalOf (θ := 0) one_pos (((κ • n).aux30 θ).aux11 R)
  have h₂ : dist (((κ • n).aux30 θ).aux11 R) ((κ • n).aux11 R) ≤ 1 := by
    refine ((RFiltration.lipschitzWith_one_aux _).dist_le_mul _ _).trans ?_
    rwa [RFiltration.dist_aux_eq_abs hM', NNReal.coe_one, one_mul]
  have h₃ : dist ((κ • n).aux11 R) (κ • n) = κ * dist n (n.aux11 ϱ) := by
    rw [hR, RFiltration.smul_aux_mul_eq hκ, MetricCone.dist_smul_eq_mul_dist, dist_comm]
  have h₄ := dist_triangle4 c.z (((κ • n).aux30 θ).aux11 R) ((κ • n).aux11 R) (κ • n)
  have hκ' : (0 : ℝ) < κ := by positivity
  calc dist (κ⁻¹ • c.z) n = dist (κ⁻¹ • c.z) (κ⁻¹ • κ • n) := by rw [← mul_smul, inv_mul_cancel₀ hκ, one_smul]
    _ = dist c.z (κ • n) / κ := by rw [MetricCone.dist_smul_eq_mul_dist, NNReal.coe_inv, inv_mul_eq_div]
    _ ≤ (κ * dist n (n.aux11 ϱ) + 2) / κ := by gcongr; linarith
    _ = _ := by field_simp
end OppositeRangeEq

section Sec95
variable (e : ProjLine.OppositePair M) {x : ℤ → M.F} {R : ℕ}

private theorem integralIn_and_pred_and (hx : ∀ m, IntegralIn (x m) R) : ∃ y : M.F, IntegralIn y R ∧ RFiltration.Pred64 e.z e.z' y ∧
    ∀ m t, y.step t ⊓ fn256 e m = (x m).step t ⊓ fn256 e m := by
  have int : ∀ a : ℝ, ((iccSubTheorem e).sup fun m => (x m).step a ⊓ fn256 e m) =
      (iccSubTheorem e).sup fun m => (x m).step (⌈a⌉ : ℤ) ⊓ fn256 e m := fun a => by simp only [← (hx _).1 a]
  have low : ((iccSubTheorem e).sup fun m => (x m).step (-R) ⊓ fn256 e m) = ⊤ := by
    simp only [(hx _).2.1, top_inf_eq]
    exact iccSub_sup_eq_top e
  have high : ((iccSubTheorem e).sup fun m => (x m).step (R + 1) ⊓ fn256 e m) = ⊥ := by simp [(hx _).2.2]
  have unit2 : AntiAntitoneStep fun a : ℝ => (iccSubTheorem e).sup fun m => (x m).step a ⊓ fn256 e m := by
    refine .aux166 (fun a b h => Finset.sup_mono_fun fun m _ => inf_le_inf_right _ ((x m).anti h))
      (fun a => ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => ?_⟩) ⟨-R, low⟩ ⟨R + 1, high⟩
    have : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    rw [int s, int a, this]
  refine ⟨unit2.unit2, ⟨int, low, high⟩, fun a => ?_, fun m t => ?_⟩
  · rw [AntiAntitoneStep.step_eq_step13]
    exact pred_sup2 _ fun m => inf_le_right
  rw [AntiAntitoneStep.step_eq_step13, sup_eq_mem_bot _ fun m => inf_le_right]
  split_ifs with hm
  · rfl
  · rw [eq_bot11 hm, inf_bot_eq]

theorem andStep (cs : ℤ → ProjLine.OppositePair M) (hR : ∀ m, (cs m).R ≤ R)
    (hk : ∀ m, RFiltration.Pred64 e.z e.z' (cs m).z ∧ RFiltration.Pred64 e.z e.z' (cs m).z') : ∃ c, AndStepEq e c cs := by
  obtain ⟨y, int, h6, hy⟩ := integralIn_and_pred_and e fun m => (cs m).int.mono (hR m)
  obtain ⟨y', -, ky', hy'⟩ := integralIn_and_pred_and e fun m => (cs m).integralIn2.mono (hR m)
  refine ⟨⟨y, y', R, RFiltration.opposite3 (fun a b hab => ?_) ?_, int⟩, ⟨h6, ky'⟩, fun m t => ⟨hy m t, hy' m t⟩⟩
  · refine eq418 (e.opposite2.pred_and_pred4 (h6 a) (ky' b)).2 (RFiltration.pred_bot _ _) fun m _ => ?_
    rw [inf_inf_distrib_right, hy, hy', ← inf_inf_distrib_right, (cs m).opposite2.step_eq2 hab]
  · have mean : ∀ {u : M.F}, RFiltration.Pred64 e.z e.z' u → u.average = ∑ m ∈ iccSubTheorem e, inner_ (RFiltration.indic (fn256 e m)) u := fun hu => by
      simpa [RFiltration.indic_top_eq_const, RFiltration.inner__const_eq_mul] using inner__indic_eq_sum e.opposite2.pred_top3 hu
    rw [mean h6, mean ky', ← Finset.sum_add_distrib]
    refine (Finset.sum_eq_zero fun m _ => ?_).ge
    have swap := (cs m).opposite2.pred_and_pred5 e.opposite2 (hk m).1 (hk m).2
    rw [inner__indic_eq_inner_ (hy m), inner__indic_eq_inner_ (hy' m)]
    exact pred93 (cs m).opposite2 swap.1 swap.2 m
end Sec95

def auxSubAdd (c : ProjLine.OppositePair M) (k : ℤ) : ProjLine.OppositePair M :=
  ⟨c.z.aux30 k, c.z'.aux30 (-k), c.R + k.natAbs, c.opposite2.aux30 k, c.int.aux30 k⟩

theorem pred_auxSub_and_pred {c : ProjLine.OppositePair M} {n n' : M.F} (h : RFiltration.Pred64 n n' c.z ∧ RFiltration.Pred64 n n' c.z') (k : ℤ) :
    RFiltration.Pred64 n n' (auxSubAdd c k).z ∧ RFiltration.Pred64 n n' (auxSubAdd c k).z' :=
  ⟨fun _ => h.1 _, fun _ => h.2 _⟩

end CoreLib.ModP
