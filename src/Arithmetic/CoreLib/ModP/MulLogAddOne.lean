module

public import Arithmetic.CoreLib.ModP.BoxAddOne
public import Arithmetic.CoreLib.ModP.DistCondProjSmulOfRVOfExistsAbs
import Arithmetic.CoreLib.ModP.AddOneMulLam

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone

def Sc.field13 (s : Sc) (κ : ℕ) : ℕ := ⌈s.t ^ κ⌉₊

variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n C₀ : ℕ} (hA : Struct65 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem predImp_eq_gt_addOne_of_exists_abs (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ) : ∃ C' : ℕ, ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logDefFilter n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    PredImpExistsIsRatAdd d 𝒮 (fun p => (𝒮 p).T.addOne2 j α) (z / 2 + s.logDefFilter n C₀) ε₁ D₁ →
    PredImpExistsIsRatAdd d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expDivTheorem z)) ε₂ D₂ →
    s.field13 κ * (ε₁ + ε₂) ≤ √(logRatio s.invPow) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    PredImpExistsIsRatAdd d 𝒮 (fun p => (𝒮 p).T.addOne2 j (α - 1 / s.field13 κ)) z
      (ε₁ + ε₂ + 2 * s.invPow * √(logRatio s.invPow) / s.field13 κ + s.invPowDefDef (κ + 5))
      (D₁ + D₂ + s.fn75 * Real.log (expDivTheorem z) + s.lam ^ C') := by
  obtain ⟨C', h⟩ := NSImpImp2.predImp_eq_gt_addOne (n := n) hA h₀ C₁ κ
  refine ⟨C', ?_⟩
  filter_upwards [h, NSImpImp2.le_pow_and_pow (κ := κ) (by omega)] with s h ⟨h₁, _, h₂⟩ 𝒮 j hj using h 𝒮 j (s.field13 κ) hj h₁ h₂
omit hA in
theorem predImp_eq_gt_invPow {j a c : ℕ} (hj : j ≤ n) (h : OmegaImpPredImpAbs d n C₀ j (a + 1) c) (hA : Struct65 d C) : ∀ᶠ s : Sc in abs5,
    ∀ (𝒮 : fn2 A n C₀ s) (z : ℝ), s.logDefFilter n C₀ ≤ z → z ≤ 30 * s.logDefFilter n C₀ →
    PredImpExistsIsRatAdd d 𝒮 (fun p => (𝒮 p).T.G j) z (s.invPowDefDef a) (s.lam ^ c) := by
  filter_upwards [h, NSImpImp2.predImp_of_abs_omega (n := n) hA h₀, Pred45.fn218 n (C₀ := C₀) (by omega),
    le_logDef_and_logDef_le_add_mul n (C₀ := C₀) (by omega), mul_pow_mul_invPow_add_one_le 2 0 a, mul_lamInv_one_le_invPow 1 (a + 1), zero_lt_invPow_and_antitone_invPow_and, le254 1, le269 1]
    with s h h6 fn218 ⟨hΔ, _, hbase⟩ h8 hti ⟨pos, _⟩ ht tendstoAtTop 𝒮 z hz hz'
  have hL := pred_toInt (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.eqEq16 n C₀ := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := C₀) tendstoAtTop])) (one_le_pow₀ tendstoAtTop)) hbase
  have size : Real.exp z ≤ s.fn65 n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.logDefFilter n C₀) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.eqEq16 n C₀ : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.logDefFilter, Real.exp_log (by linarith)]
      _ ≤ (s.eqEq16 n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := h 𝒮 _ (fn218 z _ hz hL) fun ω => (abs_toInt_abs_le (by linarith) 0 ω).trans size
  rw [pow_zero, mul_one] at h8
  exact h6 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.eqvIs3 j hj).eqv, (𝒮 p).T.field126 j hj⟩) hz hL hy hl
    (by linarith [pos (a + 1)]) (by linarith)
theorem mulLog_add_one (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ,
    OmegaImpPredImpAbs d n C₀ (j + 1) a c → MulLogDefLeImpLe d n C₀ C₁ j a c → MulLogDefLeImpLe d n C₀ C₁ (j + 1) a' C' := by
  refine ⟨a' + 3 + 6, fun c => ?_⟩
  obtain ⟨c', x2⟩ := predImp_eq_gt_addOne_of_exists_abs (n := n) hA h₀ C₁ (κ := a' + 3) (by omega)
  obtain ⟨M, hM⟩ := NSImpImp2.add_one_mul_lam n h₀ C₁ c c'
  refine ⟨M + 1, fun x3 hT => ?_⟩
  filter_upwards [x2, hM, hT, predImp_eq_gt_invPow h₀ hj x3 hA, NSImpImp2.mul_le_div_pow C₁, NSImpImp2.le_pow_and_pow (κ := a' + 3) (by omega),
    NSImpImp2.mul_mulMul_add_invPow (Nat.zero_lt_of_lt hj) (a' + 3), NSImpImp2.mul_one_div_le a', NSImpImp2.zero_le_one_add_div_sqrt_mul, NSImpImp2.zero_invPow_lam, zero_lt_invPow_and_antitone_invPow_and,
    le_logDef_and_logDef_le_add_mul n (C₀ := C₀) (by omega), aux494]
    with s x2 ⟨hB, hM⟩ hT hbase h6 ⟨_, hk, hk'⟩ x4 eqOptionFin ⟨σ, _⟩ hw ⟨pos, _⟩ ⟨hΔ, _⟩ ⟨ht, x5, _⟩ 𝒮 z hz hzJ
  change 0 ≤ s.fn75 at σ
  change s.t ^ (a' + 3) ≤ s.field13 (a' + 3) at hk
  change (s.field13 (a' + 3) : ℝ) ≤ _ at hk'
  set k : ℝ := (s.field13 (a' + 3) : ℝ)
  have hk₀ : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hN : ∀ r ≤ ⌊5 * s.t⌋₊, (r : ℝ) ≤ 5 * s.t := fun r hr =>
    (Nat.cast_le.2 hr).trans (Nat.floor_le (by linarith))
  have h8 : ∀ m, 0 ≤ s.lam ^ m := fun m => pow_nonneg (by linarith) m
  have hn : 0 ≤ s.fn75 * (n * (s.logDefFilter n C₀ + 1)) := mul_nonneg σ (mul_nonneg n.cast_nonneg (by linarith))
  have unit : 0 ≤ s.invPowDefDef (a' + 3 + 6) + 2 * s.invPow * √(logRatio s.invPow) / k + s.invPowDefDef (a' + 3 + 5) := by
    have := hw.pos
    have := pos (a' + 3 + 6)
    have := pos (a' + 3 + 5)
    positivity
  let P : ℕ → ℝ → ℝ → Prop := fun r α z => PredImpExistsIsRatAdd d 𝒮 (fun p => (𝒮 p).T.addOne2 j α) z (NSImpImp2.mulMul s (a' + 3) k r)
    (s.fn75 * (j + 1) * z + (r + 1) * s.lam ^ M)
  have base : ∀ r z, 10 * s.logDefFilter n C₀ ≤ z → z ≤ 30 * s.logDefFilter n C₀ → P r 1 z := fun r z h₁ h₂ => by
    simp only [P, NSImpImp2.addOne_one_eq_add]
    refine NSImpImp2.predImp17 (hbase 𝒮 z (by linarith) h₂) (le_add_of_nonneg_right (by positivity)) ?_
    have : 0 ≤ s.fn75 * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
    linarith [h8 c', mul_nonneg r.cast_nonneg (h8 M)]
  have step : ∀ r < ⌊5 * s.t⌋₊, ∀ α z, 30 * s.logDefFilter n C₀ ≤ z → z ≤ C₁ * s.J → 1 - r * (1 / k) ≤ α → α ≤ 1 →
      P r α (z / 2 + s.logDefFilter n C₀) → P (r + 1) (α - 1 / k) z := fun r hr α z h₁ h₂ a₁ a₂ H => by
    have hr' := hN r hr.le
    obtain ⟨-, q₁, q₂⟩ := NSImpImp2.one_le_expDiv_and (show 0 ≤ z by linarith)
    have q₀ : 0 ≤ Real.log (expDivTheorem z) := Real.log_natCast_nonneg _
    have fn230 := (eqOptionFin k r hk r.cast_nonneg hr').1
    have x6 := (hM j (z - Real.log (expDivTheorem z)) 0 (by linarith) (by linarith) (by linarith) (by linarith)).2
    refine NSImpImp2.predImp17 (x2 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) a₂ H
      (hT 𝒮 _ (by linarith) (by linarith)) (x4 k r hk₀ hk' hr')
      (hM _ _ r hj' (by linarith) (by linarith) hr').2 (by linarith [h8 c'])) (le_of_eq ?_) ?_
    · simp only [NSImpImp2.mulMul, Nat.cast_succ]
      ring
    · have := mul_le_mul_of_nonneg_left (NSImpImp2.add_one_mul_div (Δ := s.logDefFilter n C₀) j.cast_nonneg hj'
        (by linarith) q₁ q₂) σ
      push_cast
      linarith
  obtain ⟨α, hα, hα', H⟩ := NSImpImp2.one_sub_mul_le (by linarith) (by positivity) base step _ le_rfl z hz hzJ
    (hzJ.trans (h6.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  intro L hL
  obtain ⟨y, hy, hl⟩ := H L hL
  obtain ⟨fn230, fin⟩ := eqOptionFin k _ hk (Nat.cast_nonneg _) (hN _ le_rfl)
  have hw₀ : 0 ≤ ⌊5 * s.t⌋₊ * (1 / k) * √(logRatio s.invPow) := by positivity
  refine ⟨y, hy.mono le_rfl ?_, AlmostAll.mono hl (by linarith) fun p hp E hE => ?_⟩
  · push_cast
    linarith [(hM 0 z _ n.cast_nonneg (by linarith) hzJ (hN _ le_rfl)).1]
  · have e := NSImpImp2.dist_addOne_add_one (𝒮 p).T hj ⟨by linarith, hα'⟩ hE.1
    rw [← (𝒮 p).dist_eq_dist9] at e
    refine (dist_triangle _ _ _).trans ((add_le_add (hp E hE) e.le).trans (le_trans ?_ fin))
    gcongr
    linarith
set_option linter.unusedSectionVars false in
theorem mulLog_zero (C₁ : ℝ) (a : ℕ) : MulLogDefLeImpLe d n C₀ C₁ 0 a 0 := by
  filter_upwards [zero_lt_invPow_and_antitone_invPow_and, le254 0] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.trivObj hA).mono (by linarith) (by simp), AlmostAll.aux255 (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.zeroEqZero E hE.1, Struct63.zero_eq_zero30]
  exact ((pushforwardEq_average_eq_average p.1 0).2.trans nrm_zero_eq_zero).trans_le (pos a).le

end CoreLib.ModP
