module

public import Arithmetic.CoreLib.ModP.IsUniformPairedImpEqGt
import Arithmetic.CoreLib.ModP.IndepPaired
import Arithmetic.CoreLib.ModP.Lemmas11

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.EqEq
open MetricCone NSPred10
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {n : ℕ} {η l : ℝ}

theorem field_eq_toNNReal (x y : OmegaImpZMod W n) {α : ℝ} (hα : 0 ≤ α) (E : Omega → ZMod (p ^ n)) :
    field6 α (x E) (y E) = fn199 x y α.toNNReal E := by
  lift α to ℝ≥0 using hα
  rw [field6, fn199, Real.toNNReal_coe]
  rfl
theorem one_eq13 (x y : OmegaImpZMod W n) : fn199 x y 1 = y := funext fun E => by simp [fn199]

theorem aux382 {E : Omega → ZMod (p ^ n)} (hE : IsUniform E) : ∃ E' : Omega → ZMod (p ^ n), IsUniform (paired E E') :=
  let ⟨E', u, ind⟩ := isUniform_and_indep_of_exists_omega (ZMod (p ^ n)) hE.1
  ⟨E', isUniform_paired_iff_isUniform.2 ⟨hE, u, ind.symm⟩⟩

variable [W.IsDense] {D : ImpGeZeroImpOmega W}
theorem pred_zero8 (D : ImpGeZeroImpOmega W) (hp : 3 ≤ p) : Pred42 (0 : W.M.F) := by
  obtain ⟨E, -, -, hE, -⟩ := disjoint_and_isUniform_and_oneEq (Empty → ZMod p) ∅
  simpa [bigSum] using D.pred_pred_pred_pred hp (E := fun α ω => E ω α) hE (fun _ => 0) fun α => α.elim

theorem nrm_eq_add_pow {x y : OmegaImpZMod W n} (hx : EqvIsUniformImp x) (hy : Eqv y) {E₁ E₂ : Omega → ZMod (p ^ n)} (hE : IsUniform (paired E₁ E₂))
    (s : ℤ) : nrm (x (addMul E₁ E₂ s) ⊞₂ y E₂) ^ 2 = nrm (x E₁) ^ 2 + nrm (y E₂) ^ 2 := by
  obtain ⟨u₁, powMulAddPowAdd, ind⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hE s)
  rw [nrm_pow_eq_nrm_pow_add_nrm, inner__eq_zero8 ind (hx.inPolar _ u₁) (hx.eqv.dependsOnRV u₁) (hy.dependsOnRV powMulAddPowAdd),
    nrm_eq_nrm2 hx.eqv u₁ (isUniform_paired_iff_isUniform.1 hE).1, mul_zero, add_zero]

variable (T : Zero3 D n η l) {j : ℕ}

theorem pred55 (hp : 3 ≤ p) (hj : j ≤ n) {E : Omega → ZMod (p ^ n)} (hE : IsUniform E) : Pred42 (T.G j E) := by
  obtain _ | j := j
  · exact T.zeroEqZero E ▸ pred_zero8 D hp
  · obtain ⟨E', x2⟩ := aux382 hE
    exact one_eq13 (T.G j) (T.G (j + 1)) ▸ (T.pred_pred_pred_pred j hj 1 le_rfl E E' x2).1

variable (hj : j < n)
include hj

omit [W.IsDense] in
theorem one15 (h : Struct39 p η l) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {E : Omega → ZMod (p ^ n)} (hE : IsUniform E) :
    Pred42 (field6 α (T.G j E) (T.G (j + 1) E)) ∧ nrm (field6 α (T.G j E) (T.G (j + 1) E)) ^ 2 ≤ (j + 1) * logRatio η ∧
      dist (field6 α (T.G j E) (T.G (j + 1) E)) (T.G (j + 1) E) ^ 2 = (1 - α) ^ 2 * logRatio η := by
  have le : α.toNNReal ≤ 1 := Real.toNNReal_le_one.2 hα.2
  have w₀ : 0 ≤ logRatio η := by linarith [h.logRatio_le.1, h.zeroLt6]
  obtain ⟨E', x2⟩ := aux382 hE
  have self := T.field134 j hj _ le _ le E hE
  have top := T.field134 j hj _ le 1 le_rfl E hE
  rw [inner__eq_nrm_pow2, Real.coe_toNNReal _ hα.1] at self
  rw [one_eq13, Real.coe_toNNReal _ hα.1, NNReal.coe_one] at top
  rw [field_eq_toNNReal _ _ hα.1, dist_pow_eq_pow_add, self, top, (T.inner_OfRV (j + 1) hj E hE).2]
  refine ⟨(T.pred_pred_pred_pred j hj _ le E E' x2).1, mul_le_mul_of_nonneg_right ?_ w₀, ?_⟩
  · nlinarith [hα.1, hα.2]
  · push_cast
    ring

variable {E₁ E₂ : Omega → ZMod (p ^ n)} (hE : IsUniform (paired E₁ E₂))
include hE

omit [W.IsDense] in
theorem field163 (hp : 7 ≤ p) {r : OmegaImpZMod W n} (hr : r = T.f j ∨ r = T.G (j + 1)) :
    let x := fun v : Fin 3 => l.toNNReal • r (addMul E₁ E₂ (zeroDefGe v)) ⊞₂ l.toNNReal • T.G j E₂
    let u := eqGt5 p (fun v => (zeroDefGe v : ℤ)) x 6
    InPolar u ∧ zero3 W (mulSubDiv η l) u = T.q j (addMul E₁ E₂ 6) ⊞₂ upperEndToNNRealDefToNNGe η l • T.G j E₂ ∧
    ∀ {Δ : Type} (Z : Omega → Δ) (y : Fin 3 → W.M.F), Indep (paired E₁ E₂) Z → (∀ v, DependsOnRV Z (y v)) →
      eqGt5 p (fun v => (zeroDefGe v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ eqGt5 p (fun v => (zeroDefGe v : ℤ)) y 6 := by
  intro x u
  have shift : IsUniformPairedImpEqGt r (T.G j) := by
    rcases hr with rfl | rfl
    exacts [T.eq77 j hj, T.ltIsUniformPairedImp j hj]
  have label : ∀ v, fn225 (OmegaImpZMod.mul l.toNNReal r) (OmegaImpZMod.mul l.toNNReal (T.G j)) E₁ E₂ (fn144 p (zeroDefGe v)) = x v := fun v =>
    (shift.smul l.toNNReal).eq_addMul2 hE _
  have absEqZeroAdd : fn144 p 6 = (6 : ZMod p) := by simp [fn144]
  obtain ⟨split, inPolar, cut⟩ := T.field149 j hj r hr E₁ E₂ hE
  have hu := eqGt_eq_eqGt11 label 6
  refine ⟨?_, ?_, fun Z y eqGt5 hy => ?_⟩
  · rwa [← eq_gt_zeroDef_eq, ← absEqZeroAdd, ← hu] at inPolar
  · rwa [← eq_gt_zeroDef_eq, ← absEqZeroAdd, ← hu, IsUniformPairedImpEqGt.eq_addMul2 (T.ltIsUniformPaired2 j hj) hE] at cut
  · have ext := (injective_eq (injective_eq_gt_zeroDef hp)).extend_apply y fun _ => 0
    rw [eqGt_eq_eqGt11 (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label v) (ext v), eqGt_eq_eqGt11 ext]
    refine (split Z _ _ _ eqGt5 fun v fn94 => ?_).trans (congrArg (· ⊞₂ _) hu.symm)
    obtain ⟨i, rfl⟩ : ∃ i, fn144 p (zeroDefGe i) = v := by simpa [fn6] using fn94
    exact (ext i).symm ▸ hy i

variable {k : ℕ} {c : Fin k → ℤ} (hk : 3 ≤ k) (hc : Function.Injective fun i => (c i : ZMod p))
include hk hc

theorem field107 (h : Struct39 p η l) {α : ℝ} (hα : 2 * Real.exp (logRatio η) / k ≤ α) (hα₁ : α ≤ 1) (s : ℤ) :
    let x := fun v : Fin k =>
      toNNRealDefAddMul η l • (field6 α (T.G j (addMul E₁ E₂ (c v))) (T.G (j + 1) (addMul E₁ E₂ (c v))) ⊞₂ T.G j E₂)
    (∀ v, (k * nrm (x v)) ^ 2 - nrm (eqGt5 p c x s) ^ 2 ≤ 2 * k * lo η l * (upperEnd η l - lo η l)) ∧
    dist (((k : ℝ≥0) * toNNRealDefAddMul η l)⁻¹ • eqGt5 p c x s)
      (field6 (α - 1 / k) (T.G j (addMul E₁ E₂ s)) (T.G (j + 1) (addMul E₁ E₂ s)) ⊞₂
        field6 (1 / k) (T.G j E₂) (T.G (j + 1) E₂)) ≤ η * √(2 * logRatio η) / k := by
  intro x
  have k₃ : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k₀ : (0 : ℝ) < k := by linarith
  have h6 : 0 ≤ lo η l := mul_nonneg (by linarith [h.field51]) (by linarith [h.ltOneDiv])
  have h8 : lo η l ≤ upperEnd η l := by rw [lo, upperEnd]; nlinarith [h.zeroLt6, h.field51]
  have inv : 1 / k ≤ α := by
    refine le_trans (div_le_div_of_nonneg_right ?_ k₀.le) hα
    linarith [Real.one_le_exp (show 0 ≤ logRatio η by linarith [h.logRatio_le.1, h.zeroLt6])]
  have inv₀ : (0 : ℝ) ≤ 1 / k := by positivity
  lift α to ℝ≥0 using inv₀.trans inv
  have le : α ≤ 1 := by exact_mod_cast hα₁
  have coe_inv : (1 / k : ℝ) = ((k : ℝ≥0)⁻¹ : ℝ≥0) := by simp
  have inv' : (k : ℝ≥0)⁻¹ ≤ α := by rwa [coe_inv, NNReal.coe_le_coe] at inv
  obtain ⟨eqvIsEqvIsEqvIs, -, -⟩ := T.field142 j hj α le
  have low := T.eqvIs3 j hj.le
  have label : ∀ t, fn225 (fn199 (T.G j) (T.G (j + 1)) α) (T.G j) E₁ E₂ (fn144 p t) =
      fn199 (T.G j) (T.G (j + 1)) α (addMul E₁ E₂ t) ⊞₂ T.G j E₂ := IsUniformPairedImpEqGt.eq_addMul2 (T.field148 j hj α le) hE
  have hx : ∀ v, x v = toNNRealDefAddMul η l • (fn199 (T.G j) (T.G (j + 1)) α (addMul E₁ E₂ (c v)) ⊞₂ T.G j E₂) := fun v => by
    simp only [x, field_eq_toNNReal _ _ α.coe_nonneg, Real.toNNReal_coe]
  obtain ⟨norm, -, imp2⟩ := T.geZero2 j hj α le (fn6 p c) E₁ E₂ (fn144 p s) hE
    (by rw [card_onePoint_zMod_eq_add_one hc, mul_comm (k : ℝ)]; exact (div_le_iff₀ k₀).1 hα)
  rw [← eqGt_eq_eqGt11 (z := x) fun v => by rw [hx, label]; rfl, card_onePoint_zMod_eq_add_one hc] at norm imp2
  refine ⟨fun v => ?_, ?_⟩
  · have statement_eq : nrm (x v) ^ 2 = nrm ((lo η l).toNNReal •
        fn225 (fn199 (T.G j) (T.G (j + 1)) α) (T.G j) E₁ E₂ (fn144 p s)) ^ 2 := by
      rw [hx, label, nrm_smul_eq_mul_nrm, nrm_smul_eq_mul_nrm, mul_pow, mul_pow, nrm_eq_add_pow eqvIsEqvIsEqvIs low.eqv hE, nrm_eq_add_pow eqvIsEqvIsEqvIs low.eqv hE, toNNRealDefAddMul]
    have field32 : 0 ≤ 2 * k * lo η l * (upperEnd η l - lo η l) := by have := sub_nonneg.2 h8; positivity
    rw [mul_pow, statement_eq, norm]
    nlinarith [mul_le_mul_of_nonneg_left hα₁ field32, pow_le_pow_left₀ h6 h8 2]
  · obtain ⟨x3, -, -⟩ := T.field142 j hj (α - (k : ℝ≥0)⁻¹) (tsub_le_self.trans le)
    obtain ⟨x4, -, above⟩ := T.field142 j hj (k : ℝ≥0)⁻¹ (inv'.trans le)
    have shift := IsUniformPairedImpEqGt.trans (T.field148 j hj _ (tsub_le_self.trans le)) x3.eqv low x4.eqv above
    rw [shift.eq_addMul2 hE] at imp2
    rwa [coe_inv, ← NNReal.coe_sub inv', field_eq_toNNReal _ _ (NNReal.coe_nonneg _), field_eq_toNNReal _ _ (NNReal.coe_nonneg _),
      Real.toNNReal_coe, Real.toNNReal_coe]

omit [W.IsDense] in
theorem field109 (s : ℤ) : dist (eqGt5 p c (fun v => T.q j (addMul E₁ E₂ (c v)) ⊞₂ upperEndToNNRealDefToNNGe η l • T.G j E₂) s)
    ((k : ℝ≥0) • (T.q j (addMul E₁ E₂ s) ⊞₂ upperEndToNNRealDefToNNGe η l • T.G j E₂)) ≤ 7 * l * √(logRatio η) := by
  have label := IsUniformPairedImpEqGt.eq_addMul2 (y := OmegaImpZMod.mul (upperEndToNNRealDef η l) (T.G j)) (T.ltIsUniformPaired2 j hj) hE
  have imp2 := T.field140 j hj (fn6 p c) E₁ E₂ (fn144 p s) hE ((card_onePoint_zMod_eq_add_one hc).symm ▸ hk)
  dsimp only at imp2
  rwa [← eqGt_eq_eqGt11 fun v => label (c v), card_onePoint_zMod_eq_add_one hc, label] at imp2

end CoreLib.ModP.EqEq
