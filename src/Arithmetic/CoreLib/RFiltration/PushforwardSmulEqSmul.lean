module

public import Arithmetic.CoreLib.RFiltration.InnerConstEqMul
public import Arithmetic.CoreLib.MetricCone.NrmEqNrmAnd
public import Arithmetic.CoreLib.ValLattice.ClsLeClsIff
import Arithmetic.CoreLib.RFiltration.InnerIndicEqInnerIndicOneSub

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace RFiltration
variable {L : Type*} [ValLattice L]
open MetricCone
theorem inner__indic_add_inner__indic_le_inner_ (x : RFiltration L) (S T : L) :
    inner_ (indic S) x + inner_ (indic T) x ≤ inner_ (indic (S ⊔ T)) x + inner_ (indic (S ⊓ T)) x := NSAbsZeroAbs.inner__indic_add_inner__indic_le_inner_ x S T
theorem inner__eq_integralIoi_eq_gt_inner__indic (z x : RFiltration L) : inner_ z x = integralIoiZeroStepAdd (fun S => inner_ (indic S) x) z := NSAbsZeroAbs.inner__eq_integralIoi_eq_gt_inner__indic z x
theorem inner__indic_top_eq_average (x : RFiltration L) : inner_ (indic ⊤) x = x.average := by rw [indic_top_eq_const, inner__const_eq_mul, one_mul]
theorem aux478 (S T : L) (x : RFiltration L) :
    |inner_ (indic S) x - inner_ (indic T) x| ≤ nrm x * √(ModularVal.spread S T) := NSAbsZeroAbs.aux478 S T x
theorem inner__indic_le_inner__indic (S : L) {x y : RFiltration L} (h : x ≤ y) : inner_ (indic S) x ≤ inner_ (indic S) y := NSAbsZeroAbs.inner__indic_le_inner__indic S h
theorem le263 {x y : RFiltration L} (h : x ≤ y) : x.average ≤ y.average := by simpa [inner__indic_top_eq_average] using inner__indic_le_inner__indic ⊤ h
theorem eq465 {x y : RFiltration L} (h : x ≤ y) (hm : y.average ≤ x.average) : x = y := NSAbsZeroAbs.eq465 h hm
theorem inner__indic_sub_mul_le_inner__indic (x : RFiltration L) (a : ℝ) (S : L) :
    inner_ (indic S) x - a * val S ≤ inner_ (indic (x.step a)) x - a * val (x.step a) ∧
    (inner_ (indic (x.step a)) x - a * val (x.step a) ≤ inner_ (indic S) x - a * val S → S ≤ x.step a) := NSAbsZeroAbs.inner__indic_sub_mul_le_inner__indic x a S

theorem Opposite.symm {x x' : RFiltration L} (h : Opposite x x') : Opposite x' x := (eq70 _ _).trans h
theorem Opposite.smul {x x' : RFiltration L} (h : Opposite x x') (a : ℝ≥0) : Opposite (a • x) (a • x') := smul_zero2 h a
theorem Opposite.lawOn {x x' : RFiltration L} (h : Opposite x x') : x'.lawOn = x.lawOn.map Neg.neg := NSAbsZeroAbs.lawOn_eq_map_neg h
theorem Opposite.average {x x' : RFiltration L} (h : Opposite x x') : x'.average = -x.average := NSAbsZeroAbs.average_eq_sub_average h
theorem Opposite.isCompl5 {x x' : RFiltration L} (h : Opposite x x') {a : ℝ} (ha : x.lawOn {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := NSAbsZeroAbs.isCompl_step_sub h ha
theorem Opposite.isCompl_step_iSup_mem_ioi_sub_step {x x' : RFiltration L} (h : Opposite x x') (a : ℝ) :
    IsCompl (x.step a) (⨆ b ∈ Set.Ioi (-a), x'.step b) := NSAbsZeroAbs.isCompl_step_iSup_mem h a
theorem opposite4 {x x' : RFiltration L} {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : Opposite x x' := NSAbsZeroAbs.opposite4 hD h
theorem Opposite.comp {x x' : RFiltration L} (h : Opposite x x') (φ : ℝ → ℝ) (hφ : Struct34 φ) (hφ' : Struct34 fun a => -φ (-a)) :
    Opposite (comp φ hφ x) (comp _ hφ' x') := NSAbsZeroAbs.opposite_comp h φ hφ hφ'
theorem Opposite.inner__inner__le {x x' : RFiltration L} (h : Opposite x x') (z : RFiltration L) : inner_ z x + inner_ z x' ≤ 0 := inner__add_inner__le h z
theorem Opposite.eq_pred_iff {x x' : RFiltration L} (h : Opposite x x') (z : RFiltration L) : Pred64 x x' z ↔ inner_ z x + inner_ z x' = 0 :=
  NSAbsZeroAbs.eq_pred_iff h z
theorem Opposite.pred_iff_struct {x x' : RFiltration L} (h : Opposite x x') {z : RFiltration L} : Pred64 x x' z ↔ Struct39 x x' z := h.eq_pred_iff z
theorem Opposite.pred_iff2 {x x' : RFiltration L} (h : Opposite x x') (S : L) : Pred37 x x' S ↔
    ∀ a, x.lawOn {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := NSAbsZeroAbs.pred_iff2 h S
theorem Pred37.symm {x x' : RFiltration L} {S : L} (h : Pred37 x x' S) : Pred37 x' x S := (add_comm _ _).trans h
theorem Pred64.symm {x x' z : RFiltration L} (h : Pred64 x x' z) : Pred64 x' x z := fun a => (h a).symm
theorem Opposite.pred_bot_and_pred_top_and_supClosed {x x' : RFiltration L} (h : Opposite x x') : Pred37 x x' ⊥ ∧ Pred37 x x' ⊤ ∧
    SupClosed {S | Pred37 x x' S} ∧ InfClosed {S | Pred37 x x' S} ∧
    ModularVal.absExistsZero {S | Pred37 x x' S} ⊆ {S | Pred37 x x' S} := NSAbsZeroAbs.pred_bot_and_pred_top_and_supClosed h
theorem Opposite.pred_comp {x x' : RFiltration L} (h : Opposite x x') (φ : ℝ → ℝ) (hφ : Struct34 φ) (hφ' : Struct34 fun a => -φ (-a))
    {S : L} (hS : Pred37 x x' S) : Pred37 (RFiltration.comp φ hφ x) (RFiltration.comp _ hφ' x') S := NSAbsZeroAbs.pred_comp h φ hφ hφ' hS
section Shift
variable {n n' x y z : RFiltration L} (h : Opposite n n')
include h
theorem Opposite.pred87 : Pred64 n n' n := h.pred_iff_struct.2 (struct50 h)
theorem Opposite.pred81 : Pred64 n n' n' := h.symm.pred87.symm
theorem Opposite.pred_const (c : ℝ) : Pred64 n n' (const c) :=
  (h.eq_pred_iff _).2 (by rw [inner__const_eq_mul, inner__const_eq_mul, h.average]; ring)
theorem Opposite.pred_smul6 (hx : Pred64 n n' x) (a : ℝ≥0) : Pred64 n n' (a • x) :=
  h.pred_iff_struct.2 ((h.pred_iff_struct.1 hx).smul a)
theorem Opposite.pred83 (hx : Pred64 n n' x) (hy : Pred64 n n' y) : Pred64 n n' (x ⊞₂ y) :=
  h.pred_iff_struct.2 (Struct39.box h (h.pred_iff_struct.1 hx) (h.pred_iff_struct.1 hy))
theorem Opposite.isClosedConvex_abs_pred : Convexity.IsClosedConvex {z | Pred64 n n' z} := by
  simpa only [h.pred_iff_struct] using isClosedConvex_abs_struct h
theorem Opposite.pred_smul7 (hx : Pred64 n n' x) (a : ℝ≥0) : Pred64 (a • n) (a • n') x :=
  (h.smul a).pred_iff_struct.2 ((h.pred_iff_struct.1 hx).smul8 a)
theorem Opposite.eq528 (hx : Pred64 n n' x) : x ⊞₂ n ⊞₂ n' = x := Struct39.aux340 h (h.pred_iff_struct.1 hx)
theorem Opposite.inner__eq_inner__add_inner_2 (hx : Pred64 n n' x) (hy : Pred64 n n' y) : inner_ n (x ⊞₂ y) = inner_ n x + inner_ n y :=
  Struct39.inner__eq_inner__add_inner_2 h (h.pred_iff_struct.1 hx) (h.pred_iff_struct.1 hy)
theorem Opposite.inner__add_inner__inner_ (hx : Pred64 n n' x) (hz : Pred64 n n' z) : inner_ z (x ⊞₂ n) = inner_ z x + inner_ z n :=
  Struct39.inner__add_inner__inner_ h (h.pred_iff_struct.1 hx) (h.pred_iff_struct.1 hz)
theorem Opposite.dist_dist2 (hx : Pred64 n n' x) (hy : Pred64 n n' y) : dist (x ⊞₂ n) (y ⊞₂ n) = dist x y :=
  Struct39.dist_dist2 h (h.pred_iff_struct.1 hx) (h.pred_iff_struct.1 hy)
theorem Opposite.eq463 (hx : Pred64 n n' x) (hy : Pred64 n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) :=
  Struct39.eq520 h (h.pred_iff_struct.1 hx) (h.pred_iff_struct.1 hy)
end Shift
theorem Opposite.aux340 {x x' z z' : RFiltration L} (h : Opposite x x') (hz : Pred64 x x' z) (hz' : Pred64 x x' z')
    (e : z ⊞₂ x = z' ⊞₂ x) : z = z' := by rw [← h.eq528 hz, e, h.eq528 hz']

section Sec96
variable {L' : Type*} [ValLattice L'] (f : L →o L') (fn94 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
theorem inner__le_inner__pushforward_and_nrm (x y : RFiltration L) :
    inner_ x y ≤ inner_ (pushforward f fn94 ht x) (pushforward f fn94 ht y) ∧ nrm (pushforward f fn94 ht x) = nrm x := NSAbsZeroAbs.inner__le_inner__pushforward_and_nrm f fn94 ht x y
theorem pushforward_smul_eq_smul (t : ℝ≥0) (x : RFiltration L) : pushforward f fn94 ht (t • x) = t • pushforward f fn94 ht x := pushforward_rescaleBy_eq_rescaleBy f fn94 ht t x
theorem pushforward_zero_eq_zero : pushforward f fn94 ht 0 = 0 := pushforward_const_eq_const f fn94 ht 0
theorem lipschitzWith_one_pushforward : LipschitzWith 1 (pushforward f fn94 ht) := by
  refine LipschitzWith.mk_one fun x y => (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
  have := (inner__le_inner__pushforward_and_nrm f fn94 ht x y).1
  rw [dist_pow_eq_pow_add, dist_pow_eq_pow_add, (inner__le_inner__pushforward_and_nrm f fn94 ht x y).2, (inner__le_inner__pushforward_and_nrm f fn94 ht y x).2]
  linarith
theorem dist_pushforward_eq_dist {x y : RFiltration L} (h : inner_ (pushforward f fn94 ht x) (pushforward f fn94 ht y) = inner_ x y) :
    dist (pushforward f fn94 ht x) (pushforward f fn94 ht y) = dist x y := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_pow_eq_pow_add, dist_pow_eq_pow_add, (inner__le_inner__pushforward_and_nrm f fn94 ht x y).2, (inner__le_inner__pushforward_and_nrm f fn94 ht y x).2, h]
theorem pushforward_eq_pushforward3 {x y : RFiltration L} (h : dist (pushforward f fn94 ht x) (pushforward f fn94 ht y) = dist x y) :
    pushforward f fn94 ht (x ⊞₂ y) = pushforward f fn94 ht x ⊞₂ pushforward f fn94 ht y :=
  eq312 (lipschitzWith_one_pushforward f fn94 ht) (pushforward_smul_eq_smul f fn94 ht) h
theorem pushforward_eq_pushforward (x y : RFiltration L) (h : inner_ (pushforward f fn94 ht x) (pushforward f fn94 ht y) = inner_ x y) :
    pushforward f fn94 ht (x ⊞₂ y) = pushforward f fn94 ht x ⊞₂ pushforward f fn94 ht y :=
  pushforward_eq_pushforward3 f fn94 ht (dist_pushforward_eq_dist f fn94 ht h)
theorem joint_pushforward_eq_joint {x y : RFiltration L} (h : inner_ (pushforward f fn94 ht x) (pushforward f fn94 ht y) ≤ inner_ x y) :
    joint (pushforward f fn94 ht x) (pushforward f fn94 ht y) = joint x y := NSAbsZeroAbs.joint_pushforward_eq_joint f fn94 ht h
theorem Opposite.pushforward {x x' : RFiltration L} (h : Opposite x x') (e : dist (pushforward f fn94 ht x) (pushforward f fn94 ht x') = dist x x') :
    Opposite (pushforward f fn94 ht x) (pushforward f fn94 ht x') := by
  rw [Opposite, ← pushforward_eq_pushforward3 f fn94 ht e, h, pushforward_zero_eq_zero]
variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi
theorem isometry_pushforward : Isometry (pushforward f fn94 ht) := .of_dist_eq (dist_pushforward_eq_dist2 f fn94 ht hi)
theorem joint_pushforward_eq_joint2 (x y : RFiltration L) : joint (pushforward f fn94 ht x) (pushforward f fn94 ht y) = joint x y :=
  joint_eq _ _ fun a b => by rw [joint_real_ici_eq_step, pushforward_step_eq_step, pushforward_step_eq_step, ← hi, fn94]
theorem inner__pushforward_eq_inner_2 (x y : RFiltration L) : inner_ (pushforward f fn94 ht x) (pushforward f fn94 ht y) = inner_ x y :=
  inner__eq_inner_7 (isometry_pushforward f fn94 ht hi) (pushforward_zero_eq_zero f fn94 ht) x y
theorem pushforward_eq_pushforward2 (x y : RFiltration L) : pushforward f fn94 ht (x ⊞₂ y) = pushforward f fn94 ht x ⊞₂ pushforward f fn94 ht y :=
  pushforward_eq_pushforward3 f fn94 ht (dist_pushforward_eq_dist2 f fn94 ht hi x y)
theorem range_pushforward_eq_abs_step_mem_range : Set.range (pushforward f fn94 ht) = {y | ∀ a, y.step a ∈ Set.range f} := NSAbsZeroAbs.range_pushforward_eq_abs_step_mem_range f fn94 ht hi
end Sec96
theorem dist_ofData_le_sqrt_mul_dist {L' : Type*} [ValLattice L'] (f : L →o L') (C : ℝ) (fn94 ht hb) (x y : RFiltration L) :
    dist (ofDataEqGtStepTheorem f C fn94 ht hb x) (ofDataEqGtStepTheorem f C fn94 ht hb y) ≤ √C * dist x y := NSAbsZeroAbs.dist_ofData_le_sqrt_mul_dist f C fn94 ht hb x y

instance (S : L) : Fact (⊥ ≤ S) := ⟨bot_le⟩
instance (S : L) : Fact (S ≤ ⊤) := ⟨le_top⟩
theorem lipschitzWith_one (b a : L) [Fact (b ≤ a)] : LipschitzWith 1 (eq52 b a) :=
  .mk_one fun x y => (dist_ofData_le_sqrt_mul_dist (eqLe_sup_rightSup_le b a) 1 _ _ _ x y).trans_eq (by simp)
theorem average_eq_inner__indic_sub_inner__indic (b a : L) [Fact (b ≤ a)] (x : RFiltration L) : (eq52 b a x).average = inner_ (indic a) x - inner_ (indic b) x := NSAbsZeroAbs.average_eq_inner__indic_sub_inner__indic x
theorem integral_max_sub_zero_lawOn_le_integral {x y : RFiltration L} (h : ∀ a, 0 ≤ inner_ (indic (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.lawOn ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).lawOn := NSAbsZeroAbs.integral_max_sub_zero_lawOn_le_integral h c
end RFiltration

end CoreLib
