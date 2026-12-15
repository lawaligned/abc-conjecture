module

public import Arithmetic.CoreLib.NSAbsFinEq.InjectiveZeroOne
public import Arithmetic.CoreLib.NSAbsFinEq.SumMemNrmFrobLimit

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq.NSEqFrobLimit
open MetricCone CoreLib.ModP
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem eq_frobLimit_zeroOne_infty (x y z : M.F) : fn103 p x y z = frobLimitImageExtend p (zeroOnePointOneOnePoint K) ![x, y, z] OnePoint.infty := by
  classical
  have nodes : Finset.univ.image (zeroOnePointOneOnePoint K) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    simp [Fin.univ_succ, zeroOnePointOneOnePoint]
  rw [fn103, frobLimitImageExtend, nodes]
  refine frobLimit_eq_frobLimit2 p _ _ _ _ fun v fn94 => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (nodes ▸ fn94)
  rw [injective_zeroOne2.extend_apply]
  fin_cases i <;> simp [zeroOnePointOneOnePoint]

theorem nrm_frobLimit_zeroOne_eq_nrm (hM : M.totalOf = 1) (x y z : M.F) (s : OnePoint K) :
    MetricCone.nrm (frobLimitImageExtend p (zeroOnePointOneOnePoint K) ![x, y, z] s) = MetricCone.nrm (fn103 p x y z) := by
  rw [eq_frobLimit_zeroOne_infty, nrm_frobLimit_eq_nrm2 hM p injective_zeroOne2 _ s]

theorem smul_eq_smul28 (W : FieldSystem K) (g : RenamingGroup) (x y z : W.M.F) : g • fn103 p x y z = fn103 p (g • x) (g • y) (g • z) := by
  rw [eq_frobLimit_zeroOne_infty, eq_frobLimit_zeroOne_infty, smul_frobLimit_eq_frobLimit_eq_gt_smul p W g injective_zeroOne2]
  congr 1
  funext v
  fin_cases v <;> rfl

theorem zero_eq_zero25 : fn103 p (0 : M.F) 0 0 = 0 := by
  simp only [fn103, ite_self, frobLimit_eq_gt_zero]

theorem smul_eq_add_smul {n n' x y z : M.F} (hn : RFiltration.Opposite n n') (hx : RFiltration.Pred64 n n' x) (hy : RFiltration.Pred64 n n' y)
    (hz : RFiltration.Pred64 n n' z) (a b c : ℝ≥0) :
    fn103 p (x ⊞₂ a • n) (y ⊞₂ b • n) (z ⊞₂ c • n) = fn103 p x y z ⊞₂ (a + b + c) • n := by
  classical
  have one : ((1 : K) : OnePoint K) ≠ (0 : K) := by simp
  have keep := frobLimit_eq_gt_smul p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty hn
    (fun v _ => by split_ifs <;> assumption) fun v => if v = (0 : K) then a else if v = (1 : K) then b else c
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)] at keep
  simp only [one, OnePoint.infty_ne_coe, ite_true, ite_false, ← add_assoc] at keep
  rw [fn103, fn103]
  convert keep using 3 with v
  split_ifs <;> rfl

theorem eq_ge_zero_smul_ge_zero_smul {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : RFiltration.Opposite x₁ y₁) (o₂ : RFiltration.Opposite x₂ y₂) (o1 : RFiltration.Opposite x₃ y₃)
    (p3 : RFiltration.Pred64 x₂ y₂ x₁) (p4 : RFiltration.Pred64 x₃ y₃ x₁) (p5 : RFiltration.Pred64 x₃ y₃ x₂) :
    fn103 p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂) = (2 : ℝ≥0) • x₁ ⊞₂ (2 : ℝ≥0) • x₂ ⊞₂ (2 : ℝ≥0) • x₃ := by
  have zero : ∀ {n n' : M.F}, RFiltration.Opposite n n' → RFiltration.Pred64 n n' 0 := fun h => h.pred_iff_struct.2 (struct_zero3 _ _)
  have e₁ := smul_eq_add_smul p o₁ (zero o₁) (zero o₁) (zero o₁) 1 0 1
  have e₂ := smul_eq_add_smul p o₂ p3 (zero o₂) p3 0 1 1
  have e₃ := smul_eq_add_smul p o1 p4 p5 (o1.pred83 p4 p5) 1 1 0
  simp only [one_smul, MetricCone.zero_ge_zero_smul, zero_eq, zero_eq10, zero_eq_zero25, add_zero, zero_add, one_add_one_eq_two]
    at e₁ e₂ e₃
  rw [e₃, e₂, e₁]

theorem nrm_pow_eq_mul_nrm_pow_add {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : RFiltration.Opposite x₁ y₁) (o₂ : RFiltration.Opposite x₂ y₂) (o1 : RFiltration.Opposite x₃ y₃)
    (p3 : RFiltration.Pred64 x₂ y₂ x₁) (p4 : RFiltration.Pred64 x₃ y₃ x₁) (p5 : RFiltration.Pred64 x₃ y₃ x₂)
    (i₁₂ : MetricCone.inner_ x₁ x₂ = 0) (h6 : MetricCone.inner_ x₃ x₁ = 0) (h8 : MetricCone.inner_ x₃ x₂ = 0) :
    MetricCone.nrm (fn103 p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂)) ^ 2 =
      4 * (MetricCone.nrm x₁ ^ 2 + MetricCone.nrm x₂ ^ 2 + MetricCone.nrm x₃ ^ 2) := by
  rw [eq_ge_zero_smul_ge_zero_smul p o₁ o₂ o1 p3 p4 p5, ← smul_eq_smul, ← smul_eq_smul, nrm_smul_eq_mul_nrm, mul_pow, nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq_nrm_pow_add_nrm,
    MetricCone.inner__eq_inner_ _ x₃, o1.inner__eq_inner__add_inner_2 p4 p5, i₁₂, h6, h8]
  push_cast
  ring

end CoreLib.NSAbsFinEq.NSEqFrobLimit
