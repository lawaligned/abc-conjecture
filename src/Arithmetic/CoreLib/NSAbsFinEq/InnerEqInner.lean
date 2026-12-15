module

public import Arithmetic.CoreLib.NSAbsFinEq.StructAndIntegralInAnd

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq
open MetricCone

structure Inner_EqInner_ {X Y : Type*} [MetricSpaceZeroMulAction X] [MetricSpace Y] [MetricCone Y] (ι : X → Y) : Prop where
  inner_ : ∀ x z, MetricCone.inner_ (ι x) (ι z) = inner_ x z

namespace Inner_EqInner_
variable {X Y : Type*} [MetricSpaceZeroMulAction X] [MetricSpace Y] [MetricCone Y] [Convexity Y] {ι : X → Y} (h : Inner_EqInner_ ι)
include h

omit [Convexity Y] in
theorem nrm_pow_eq (x : X) : MetricCone.nrm (ι x) ^ 2 = MetricSpaceZeroMulAction.inner_ x x := by rw [← inner__eq_nrm_pow2, h.inner_]

omit [Convexity Y] in
theorem nrm (x : X) : MetricCone.nrm (ι x) = nrm x := by
  rw [← sq_eq_sq₀ (zero_le_nrm _) dist_nonneg, h.nrm_pow_eq, MetricSpaceZeroMulAction.nrm_pow_eq]

omit [Convexity Y] in
theorem dist_eq_dist12 (x z : X) : dist (ι x) (ι z) = dist x z := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_pow_eq_pow_add, h.nrm_pow_eq, h.nrm_pow_eq, h.inner_, MetricSpaceZeroMulAction.dist_pow_eq_integral_pow]

omit [Convexity Y] in
theorem trivObj : ι 0 = 0 := nrm_eq_zero_iff.1 (by rw [h.nrm, NSAbsFinEq.nrm, dist_self])

theorem smul (t : ℝ≥0) (x : X) : ι (t • x) = t • ι x := by
  rw [← dist_eq_zero, ← pow_eq_zero_iff two_ne_zero, dist_pow_eq_pow_add, nrm_smul_eq_mul_nrm, mul_pow, inner__smul_eq_mul_inner_2, h.nrm_pow_eq,
    h.nrm_pow_eq, h.inner_, MetricSpaceZeroMulAction.inner__smul_eq_mul2, MetricSpaceZeroMulAction.inner__smul_eq_inner_]
  ring

theorem box (x z : X) : ι (x ⊞ z) = ι x ⊞₂ ι z := by
  have e : MetricCone.nrm (ι x ⊞₂ ι z) ^ 2 = MetricSpaceZeroMulAction.inner_ (x ⊞ z) (x ⊞ z) := by
    rw [nrm_pow_eq_nrm_pow_add_nrm, h.nrm_pow_eq, h.nrm_pow_eq, h.inner_, MetricSpaceZeroMulAction.inner_BoxEq]
  refine eq298 ((sq_le_sq₀ (zero_le_nrm _) (zero_le_nrm _)).1 (by rw [e, h.nrm_pow_eq])) ?_
  rw [e, h.inner_, h.inner_, MetricSpaceZeroMulAction.inner_BoxEq, MetricSpaceZeroMulAction.inner__eq_inner_ (x ⊞ z), MetricSpaceZeroMulAction.inner__eq_inner_ (x ⊞ z)]
  linarith [MetricSpaceZeroMulAction.inner_AddInner_ x x z, MetricSpaceZeroMulAction.inner_AddInner_ z x z, MetricSpaceZeroMulAction.inner__eq_inner_ x z]
end Inner_EqInner_

namespace ImpImp5
variable {R : UltrafilterFilterLeAtTopImp} {S : ImpImp5 R} {u : ℕ → ℕ} (P : S.d.ValLatticePlace2Cls R.U u S.lam)

theorem dist_cls_eq_dist {x z : S.eqEq23} {c c' : ℕ} {y y' : ℕ → S.A.M.F} (h : S.Struct41 y x) (h' : S.Struct41 y' z)
    (sl : S.A.Mul2 S.lam c y) (sl' : S.A.Mul2 S.lam c' y') : dist (P.cls y) (P.cls y') = dist x z := by
  have lim := P.lam3 (max c c') y y' 1 (NSIntegralIn.mul18 sl (le_max_left _ _))
    (NSIntegralIn.mul18 sl' (le_max_right _ _))
  simp only [one_smul] at lim
  exact tendsto_nhds_unique lim (h.tendsto_eq_gt_dist2 h')

theorem eq_cls : ∃ ι : S.X → RFiltration P.𝔏, Inner_EqInner_ ι ∧ (∀ x, (ι x).average2 = ι x) ∧
    ∀ (x : S.X) c y, S.Struct41 y x.1 → S.A.Mul2 S.lam c y → ι x = P.cls y := by
  have rep : ∀ x : (⋃ a, S.fn189 a), ∃ y c, S.Struct41 y x.1.1 ∧ S.A.Mul2 S.lam c y := fun x => by
    obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := one_le_and_struct x.2 x.2
    exact ⟨y, c, hy, sl⟩
  choose r c hr sl using rep
  have subLe : LipschitzWith 1 fun x => P.cls (r x) := .mk_one fun x z =>
    (dist_cls_eq_dist P (hr x) (hr z) (sl x) (sl z)).le
  have cont := (S.dense2.lipschitzWith_extend subLe).continuous
  have val : ∀ (x : S.X) c y, S.Struct41 y x.1 → S.A.Mul2 S.lam c y →
      S.dense2.extend (fun x => P.cls (r x)) x = P.cls y := fun x c y h sl' => by
    have mem := mem22 h sl'
    rw [S.dense2.extend_eq subLe.continuous ⟨x, mem⟩, ← dist_eq_zero, dist_cls_eq_dist P (hr _) h (sl _) sl', dist_self]
  refine ⟨_, ⟨fun x z => ?_⟩, fun x => ?_, val⟩
  · refine eq191 (f := fun p => MetricCone.inner_ (S.dense2.extend _ p.1) (S.dense2.extend _ p.2))
      (g := fun p => inner_ p.1 p.2) (continuous_eq_gt_inner__one.comp (cont.prodMap cont)) MetricSpaceZeroMulAction.continuous_eq_gt_inner__one
      (fun x z c y y' h h' sl sl' => ?_) x z
    simp only [val x c y h sl, val z c y' h' sl']
    exact tendsto_nhds_unique (P.lamLam c y y' sl sl') (h.tendsto_eq_gt_inner__inner_ h')
  · have mean : Continuous (RFiltration.average : RFiltration P.𝔏 → ℝ) :=
      (LipschitzWith.of_dist_le' (K := 1) fun a b => by
        rw [one_mul, Real.dist_eq, ← sq_le_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, RFiltration.dist_pow_eq_dist_average_pow_add P.v.totalOf_eq_one a b]
        exact le_add_of_nonneg_left (sq_nonneg _)).continuous
    have zero : (S.dense2.extend (fun x => P.cls (r x)) x).average = 0 := by
      refine eq185 (mean.comp cont) (g := fun _ => 0) continuous_const (fun x c y h sl => ?_) x
      rw [Function.comp, val x c y h sl]
      exact tendsto_nhds_unique (P.lamTendstoEq c y sl) h.1.mean.tendsto_div_nhds_zero
    rw [RFiltration.average2, zero, neg_zero, RFiltration.aux_zero_eq2]
end ImpImp5

end CoreLib.NSAbsFinEq
