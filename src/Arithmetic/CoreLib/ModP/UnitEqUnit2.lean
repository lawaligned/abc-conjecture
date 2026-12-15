module

public import Arithmetic.CoreLib.ModP.StepEqTopOrStep
public import Arithmetic.CoreLib.ProjLine.DimOfEqDimOf

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSEq10
open MetricCone Convexity
variable {K : Type} [Field K] {M N : FinSystem.{0} K} (c : ProjLine.OppositePair M)

theorem pred_unit2 (x : M.F) : RFiltration.Pred64 c.z c.z' (c.eq54.unit2 x) := fun _ => c.pred_unit4 _
theorem unit_eq3 {x : M.F} (h : RFiltration.Pred64 c.z c.z' x) : c.eq54.unit2 x = x :=
  RFiltration.ext (funext fun a => c.unit_eq7 (h a))

theorem pred_smul2 {x : M.F} {B : ℝ} (hx : RFiltration.Eq5 x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0) (hΛ : 2 * B ≤ Λ) :
    RFiltration.Pred64 c.z c.z' (x ⊞₂ Λ • c.z) := fun s => by
  have pos : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  obtain ⟨low, high⟩ := step_add_le_step_and_step_le hx (Λ • c.z) s
  rw [RFiltration.smul_step_step h₀] at low high
  refine pred15 c.opposite2 fun a => ?_
  rw [c.int.1 a]
  rcases le_or_gt ⌈a⌉ ⌈(s - B) / Λ⌉ with le | lt
  · rw [c.int.1] at high
    exact .inl (high.trans (c.z.anti (Int.cast_le.2 le)))
  · refine .inr ((c.z.anti ?_).trans low)
    have h₁ : ((⌈(s - B) / Λ⌉ + 1 : ℤ) : ℝ) ≤ ⌈a⌉ := Int.cast_le.2 lt
    have h₂ := Int.le_ceil ((s - B) / Λ)
    have h₃ : (s + B) / Λ ≤ (s - B) / Λ + 1 := by
      rw [div_add_one pos.ne']
      exact div_le_div_of_nonneg_right (by linarith) pos.le
    push_cast at h₁
    linarith

theorem unit_smul_eq_smul2 {x : M.F} {B : ℝ} (hx : RFiltration.Eq5 x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0) (hΛ : 2 * B ≤ Λ) :
    c.eq54.unit2 x ⊞₂ Λ • c.z = x ⊞₂ Λ • c.z := by
  have fix : c.eq54.unit2 (Λ • c.z) = Λ • c.z := by rw [c.eq54.unit_smul_eq_smul_unit, unit_eq3 c c.opposite2.pred87]
  rw [← unit_eq3 c (pred_smul2 c hx h₀ hΛ), c.eq54.unit_eq_unit8, fix]
  rw [fix, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, c.inner__unit_eq_inner_8]

theorem unit_eq_unit13 (d : FinSystem.FintypeSubImp M N) (hd : RFiltration.Opposite (d.unit2 c.z) (d.unit2 c.z')) {x : M.F} {B : ℝ≥0}
    (hx : RFiltration.Eq5 x B) (hip : inner_ (d.unit2 x) (d.unit2 c.z) = inner_ x c.z)
    (hk : RFiltration.Pred64 (d.unit2 c.z) (d.unit2 c.z') (d.unit2 x)) : d.unit2 (c.eq54.unit2 x) = d.unit2 x := by
  obtain ⟨aux25, h6, -⟩ := pred_unit_and_inner_ d hd (pred_unit2 c x)
  have box : ∀ (Λ : ℝ≥0) {y}, inner_ (d.unit2 y) (d.unit2 c.z) = inner_ y c.z →
      d.unit2 (y ⊞₂ Λ • c.z) = d.unit2 y ⊞₂ Λ • d.unit2 c.z := fun Λ y hy => by
    rw [d.unit_eq_unit8, d.unit_smul_eq_smul_unit]
    rw [d.unit_smul_eq_smul_unit, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, hy]
  refine (hd.smul (2 * B + 1)).aux340 (hd.pred_smul7 aux25 _) (hd.pred_smul7 hk _) ?_
  rw [← box _ hip, ← box _ h6, unit_smul_eq_smul2 c hx (by positivity) (by push_cast; linarith)]

theorem unit_eq_unit17 (d : FinSystem.FintypeSubImp M N) (hd : RFiltration.Opposite (d.unit2 c.z) (d.unit2 c.z')) {x : M.F}
    (hip : inner_ (d.unit2 x) (d.unit2 c.z) ≤ inner_ x c.z) (hk : RFiltration.Pred64 (d.unit2 c.z) (d.unit2 c.z') (d.unit2 x)) :
    d.unit2 (c.eq54.unit2 x) = d.unit2 x := by
  have clip : ∀ A : ℝ≥0, d.unit2 (c.eq54.unit2 (x.aux11 A)) = d.unit2 (x.aux11 A) := fun A => by
    refine unit_eq_unit13 c d hd (RFiltration.aux323 x A) ?_ (((stepEq_aux A x).eq54 d).pred5 hd hk)
    rw [inner__eq_inner_, inner__eq_inner_ (x.aux11 A)]
    exact (stepEq_aux A x).inner__unit_eq_inner_8 d (by rwa [inner__eq_inner_, inner__eq_inner_ c.z])
  have lim := RFiltration.tendsto_eq_gt_aux_atTop x
  exact tendsto_nhds_unique ((((d.lipschitzWith_one_unit.continuous.comp c.eq54.lipschitzWith_one_unit.continuous).tendsto x).comp lim).congr clip)
    ((d.lipschitzWith_one_unit.continuous.tendsto x).comp lim)

theorem app_eq_app7 {G : Type} [Group G] (a : SysAction G M) (g : G) (h : a.unit2 g c.z = c.z) (h' : a.unit2 g c.z' = c.z')
    (ι : Type) [Fintype ι] (S : M.Sub ι) :
    c.eq54.eq53 ι ((a.hom g).app ι S) = (a.hom g).app ι (c.eq54.eq53 ι S) := by
  have sum : ∀ {y : M.F}, a.unit2 g y = y → ∀ t,
      (a.hom g).app ι (ProjLine.boxProd fun _ => y.step t) = ProjLine.boxProd fun _ => y.step t := fun {y} hy t => by
    have step : (a.hom g).app Unit (y.step t) = y.step t := congrArg (fun w : M.F => w.step t) hy
    refine (OrderIso.map_iInf (α := M.Sub ι) (β := M.Sub ι) (a.toSysAction.eqAppInvFun g ι) _).trans (iInf_congr fun j => ?_)
    exact ((a.hom g).fintypeMatrix3 _ _).trans (congrArg _ step)
  refine Eq.trans (iSup_congr fun m => ?_)
    (OrderIso.map_iSup (α := M.Sub ι) (β := M.Sub ι) (a.toSysAction.eqAppInvFun g ι) _).symm
  rw [LatticeSystem.SysAction.eqApp_eq_app, (a.hom g).app_eq_app, (a.hom g).appEqApp2, (a.hom g).app_eq_app, sum h, sum h, sum h']

structure Eq13 (b b' : M.F) (k : ℕ) (c : ProjLine.OppositePair M) : Prop where
  z : c.z = ProjLine.fn54 (k * k) ((k : ℝ≥0) • b)
  pred5 : ∀ x, RFiltration.Pred64 b b' x → RFiltration.Pred64 c.z c.z' x

theorem aux356 {b b' : M.F} (h : RFiltration.Opposite b b') {k : ℕ} (hk : k ≠ 0) : ∃ c, Eq13 b b' k c := by
  obtain ⟨c, -, hz, pred5⟩ := ProjLine.aux489 h (δ := (k : ℝ≥0)⁻¹) (by positivity) 0 (k * k)
  rw [inv_inv, RFiltration.aux_zero_eq2] at hz
  exact ⟨c, hz, fun x hx a => pred5 _ (hx a)⟩

theorem unit_eq_unit12 (d : FinSystem.FintypeSubImp M N) (R : ℕ) (x : M.F) : d.unit2 (ProjLine.fn54 R x) = ProjLine.fn54 R (d.unit2 x) :=
  congrArg (RFiltration.aux26 1 0 one_pos) (RFiltration.pushforward_aux_eq_aux _ _ _ R x)

namespace Eq13
variable {c} {b b' : M.F} {k : ℕ} (hc : Eq13 b b' k c) (h : RFiltration.Opposite b b') (hk : k ≠ 0)
include hc hk

theorem fn92 : StepEqTopOrStep c.z b := fun a => by
  rw [hc.z, ProjLine.fn54, RFiltration.aux_step_eq_step_add_mul_sub, RFiltration.aux_step_eq_le, RFiltration.smul_step_step (Nat.cast_ne_zero.2 hk)]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]

theorem dist_le4 : dist ((k : ℝ≥0)⁻¹ • c.z) b ≤ √M.totalOf / k + dist b (b.aux11 k) := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  have round : dist ((k : ℝ≥0)⁻¹ • c.z) (b.aux11 k) ≤ √M.totalOf / k := by
    have := RFiltration.dist_aux_le_mul_sqrt_totalOf (θ := 0) one_pos ((k : ℝ≥0) • b.aux11 k)
    conv_lhs => rw [← inv_smul_smul₀ hk' (b.aux11 k)]
    rw [MetricCone.dist_smul_eq_mul_dist, hc.z, ProjLine.fn54, Nat.cast_mul, smul_aux_mul_eq_smul_aux hk', dist_comm, div_eq_inv_mul]
    rw [one_mul] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  linarith [dist_triangle_right ((k : ℝ≥0)⁻¹ • c.z) b (b.aux11 k)]

omit hk in
include h in
theorem aux25 : RFiltration.Pred64 b b' c.z ∧ RFiltration.Pred64 b b' c.z' :=
  pred_and_pred2 h c.opposite2 (hc.pred5 b h.pred87) (hc.pred5 b' h.pred81)

omit hk in
include h in
theorem dist_le' : dist ((k : ℝ≥0)⁻¹ • c.z') b' = dist ((k : ℝ≥0)⁻¹ • c.z) b :=
  dist_eq_dist7 h (c.opposite2.smul _) (h.pred_smul6 (hc.aux25 h).2 _) (c.opposite2.pred_smul7 (hc.pred5 b h.pred87) _)

theorem eq54 (d : FinSystem.FintypeSubImp M N) (hd : RFiltration.Opposite (d.unit2 b) (d.unit2 b')) :
    ∃ e, Eq13 (d.unit2 b) (d.unit2 b') k e ∧ e.z = d.unit2 c.z ∧ e.z' = d.unit2 c.z' := by
  obtain ⟨e, he⟩ := aux356 hd hk
  have hz : e.z = d.unit2 c.z := by rw [he.z, hc.z, unit_eq_unit12, d.unit_smul_eq_smul_unit]
  obtain ⟨aux25, hip, -⟩ := pred_unit_and_inner_ d hd (hc.aux25 (opposite12 d hd)).2
  have opposite2 : RFiltration.Opposite (d.unit2 c.z') (d.unit2 c.z) :=
    opposite_unit4 d c.opposite2.symm ((hc.fn92 hk).inner__unit_eq_inner_8 d hip.le).le
  exact ⟨e, he, hz, (eq501 e.opposite2 (hz ▸ opposite2.symm) (he.pred5 _ aux25)).symm⟩

theorem unit_eq_unit17 (d : FinSystem.FintypeSubImp M N) (hd : RFiltration.Opposite (d.unit2 b) (d.unit2 b')) {x : M.F}
    (hip : inner_ (d.unit2 x) (d.unit2 b) ≤ inner_ x b) (hx : RFiltration.Pred64 (d.unit2 b) (d.unit2 b') (d.unit2 x)) :
    d.unit2 (c.eq54.unit2 x) = d.unit2 x := by
  obtain ⟨e, he, hz, hz'⟩ := hc.eq54 hk d hd
  exact NSEq10.unit_eq_unit17 c d (hz ▸ hz' ▸ e.opposite2) ((hc.fn92 hk).inner__unit_eq_inner_8 d hip).le (hz ▸ hz' ▸ he.pred5 _ hx)

omit hk in
include h in
theorem eq407 {G : Type} [Group G] (a : SysAction G M) (g : G) (hb : a.unit2 g b = b) (hb' : a.unit2 g b' = b') :
    a.unit2 g c.z = c.z ∧ a.unit2 g c.z' = c.z' := by
  have hz : a.unit2 g c.z = c.z := by
    conv_rhs => rw [hc.z, ← hb]
    rw [hc.z]
    exact congrArg (RFiltration.aux26 1 0 one_pos) ((aux_eq_aux13 _ _ _ _).trans (congrArg _ (smul_eq_smul42 _ _ _ _)))
  have opposite2 : RFiltration.Opposite (a.unit2 g c.z) (a.unit2 g c.z') := (opposite10 _ _).2 c.opposite2
  have aux25 : RFiltration.Pred64 (a.unit2 g b) (a.unit2 g b') (a.unit2 g c.z') := (pred82 _ _).2 (hc.aux25 h).2
  rw [hz] at opposite2
  rw [hb, hb'] at aux25
  exact ⟨hz, eq501 c.opposite2 opposite2 (hc.pred5 _ aux25)⟩
end Eq13

end CoreLib.ModP.NSEq10
