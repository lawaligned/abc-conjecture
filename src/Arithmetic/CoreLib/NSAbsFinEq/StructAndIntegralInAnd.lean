module

public import Arithmetic.CoreLib.NSAbsFinEq.Dense
public import Arithmetic.CoreLib.RFiltration.AverageEqZero

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq
open MetricCone

namespace NSIntegralIn
variable {K : Type} [Field K] {M : FinSystem.{0} K} {y : M.F} {ρ ρ' : ℕ}

theorem integralIn9 (h : ProjLine.IntegralIn y ρ) (hρ : ρ ≤ ρ') : ProjLine.IntegralIn y ρ' := by
  have h6 : (ρ : ℝ) ≤ ρ' := by exact_mod_cast hρ
  refine ⟨h.1, top_le_iff.1 (h.2.1 ▸ y.anti (neg_le_neg h6)), le_bot_iff.1 (h.2.2 ▸ y.anti ?_)⟩
  linarith

theorem integralIn_eqEq {A : FieldSystem K} {y : A.M.F} (h : ProjLine.IntegralIn y ρ) (g : RenamingGroup) : ProjLine.IntegralIn (A.eqEq9 g y) ρ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [A.eqEq_step_eq_app, A.eqEq_step_eq_app, ← h.1 a]
  · rw [A.eqEq_step_eq_app, h.2.1]; exact map_top _
  · rw [A.eqEq_step_eq_app, h.2.2]; exact map_bot _

theorem mul18 {A : GlobalSystem} {lam : ℕ → ℕ} {c c' : ℕ} {y : ℕ → A.M.F} (h : A.Mul2 lam c y) (hc : c ≤ c') :
    A.Mul2 lam c' y := fun i => ⟨(h i).1, integralIn9 (h i).2 (Nat.mul_le_mul_right _ hc)⟩

theorem mul_eq_gt_eqEq {A : GlobalSystem} {lam : ℕ → ℕ} {c : ℕ} {y : ℕ → A.M.F} (h : A.Mul2 lam c y) (g : ProjectiveVarieties) :
    A.Mul2 lam c fun i => A.toFieldSystem.eqEq9 (g i) (y i) := fun i => ⟨(h i).1.eqEq9 _, integralIn_eqEq (h i).2 _⟩
end NSIntegralIn

namespace ImpImp5
variable {R : UltrafilterFilterLeAtTopImp} (S : ImpImp5 R)

theorem tendsto_eq_gt_lam : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendstoLamAtTop.mono_left R.hU)

theorem one_le_lam : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := S.tendsto_eq_gt_lam.eventually_ge_atTop 1

theorem lam_pow_le_pow : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i ^ (1 / 10 : ℝ) ∧
    R.J i ^ (1 / 10 : ℝ) ≤ R.J i := by
  filter_upwards [R.hU S.atTopLamLe, UltrafilterFilterLeAtTopImp.tendsto_filter_atTop.eventually_ge_atTop 1] with i hi tendstoAtTop
  constructor
  · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  · simpa using Real.rpow_le_rpow_of_exponent_le tendstoAtTop (show (1 / 10 : ℝ) ≤ 1 by norm_num)

variable {S}
theorem Struct41.struct_and_integralIn_and {x : S.eqEq23} {y : ℕ → S.A.M.F} (h : S.Struct41 y x) {ρ : ℕ → ℕ} {c : ℕ}
    (hy : ∀ᶠ i in (R.U : Filter ℕ), ProjLine.IntegralIn (y i) (ρ i)) (hρ : ∀ i, ρ i ≤ c * S.lam i) :
    ∃ y', S.Struct41 y' x ∧ (∀ i, ProjLine.IntegralIn (y' i) (ρ i)) ∧ S.A.Mul2 S.lam c y' ∧
      ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  have le24 : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    refine IsBigO.of_bound c ?_
    filter_upwards [S.lam_pow_le_pow, S.one_le_lam] with i hi h1
    have h₁ : (ρ i : ℝ) ≤ c * S.lam i := by exact_mod_cast hρ i
    have h₂ : (S.lam i : ℝ) ≤ ‖R.J i ^ (1 / 10 : ℝ)‖ := le_trans (by nlinarith) (hi.1.trans (le_abs_self _))
    rw [Real.norm_natCast]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  obtain ⟨y', adm, fn225, e⟩ := and_integralIn_and_filter y ρ (hy.mono fun i hi => ⟨h.1.fin i, hi⟩) le24 h.1.mean h.1.height
  refine ⟨y', h.aux474 adm (tendsto_const_nhds.congr' ?_), fn225,
    fun i => ⟨adm.fin i, NSIntegralIn.integralIn9 (fn225 i) (hρ i)⟩, e⟩
  filter_upwards [e] with i hi
  rw [hi, dist_self, zero_div]

theorem struct_one_and_eq_and_mul_lam {a : ℝ≥0} {x : S.X} (hx : x ∈ S.fn189 a) :
    ∃ y, S.Struct41 y x.1 ∧ S.ht y = S.D x ∧ S.A.Mul2 S.lam ⌈(a : ℝ)⌉₊ y := by
  obtain ⟨y, h, hD, fn225⟩ := S.struct_one_and_eq2 hx
  refine ⟨y, h, hD, fun i => ⟨h.1.fin i, NSIntegralIn.integralIn9 (fn225 i) (Nat.ceil_le.2 ?_)⟩⟩
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)

theorem one_le_and_struct {x z : S.X} (hx : x ∈ ⋃ a, S.fn189 a) (hz : z ∈ ⋃ a, S.fn189 a) :
    ∃ c y y', 1 ≤ c ∧ S.Struct41 y x.1 ∧ S.Struct41 y' z.1 ∧ S.ht y = S.D x ∧ S.ht y' = S.D z ∧
      S.A.Mul2 S.lam c y ∧ S.A.Mul2 S.lam c y' := by
  obtain ⟨a, hx⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', hz⟩ := Set.mem_iUnion.1 hz
  obtain ⟨y, h, hD, sl⟩ := struct_one_and_eq_and_mul_lam hx
  obtain ⟨y', h', hD', sl'⟩ := struct_one_and_eq_and_mul_lam hz
  exact ⟨⌈(a : ℝ)⌉₊ + ⌈(a' : ℝ)⌉₊ + 1, y, y', by omega, h, h', hD, hD', NSIntegralIn.mul18 sl (by omega),
    NSIntegralIn.mul18 sl' (by omega)⟩

theorem mem22 {x : S.X} {y : ℕ → S.A.M.F} {c : ℕ} (h : S.Struct41 y x.1) (sl : S.A.Mul2 S.lam c y) :
    x ∈ ⋃ a, S.fn189 a := by
  refine Set.mem_iUnion.2 ⟨c, y, h, .of_forall fun i => ?_⟩
  have := (sl i).2
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast]

theorem eq185 {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x : S.X) c y, S.Struct41 y x.1 → S.A.Mul2 S.lam c y → f x = g x) (x : S.X) :
    f x = g x := by
  refine congrFun (Continuous.ext_on S.dense2 hf hg fun x hx => ?_) x
  obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := one_le_and_struct hx hx
  exact h x c y hy sl

theorem eq191 {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X × S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x z : S.X) c y y', S.Struct41 y x.1 → S.Struct41 y' z.1 → S.A.Mul2 S.lam c y →
      S.A.Mul2 S.lam c y' → f (x, z) = g (x, z)) (x z : S.X) : f (x, z) = g (x, z) := by
  refine congrFun (Continuous.ext_on (S.dense2.prod S.dense2) hf hg fun p hp => ?_) (x, z)
  obtain ⟨c, y, y', -, hy, hy', -, -, sl, sl'⟩ := one_le_and_struct hp.1 hp.2
  exact h p.1 p.2 c y y' hy hy' sl sl'

theorem isometry_eq_gt_smul (g : ProjectiveVarieties) : Isometry fun x : S.X => g • x := Isometry.of_dist_eq fun x z => by
  have e : ∀ x z : S.X, MetricSpaceZeroMulAction.inner_ (g • x) (g • z) = MetricSpaceZeroMulAction.inner_ x z := fun x z => S.inner__eqGt_eq_inner_ g x.1 z.1
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricSpaceZeroMulAction.dist_pow_eq_integral_pow, MetricSpaceZeroMulAction.dist_pow_eq_integral_pow, e, e, e]

theorem MetricSpaceConvexityMulAction.Struct52.continuous8 {v : S.MetricSpaceConvexityMulAction} (h : v.Struct52) : Continuous v.ν :=
  (LipschitzWith.of_dist_le' (K := 1) fun x y => by simpa using h.distLeDist x y).continuous
end ImpImp5

end CoreLib.NSAbsFinEq
