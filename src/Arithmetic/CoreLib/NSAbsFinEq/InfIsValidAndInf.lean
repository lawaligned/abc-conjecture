module

public import Arithmetic.CoreLib.NSAbsFinEq.SurjExistsFamFinPointOf
import Arithmetic.CoreLib.GlobalSystem.HasSumEqGtLogMul
import Arithmetic.CoreLib.NSAbsFinEq.SumDepthMulFamFieldAddFam

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq

open MetricCone
namespace ImpImp5
variable {R : UltrafilterFilterLeAtTopImp} (S : ImpImp5 R)
theorem sub_add_sum_depth {ι : Type} [Fintype ι] (𝔭 : ι → fn3) (p : ∀ a, (S.fam (𝔭 a)).B) (x z : S.X)
    (h : ∀ a, (𝔭 a).IsValid R) (hd : Pairwise fun a a' => (𝔭 a).AbsFinEq R (𝔭 a')) :
    (-S.D x + ∑ a, (𝔭 a).depth R * (S.fam _).field5 x (p a)) + (-S.D z + ∑ a, (𝔭 a).depth R * (S.fam _).field5 z (p a)) ≤
      -S.D (x ⊞ z) + ∑ a, (𝔭 a).depth R * (S.fam _).field5 (x ⊞ z) (p a) := by
  have := sum_depth_mul_fam_field_add_fam h hd p x z
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
  linarith
theorem mem8 (Ps : ℕ → Finset ℕ) (x y : S.X) (e : ℝ) (hP : ∀ i, ∀ P ∈ Ps i, P.Prime)
    (h : (fn3.fin fun i => ∏ P ∈ Ps i, P).IsValid R) (he : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) →
      dist ((S.fam (.fin P)).ν x) ((S.fam (.fin P)).ν y) ≤ e) :
    dist ((S.fam (.fin fun i => ∏ P ∈ Ps i, P)).ν x) ((S.fam (.fin fun i => ∏ P ∈ Ps i, P)).ν y) ≤ e := by
  obtain ⟨P, mem, le⟩ := S.filter_mem_primeFactors_and h (fun i => squarefree_prod_mem (hP i)) x y
  exact le.trans (he P (mem.mono fun i hi => Nat.primeFactors_prod (hP i) ▸ hi))

private theorem tendsto_eq_gt_log_abs_mul_div {u : ℕ → ℕ} {p q : ℕ → ℝ} {d p₀ q₀ : ℝ}
    (hu : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 d))
    (hp : Tendsto (fun i => p i / S.lam i) (R.U : Filter ℕ) (𝓝 p₀))
    (hq : Tendsto (fun i => q i / S.lam i) (R.U : Filter ℕ) (𝓝 q₀)) :
    Tendsto (fun i => Real.log |((u i : ℤ) : ℝ)| * (p i * q i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (d * (p₀ * q₀))) :=
  (hu.mul (hp.mul hq)).congr fun i => by rw [Int.cast_natCast, Nat.abs_cast]; ring

private theorem zero_le_lam_pow : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i :=
  S.one_le_lam_and.mono fun _ h => mul_nonneg (sq_nonneg _) (zero_le_one.trans h.2)

private theorem tendsto_filter_fin_depth_of_exists {v : ℕ → ℕ} (fn94 : R.Exists2 (fn274 v)) {x z x' z' : S.X} {y w y' w'}
    (hy : S.Struct41 y x.1) (hw : S.Struct41 w z.1) (hy' : S.Struct41 y' x'.1) (hw' : S.Struct41 w' z'.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((fn3.fin v).depth R * (dist x x' * nrm z + nrm x' * dist z z'))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), S.A.mul2 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
        S.A.mul2 (v i) (y' i) (w' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ f i := by
  rw [mul_add]
  refine ⟨_, (S.tendsto_eq_gt_log_abs_mul_div fn94.tendsto_eq_gt_log_eq.1 (hy.tendsto_eq_gt_dist_div_lam_filter hy') hw.tendsto_eq_gt_nrm).add
    (S.tendsto_eq_gt_log_abs_mul_div fn94.tendsto_eq_gt_log_eq.1 hy'.tendsto_eq_gt_nrm (hw.tendsto_eq_gt_dist_div_lam_filter hw')), ?_⟩
  filter_upwards [S.zero_le_lam_pow] with i hi
  rw [← sub_div, ← add_div, ← mul_add]
  exact div_le_div_of_nonneg_right (GlobalSystem.mul_sub_mul_le _ _ _ _ _) hi

private theorem tendsto_filter_fin_depth {v : ℕ → ℕ} (fn94 : R.Exists2 (fn274 v)) {x z : S.X} {y w}
    (hy : S.Struct41 y x.1) (hw : S.Struct41 w z.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((fn3.fin v).depth R * (nrm x * nrm z))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), |S.A.mul2 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ f i := by
  refine ⟨_, S.tendsto_eq_gt_log_abs_mul_div fn94.tendsto_eq_gt_log_eq.1 hy.tendsto_eq_gt_nrm hw.tendsto_eq_gt_nrm, ?_⟩
  filter_upwards [S.zero_le_lam_pow] with i hi
  rw [abs_div, abs_of_nonneg hi]
  exact div_le_div_of_nonneg_right (GlobalSystem.abs_mul_abs_le _ _ _) hi

private theorem tendsto_eq_gt_mul_div_lam_pow {v : ℕ → ℕ} (fn94 : R.Exists2 (fn274 v)) {x z : S.X} {y w}
    (hy : S.Struct41 y x.1) (hw : S.Struct41 w z.1) :
    Tendsto (fun i => S.A.mul2 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (fn139 R.U fun i => S.A.mul2 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i))) := by
  obtain ⟨f, lim, le⟩ := S.tendsto_filter_fin_depth fn94 hy hw
  refine tendsto5 R.U (C := (fn3.fin v).depth R * (nrm x * nrm z) + 1) ?_
  filter_upwards [le, lim.eventually_lt_const (lt_add_one _)] with i h₁ h₂ using h₁.trans h₂.le

theorem tendsto_eq_gt_mul4 {v : ℕ → ℕ} (fn94 : R.Exists2 (fn274 v)) {x z : S.X} {y y'} (h : S.Struct41 y x.1) (h' : S.Struct41 y' z.1) :
    Tendsto (fun i => S.A.mul2 (v i) (y i) (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.fn157 v x z)) := by
  have lim := S.tendsto_eq_gt_mul_div_lam_pow fn94 h h'
  have x2 := S.tendsto_eq_gt_mul_div_lam_pow fn94 (S.struct_rep_one x) (S.struct_rep_one z)
  obtain ⟨f, hf, le⟩ := S.tendsto_filter_fin_depth_of_exists fn94 h h' (S.struct_rep_one x) (S.struct_rep_one z)
  obtain ⟨g, hg, le'⟩ := S.tendsto_filter_fin_depth_of_exists fn94 (S.struct_rep_one x) (S.struct_rep_one z) h h'
  simp only [dist_self, zero_mul, mul_zero, add_zero] at hf hg
  have up := le_of_tendsto_of_tendsto (lim.sub x2) hf le
  have low := le_of_tendsto_of_tendsto (x2.sub lim) hg le'
  exact lim.mono_right (le_of_eq (congrArg 𝓝 (le_antisymm (sub_nonpos.1 up) (sub_nonpos.1 low))))

private theorem eq_fin_depth_mul {u : ℕ → ℕ} (hu : (fn3.fin u).IsValid R) (y z : S.X) :
    S.fn157 u y z = (fn3.fin u).depth R * (S.fam _).field5 y ((S.fam (.fin u)).ν z) := by
  obtain ⟨b, e⟩ := (S.surjExists_fam_fin_pointOf hu).structOneImp z _ (S.struct_rep_one z)
  rw [e]
  refine eq_eq5 ((S.tendsto_eq_gt_div8 hu ((S.surjExists_fam_fin_pointOf hu).structOneImpEqZeroImp y _ _ (S.struct_rep_one y) b)).congr' ?_)
  filter_upwards [hu.1] with i hi
  have h0 : u i ≠ 0 := fun h => by simp [fn3.u, h] at hi
  rw [GlobalSystem.mul_eq_sum_mem_logMul (Int.natCast_ne_zero.2 h0) _ _ (fn191 (u i)) fun ℓ hℓ =>
    mem_iff_mem_primeFactors.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd_natCast.1 hℓ, h0⟩)]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [GlobalSystem.logMulPadicValInt, padicValInt.of_nat, Nat.factorization_def _ ℓ.2]

theorem eqMul2 (v v' u : ℕ → ℕ) (r : ℕ) (y z : S.X) (e : ∀ i, v i = v' i * u i ^ r) (hu : (fn3.fin u).IsValid R)
    (hd : (fn3.fin v').depth R = 0) (fn94 : R.Exists2 (fn274 v')) (h0 : ∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) :
    S.fn157 v y z = (fn3.fin u).depth R * (S.fam _).field5 y ((S.fam (.fin u)).ν ((r : ℝ≥0) • z)) := by
  obtain ⟨w, hw, -, imp2, -⟩ := (S.struct_rep_one z).smul (r : ℝ≥0)
  have lim := S.tendsto_eq_gt_mul4 hu.2.1 (z := (r : ℝ≥0) • z) (S.struct_rep_one y) hw
  have small : Tendsto (fun i => dist (w i) ((r : ℝ≥0) • S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun i => by positivity) (fun i => div_le_div_of_nonneg_right (imp2 i) (Nat.cast_nonneg _))
      (tendsto_const_nhds.div_atTop S.tendsto_eq_gt_lam_filter_atTop)
  have depth : Tendsto (fun i => Real.log (v' i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := hd ▸ fn94.tendsto_eq_gt_log_eq.1
  have err := (S.tendsto_eq_gt_log_abs_mul_div depth (S.struct_rep_one y).tendsto_eq_gt_nrm (S.struct_rep_one z).tendsto_eq_gt_nrm).add
    (S.tendsto_eq_gt_log_abs_mul_div hu.tendsto_eq_gt_log_div_filter_depth (S.struct_rep_one y).tendsto_eq_gt_nrm small)
  simp only [zero_mul, mul_zero, add_zero] at err
  rw [← S.eq_fin_depth_mul hu]
  refine eq_eq5 (lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err))
  filter_upwards [S.zero_le_lam_pow, h0, hu.1] with i hi hv' hi₂
  have hu0 : u i ≠ 0 := fun h => by simp [fn3.u, h] at hi₂
  rw [dist_comm, Real.dist_eq, ← sub_div, ← add_div, abs_div, abs_of_nonneg hi, e, Nat.cast_mul, Nat.cast_pow]
  exact div_le_div_of_nonneg_right
    (GlobalSystem.aux264 (Int.natCast_ne_zero.2 hv') (Int.natCast_ne_zero.2 hu0) r _ _ _) hi
theorem eqZero3 (v) (y z : S.X) (hd : (fn3.fin v).depth R = 0) (fn94 : R.Exists2 (fn274 v)) : S.fn157 v y z = 0 := by
  obtain ⟨f, lim, le⟩ := S.tendsto_filter_fin_depth fn94 (S.struct_rep_one y) (S.struct_rep_one z)
  rw [hd, zero_mul] at lim
  exact eq_eq5 (squeeze_zero_norm' le lim)
theorem subLe2 (v) (y z y' z' : S.X) (fn94 : R.Exists2 (fn274 v)) : S.fn157 v y z - S.fn157 v y' z' ≤
    (fn3.fin v).depth R * (dist y y' * nrm z + nrm y' * dist z z') := by
  obtain ⟨f, lim, le⟩ := S.tendsto_filter_fin_depth_of_exists fn94 (S.struct_rep_one y) (S.struct_rep_one z) (S.struct_rep_one y') (S.struct_rep_one z')
  exact le_of_tendsto_of_tendsto ((S.tendsto_eq_gt_mul4 fn94 (S.struct_rep_one y) (S.struct_rep_one z)).sub
    (S.tendsto_eq_gt_mul4 fn94 (S.struct_rep_one y') (S.struct_rep_one z'))) lim le

private theorem le_and_le_log {i : ℕ} (h : 1 ≤ R.J i) :
    2 ≤ u₀ R i ∧ R.J i ≤ Real.log (u₀ R i) ∧ (u₀ R i : ℝ) ≤ Real.exp (R.J i + 1) := by
  have low : Real.exp (R.J i) ≤ u₀ R i := Nat.le_ceil _
  have up : (u₀ R i : ℝ) < Real.exp (R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have two := Real.add_one_le_exp (R.J i)
  refine ⟨by exact_mod_cast (by linarith : (2 : ℝ) ≤ u₀ R i),
    (Real.le_log_iff_exp_le (by linarith)).2 low, ?_⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp (1 : ℝ)]

theorem inf_isValid_and_inf : (fn3.inf (u₀ R)).IsValid R ∧ (fn3.inf (u₀ R)).depth R = 1 := by
  have ev := R.tendsto_filter_atTop.eventually_ge_atTop 1
  have depth : (fn3.inf (u₀ R)).depth R = 1 := by
    have up : Tendsto (fun i => 1 + 1 / R.J i) (R.U : Filter ℕ) (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop R.tendsto_filter_atTop (a := 1)).const_add 1
    refine UltrafilterFilterLeAtTopImp.eq521 (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_)
    · filter_upwards [ev] with i hi using (one_le_div (by linarith)).2 (le_and_le_log hi).2.1
    · filter_upwards [ev] with i hi
      obtain ⟨two, -, le⟩ := le_and_le_log hi
      rw [one_add_div (by linarith)]
      exact div_le_div_of_nonneg_right
        ((Real.log_le_iff_le_exp (by exact_mod_cast two_pos.trans_le two)).2 le) (by linarith)
  refine ⟨⟨ev.mono fun i hi => (le_and_le_log hi).1, ⟨2, ev.mono fun i hi => ?_⟩, fun _ _ => depth ▸ one_pos⟩, depth⟩
  rw [fn3.u, fn274, Int.cast_natCast, Nat.abs_cast]
  exact (le_and_le_log hi).2.2.trans (Real.exp_le_exp.2 (by linarith))

variable {a c : ℕ → ℕ} (hac : ∀ i, 0 < a i ∧ a i ≤ c i) (hc : R.Exists2 (fn274 c))
include hac hc
omit hc in
private theorem one_le_div2 (i : ℕ) : (1 : ℚ) ≤ c i / a i :=
  (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)

private theorem tendsto_eq_gt_log_div_filter_eq : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
    (𝓝 (R.fn65 fun i => Real.log (c i / a i))) ∧ 0 ≤ R.fn65 fun i => Real.log (c i / a i) := by
  have ev : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (c i / a i) / R.J i ∧
      Real.log (c i / a i) / R.J i ≤ Real.log (c i) / R.J i := by
    filter_upwards [R.tendsto_filter_atTop.eventually_ge_atTop 0] with i hi
    have one : (1 : ℝ) ≤ c i / a i :=
      (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)
    exact ⟨div_nonneg (Real.log_nonneg one) hi, div_le_div_of_nonneg_right (Real.log_le_log (by linarith)
      (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (hac i).1))) hi⟩
  have lim : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
      (𝓝 (R.fn65 fun i => Real.log (c i / a i))) := by
    refine UltrafilterFilterLeAtTopImp.tendsto_filter (C := R.fn65 (fun i => Real.log (c i)) + 1) ?_
    filter_upwards [ev, hc.tendsto_eq_gt_log_eq.1.eventually_lt_const (lt_add_one _)] with i hi lt
    rw [abs_of_nonneg hi.1]
    exact hi.2.trans lt.le
  exact ⟨lim, ge_of_tendsto lim (ev.mono fun _ h => h.1)⟩

private theorem tendsto_eq_gt_div_lam_mul {u : ℕ → ℕ} {ξ : ℝ≥0} (hu : (fn3.inf u).IsValid R)
    (hξ : R.fn65 (fun i => Real.log (c i / a i)) = ξ * (fn3.inf u).depth R)
    {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.Struct41 y x.1) (h' : S.Struct41 y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), ProjLine.IntegralIn (y i) (ρ i) ∧ ProjLine.IntegralIn (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.fn229 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((fn3.inf u).depth R * (S.fam _).field5 x ((S.fam (.inf u)).ν (ξ • z)))) := by
  have hd := hu.2.2 u rfl
  have ratio := (tendsto_eq_gt_log_div_filter_eq hac hc).1.div hu.tendsto_eq_gt_log_div_filter_depth hd.ne'
  rw [hξ, mul_div_cancel_right₀ _ hd.ne'] at ratio
  refine S.tendsto_eq_gt_div8 hu (((S.impGe_fam_inf hu).fn229 x z y y' ρ ρ' e (fun i => c i / a i) ξ h h' ?_
    (ratio.congr' ?_)).congr fun i => by rw [mul_comm]; rfl)
  · filter_upwards [hρ] with i ⟨h₁, h₂, h₃, h₄⟩ using ⟨h₁, h₂, h₃, h₄, (one_le_div2 hac i).trans (le_abs_self _)⟩
  · filter_upwards [S.one_le_lam_and] with i ⟨_, tendstoAtTop⟩
    rw [Pi.div_apply, div_div_div_cancel_right₀ (by linarith), Real.log_abs, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_natCast]
    rfl

theorem tendsto_eq_gt_div10 {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.Struct41 y x.1) (h' : S.Struct41 y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), ProjLine.IntegralIn (y i) (ρ i) ∧ ProjLine.IntegralIn (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.fn229 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.fn208 a c x z)) := by
  have lim := S.tendsto_eq_gt_div_lam_mul hac hc (ξ := (R.fn65 fun i => Real.log (c i / a i)).toNNReal) inf_isValid_and_inf.1
    (by rw [inf_isValid_and_inf.2, mul_one, Real.coe_toNNReal _ (tendsto_eq_gt_log_div_filter_eq hac hc).2]) h h' hρ
  rwa [inf_isValid_and_inf.2, one_mul] at lim
theorem inf2 (u : ℕ → ℕ) (ξ : ℝ≥0) (y z : S.X) (hu : (fn3.inf u).IsValid R)
    (hξ : R.fn65 (fun i => Real.log (c i / a i)) = ξ * (fn3.inf u).depth R) :
    S.fn208 a c y z = (fn3.inf u).depth R * (S.fam _).field5 y ((S.fam (.inf u)).ν (ξ • z)) := by
  refine tendsto_nhds_unique ((S.field133 inf_isValid_and_inf.1).tendsto_eq_gt_field _ y z)
    ((((S.field133 hu).tendsto_eq_gt_field ξ y z).const_mul _).congr fun A => ?_)
  obtain ⟨w, hw, -, int⟩ := struct_one_and_eq_and_integralIn_mul (aux_mem_mul A y) (Nat.le_ceil _)
  obtain ⟨w', hw', -, integralIn2⟩ := struct_one_and_eq_and_integralIn_mul (aux_mem_mul A z) (Nat.le_ceil _)
  have hρ := Eventually.of_forall (f := (R.U : Filter ℕ)) fun i =>
    And.intro (int i) (And.intro (integralIn2 i) (And.intro (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le
      (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le))
  exact tendsto_nhds_unique (S.tendsto_eq_gt_div_lam_mul hac hc hu hξ hw hw' hρ) (S.tendsto_eq_gt_div10 hac hc hw hw' hρ)
end ImpImp5

end CoreLib.NSAbsFinEq
