module

public import Arithmetic.CoreLib.NSAbsFinEq.Dense
public import Arithmetic.CoreLib.NSAbsFinEq.InjectiveZeroOne
import Arithmetic.CoreLib.NSAbsFinEq.AbsOneDivLam

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq

open MetricCone
namespace ImpImp5
variable {R : UltrafilterFilterLeAtTopImp} (S : ImpImp5 R)
abbrev Pred55 := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F
def Eq7 (w w' : S.Pred55) : Prop := (fun p => dist (w p) (w' p)) =o[R.comapEqGtOneDef] fun p => (S.lam p.1 : ℝ)
variable {S} {x z : S.X} {w w' w'' : S.Pred55}

private theorem tendsto_eq_gt_lam_one_comapEq_atTop : Tendsto (fun p => (S.lam p.1 : ℝ)) R.comapEqGtOneDef atTop := (NSAbsDivLam.tendstoLamAtTop S).comp R.tendsto_comapEq_filter
private theorem eq_gt_eq_comapEq (c : ℝ) : (fun _ => c) =o[R.comapEqGtOneDef] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp tendsto_eq_gt_lam_one_comapEq_atTop))
private theorem aux161 {e : ℕ × Nat.Primes → ℝ} (he : e =o[R.comapEqGtOneDef] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.comapEqGtOneDef, dist (w p) (w' p) ≤ e p) : S.Eq7 w w' :=
  IsBigO.trans_isLittleO (.of_bound' (h.mono fun _ hp =>
    (Real.norm_of_nonneg dist_nonneg).trans_le (hp.trans (le_abs_self _)))) he
private theorem tendsto_eq_gt_div_lam_one_comapEq {a b e : ℕ × Nat.Primes → ℝ} {c : ℝ} (he : e =o[R.comapEqGtOneDef] fun p => (S.lam p.1 : ℝ))
    (h : ∀ p, |a p - b p| ≤ e p) (ha : Tendsto (fun p => a p / S.lam p.1) R.comapEqGtOneDef (𝓝 c)) :
    Tendsto (fun p => b p / S.lam p.1) R.comapEqGtOneDef (𝓝 c) := by
  refine ha.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) he.tendsto_div_nhds_zero)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (h p) (Nat.cast_nonneg _)

theorem Eq7.symm (h : S.Eq7 w w') : S.Eq7 w' w := IsLittleO.congr_left h fun _ => dist_comm _ _
theorem Eq7.trans (h : S.Eq7 w w') (h' : S.Eq7 w' w'') : S.Eq7 w w'' :=
  aux161 (IsLittleO.add h h') (.of_forall fun _ => dist_triangle _ _ _)
theorem aux351 (h : ∀ᶠ p in R.comapEqGtOneDef, w p = w' p) : S.Eq7 w w' :=
  aux161 (isLittleO_zero _ _) (h.mono fun _ hp => (dist_eq_zero.2 hp).le)
theorem def_eq_gt_pushforwardEq {y} (h : S.Struct41 y x.1) : S.Def3 x fun p => S.A.pushforwardEqRes p.2 (y p.1) :=
  ⟨y, h, aux351 (.of_forall fun _ => rfl)⟩
private theorem Def3.eq_gt_pushforwardEq_one {y} (h : S.Def3 x w) (hy : S.Struct41 y x.1) : S.Eq7 (fun p => S.A.pushforwardEqRes p.2 (y p.1)) w := by
  obtain ⟨y', hy', e⟩ := h
  have close := NSAbsDivLam.eq_filter_eq_gt S (dist_self x.1 ▸ Struct41.tendsto_eq_gt_dist2 hy hy')
  refine Eq7.trans (aux161 (close.comp_tendsto R.tendsto_comapEq_filter) (.of_forall fun p => ?_)) e
  simpa using (GlobalSystem.pushforwardEq p.2).dist_le_mul (y p.1) (y' p.1)
theorem Def3.imp2 (h : S.Def3 x w) (h' : S.Def3 x w') : S.Eq7 w w' :=
  (h.eq_gt_pushforwardEq_one (S.struct_rep_one x)).symm.trans (h'.eq_gt_pushforwardEq_one (S.struct_rep_one x))
theorem Def3.congr (h : S.Def3 x w) (e : S.Eq7 w w') : S.Def3 x w' :=
  h.imp fun _ hy => ⟨hy.1, Eq7.trans hy.2 e⟩

private theorem sum_mem_along_le {y y' : S.A.M.F} {ρ : ℕ} (r3 : S.A.RangeStepFinite y) (r4 : S.A.RangeStepFinite y') (hy : ProjLine.IntegralIn y ρ)
    (hy' : ProjLine.IntegralIn y' ρ) (hρ : 1 ≤ ρ) (s : Finset Nat.Primes) :
    ∑ P ∈ s, S.A.along P y y' * Real.log P ≤ S.d.D y + S.d.D y' + 2 * S.c₀ * (ρ : ℝ) ^ 2 := by
  have one : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have fn130 := stepEq_one_iff_integralIn.2 hy
  have x2 := stepEq_one_iff_integralIn.2 hy'
  have box := S.hA.box y y' 1 ρ one_pos one r3 r4 fn130 x2
  have part := (S.d.summable_primes_eq_gt_log_mul_along one_pos r3 r4 fn130 x2).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (GlobalSystem.zero_le_along ℓ y y')
  have log : Real.log (2 * ρ) ≤ 2 * ρ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have mul_mul_add := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (by linarith : (0 : ℝ) ≤ ρ))
  simp only [DegreeFn.addSubSum, div_one] at box
  simp only [mul_comm _ (Real.log _)]
  linarith [S.d.zero_le2 (r3.box r4)]
theorem along_one_le_one {y y' : ℕ → S.A.M.F} {ρ : ℕ → ℕ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.RangeStepFinite (y i) ∧ S.A.RangeStepFinite (y' i) ∧ ProjLine.IntegralIn (y i) (ρ i) ∧ ProjLine.IntegralIn (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3) :
    ∀ᶠ p in R.comapEqGtOneDef, S.A.along p.2 (y p.1) (y' p.1) ≤ 1 / R.J p.1 ^ 2 ∧
      dist (S.A.pushforwardEqRes p.2 (y p.1 ⊞₂ y' p.1)) (S.A.pushforwardEqRes p.2 (y p.1) ⊞₂ S.A.pushforwardEqRes p.2 (y' p.1)) ≤ 1 := by
  have top := R.tendstoAtTop.mono_left R.hU
  have small := R.one_le_one_div (fun i P => S.A.along P (y i) (y' i))
    (.of_forall fun i P => GlobalSystem.zero_le_along P _ _) (by
      filter_upwards [h, top.eventually_ge_atTop 1, top.eventually_ge_atTop (2 + 2 * S.c₀)]
        with i ⟨r3, r4, hy, hy', one, range, hD, hD'⟩ h₁ h₂ s
      have sq : (ρ i : ℝ) ^ 2 ≤ R.J i ^ 3 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) range 2).trans (pow_le_pow_right₀ h₁ (by norm_num))
      calc _ ≤ _ := sum_mem_along_le r3 r4 hy hy' one s
        _ ≤ (2 + 2 * S.c₀) * R.J i ^ 3 := by linarith [mul_le_mul_of_nonneg_left sq S.hA.nonneg]
        _ ≤ R.J i * R.J i ^ 3 := by gcongr
        _ = R.J i ^ 4 := by ring)
  filter_upwards [small, R.tendsto_comapEq_filter.eventually h, R.tendsto_comapEq_filter.eventually (top.eventually_ge_atTop 8)]
    with p hp ⟨r3, r4, hy, hy', _, range, _⟩ le24
  refine ⟨hp, (sq_le_one_iff₀ dist_nonneg).1 ?_⟩
  calc _ ≤ _ := (S.d.dist_pushforwardEq_pow_le one_pos r3 r4 (stepEq_one_iff_integralIn.2 hy) (stepEq_one_iff_integralIn.2 hy') p.2).1
    _ ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
      gcongr
      exact GlobalSystem.zero_le_along _ _ _
    _ = 1 := by field_simp

private theorem le116 {f : ℕ → ℝ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have top := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp (R.tendstoAtTop.mono_left R.hU)
  filter_upwards [hC, top.eventually_ge_atTop C, NSAbsDivLam.one_le11 R] with i hi le24 one
  have pos : 0 ≤ R.J i ^ (1 / 10 : ℝ) := by positivity
  calc f i ≤ C * R.J i ^ (1 / 10 : ℝ) := (le_abs_self _).trans (Real.norm_of_nonneg pos ▸ hi)
    _ ≤ R.J i ^ (1 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right le24 pos
    _ ≤ R.J i ^ (1 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
    _ = R.J i := Real.rpow_one _
private theorem And2.mul_one_mul_le {y} (h : S.And2 y) : ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y i) ≤ R.J i ^ 3 := by
  obtain ⟨C, hC⟩ := h.height.bound
  filter_upwards [hC, le116 (NSAbsDivLam.eq_gt_lam_eq_filter_eq_gt S), le116 ((NSAbsDivLam.eq_gt_lam_eq_filter_eq_gt S).const_mul_left C),
    NSAbsDivLam.one_le11 R] with i hi h₁ h₂ one
  calc S.d.D (y i) ≤ C * S.lam i * (S.lam i * R.J i) := by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i)] at hi
        exact (le_abs_self _).trans (hi.trans_eq (by ring))
    _ ≤ R.J i * (R.J i * R.J i) := mul_le_mul h₂ (by gcongr) (by positivity) (by positivity)
    _ = R.J i ^ 3 := by ring
private theorem And2.and2 {y y'} (h : S.And2 y) (h' : S.And2 y') : ∃ ρ : ℕ → ℕ,
    ∀ᶠ i in (R.U : Filter ℕ), S.A.RangeStepFinite (y i) ∧ S.A.RangeStepFinite (y' i) ∧ ProjLine.IntegralIn (y i) (ρ i) ∧ ProjLine.IntegralIn (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3 := by
  obtain ⟨ρ, fn225, hρ⟩ := h.range
  obtain ⟨ρ', elimEqGtElimEq, x2⟩ := h'.range
  refine ⟨fun i => ρ i + ρ' i + 1, ?_⟩
  filter_upwards [le116 ((hρ.add x2).add (NSAbsDivLam.eq_gt_eq_filter_eq_gt_pow R 1)), h.mul_one_mul_le, h'.mul_one_mul_le] with i hi hD hD'
  exact ⟨h.fin i, h'.fin i, (fn225 i).mono (by omega), (elimEqGtElimEq i).mono (by omega), by omega, by exact_mod_cast hi,
    hD, hD'⟩

theorem Def3.box (h : S.Def3 x w) (h' : S.Def3 z w') : S.Def3 (x ⊞ z) fun p => w p ⊞₂ w' p := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  obtain ⟨ρ, hρ⟩ := And2.and2 hy.1 hy'.1
  refine ⟨_, (Struct41.box hy hy').1, aux161 ((eq_gt_eq_comapEq 1).add (e.add e')) ?_⟩
  exact (along_one_le_one hρ).mono fun p hp => (dist_triangle _ _ _).trans (add_le_add hp.2 (dist_dist2 _ _ _ _))
theorem Def3.smul (h : S.Def3 x w) (t : ℝ≥0) : S.Def3 (t • x) fun p => t • w p := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', -, close, -⟩ := Struct41.smul hy t
  refine ⟨y', hy', aux161 ((eq_gt_eq_comapEq 2).add (e.const_mul_left t)) (.of_forall fun p => ?_)⟩
  have short := (GlobalSystem.pushforwardEq p.2).dist_le_mul (y' p.1) (t • y p.1)
  rw [NNReal.coe_one, one_mul, GlobalSystem.pushforwardEq_smul_eq_smul] at short
  exact (dist_triangle _ _ _).trans (add_le_add (short.trans (close p.1)) (MetricCone.dist_smul_eq_mul_dist t _ _).le)
theorem Def3.eqEq9 (h : S.Def3 x w) (g : ProjectiveVarieties) : S.Def3 (g • x) fun p => g p.1 • w p := by
  obtain ⟨y, hy, e⟩ := h
  refine ⟨_, (Struct41.eqEq9 hy g).1, e.congr_left fun p => ?_⟩
  rw [FieldSystem.smul_eq11, GlobalSystem.pushforwardEq_eqEq_eq_res]
  exact (((S.A.res p.2).isometry_eqEq (g p.1)).dist_eq _ _).symm
theorem def_zero_eq_gt : S.Def3 0 fun _ => 0 :=
  (def_eq_gt_pushforwardEq (x := 0) struct_eq_gt_zero).congr (aux351 (.of_forall fun p =>
    nrm_eq_zero_iff.1 ((GlobalSystem.nrm_pushforwardEq_eq_nrm p.2 0).trans nrm_zero_eq_zero)))

private theorem Struct41.tendsto_eq_gt_inner__pushforwardEq_one {y y'} (h : S.Struct41 y x.1) (h' : S.Struct41 y' z.1) : Tendsto (fun p =>
    MetricCone.inner_ (S.A.pushforwardEqRes p.2 (y p.1)) (S.A.pushforwardEqRes p.2 (y' p.1)) / (S.lam p.1 : ℝ) ^ 2) R.comapEqGtOneDef (𝓝 (inner_ x z)) := by
  obtain ⟨ρ, hρ⟩ := And2.and2 h.1 h'.1
  have low := (Struct41.tendsto_eq_gt_inner__inner_ h h').comp R.tendsto_comapEq_filter
  have top := (tendsto_pow_atTop two_ne_zero).comp (tendsto_eq_gt_lam_one_comapEq_atTop (S := S))
  have high := low.add (tendsto_const_nhds (x := 4).div_atTop top)
  rw [add_zero] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    (.of_forall fun p => div_le_div_of_nonneg_right (GlobalSystem.inner__le_inner__pushforwardEq p.2 _ _) (sq_nonneg _)) ?_
  filter_upwards [along_one_le_one hρ, R.tendsto_comapEq_filter.eventually hρ, R.tendsto_comapEq_filter.eventually (NSAbsDivLam.one_le11 R)]
    with p hp ⟨r3, r4, hy, hy', _, range, _⟩ one
  have gp := (S.d.dist_pushforwardEq_pow_le one_pos r3 r4 (stepEq_one_iff_integralIn.2 hy) (stepEq_one_iff_integralIn.2 hy') p.2).2
  have small : ρ p.1 * S.A.along p.2 (y p.1) (y' p.1) ≤ 1 :=
    calc _ ≤ R.J p.1 ^ 2 * (1 / R.J p.1 ^ 2) :=
          mul_le_mul (range.trans (le_self_pow₀ one two_ne_zero)) hp.1 (GlobalSystem.zero_le_along _ _ _) (sq_nonneg _)
      _ = 1 := by field_simp
  simp only [Function.comp_apply, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
private theorem Struct41.tendsto_eq_gt_nrm_pushforwardEq_one_div {y} (h : S.Struct41 y x.1) :
    Tendsto (fun p => MetricCone.nrm (S.A.pushforwardEqRes p.2 (y p.1)) / S.lam p.1) R.comapEqGtOneDef (𝓝 (nrm x)) :=
  ((Struct41.tendsto_eq_gt_nrm2 h).1.comp R.tendsto_comapEq_filter).congr fun p => by rw [GlobalSystem.nrm_pushforwardEq_eq_nrm]; rfl
private theorem Struct41.tendsto_eq_gt_dist_pushforwardEq_one {y y'} (h : S.Struct41 y x.1) (h' : S.Struct41 y' z.1) : Tendsto (fun p =>
    dist (S.A.pushforwardEqRes p.2 (y p.1)) (S.A.pushforwardEqRes p.2 (y' p.1)) / S.lam p.1) R.comapEqGtOneDef (𝓝 (dist x z)) := by
  have sq := (((h.tendsto_eq_gt_nrm_pushforwardEq_one_div.pow 2).add (h'.tendsto_eq_gt_nrm_pushforwardEq_one_div.pow 2)).sub
    ((h.tendsto_eq_gt_inner__pushforwardEq_one h').const_mul 2)).sqrt
  rw [MetricSpaceZeroMulAction.nrm_pow_eq, MetricSpaceZeroMulAction.nrm_pow_eq, ← MetricSpaceZeroMulAction.dist_pow_eq_integral_pow, Real.sqrt_sq dist_nonneg] at sq
  refine sq.congr fun p => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (Nat.cast_nonneg _)), div_pow (dist _ _), dist_pow_eq_pow_add]
  congr 1
  ring

theorem Def3.tendsto_eq_gt_dist2 (h : S.Def3 x w) (h' : S.Def3 z w') :
    Tendsto (fun p => dist (w p) (w' p) / S.lam p.1) R.comapEqGtOneDef (𝓝 (dist x z)) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  exact tendsto_eq_gt_div_lam_one_comapEq (e.add e') (fun p => dist_dist_dist_le _ _ _ _) (Struct41.tendsto_eq_gt_dist_pushforwardEq_one hy hy')
theorem Def3.tendsto_eq_gt_nrm2 (h : S.Def3 x w) : Tendsto (fun p => MetricCone.nrm (w p) / S.lam p.1) R.comapEqGtOneDef (𝓝 (nrm x)) :=
  h.tendsto_eq_gt_dist2 def_zero_eq_gt
theorem Def3.tendsto_eq_gt_inner__inner_ (h : S.Def3 x w) (h' : S.Def3 z w') :
    Tendsto (fun p => MetricCone.inner_ (w p) (w' p) / (S.lam p.1 : ℝ) ^ 2) R.comapEqGtOneDef (𝓝 (inner_ x z)) := by
  rw [MetricSpaceZeroMulAction.inner__eq]
  refine ((((h.tendsto_eq_gt_nrm2.pow 2).add (h'.tendsto_eq_gt_nrm2.pow 2)).sub ((h.tendsto_eq_gt_dist2 h').pow 2)).div_const 2).congr
    fun p => ?_
  rw [MetricCone.inner_]
  ring
theorem Def3.eq301 (h : S.Def3 x w) (h' : S.Def3 z w) : x = z :=
  dist_eq_zero.1 (tendsto_nhds_unique (h.tendsto_eq_gt_dist2 h') (by simp))
end ImpImp5

end CoreLib.NSAbsFinEq
