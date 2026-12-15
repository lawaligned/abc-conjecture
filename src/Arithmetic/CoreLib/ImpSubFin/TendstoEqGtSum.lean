module

public import Arithmetic.CoreLib.ImpSubFin.Points
public import Arithmetic.CoreLib.DegreeFn.SubSumTrivEq
public import Arithmetic.CoreLib.ProjLine.IntegralInAdd
public import Arithmetic.CoreLib.ImpSubFin.LamFinInt

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ImpSubFin
open GlobalSystem
variable {A : GlobalSystem} {σ : UltrafilterFilterLe} {d : DegreeFn A} (R : (eqGtEq6 d σ).Real)
  {𝔏 : Type} [ValLattice 𝔏] (𝔘 : ValLattice.Struct29 σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)

theorem totalOf_sub_unit_le (A : GlobalSystem) (_J : ℕ) : totalOf (A.M.Sub Unit) ≤ 1 := A.mass.le
def eqEq6 (lam : ℕ → ℕ) (y : ℕ → A.M.F) : RFiltration 𝔏 :=
  (𝔘.and16 1 (totalOf_sub_unit_le A)).choose fun J => (lam J : ℝ≥0)⁻¹ • y J

structure Struct11 (σ : UltrafilterFilterLe) (lam : ℕ → ℕ) : Prop where
  tendstoAtTop2 : Tendsto lam σ.𝒰 atTop
  le : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (lam J : ℝ) ^ 3 ≤ c * σ.u J

variable {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}
theorem Struct11.ne_zero14 (hl : Struct11 σ lam) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lam J ≠ 0 := hl.tendstoAtTop2.eventually_ne_atTop 0

private theorem inner__eqEq_lam_eqEq (hy : A.Mul2 lam c y) (hz : A.Mul2 lam c z) :
    inner_ (eqEq6 𝔘 lam y) (eqEq6 𝔘 lam z) = fn139 σ.𝒰 (fun J => inner_ ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)) ∧
      (𝔘.and16 1 (totalOf_sub_unit_le A)).choose (fun J => (lam J : ℝ≥0)⁻¹ • y J ⊞₂ (lam J : ℝ≥0)⁻¹ • z J) =
        eqEq6 𝔘 lam y ⊞₂ eqEq6 𝔘 lam z ∧
      ∀ a, (eqEq6 𝔘 lam y).step a = ⨅ b ∈ Set.Iio a, 𝔘.cls fun J => ((lam J : ℝ≥0)⁻¹ • y J).step b :=
  (𝔘.and16 1 (totalOf_sub_unit_le A)).choose_spec _ _ fun ε hε => ⟨c, .of_forall fun J => by
    rw [RFiltration.Eq5.aux_eq4 (hy.aux241 J), RFiltration.Eq5.aux_eq4 (hz.aux241 J), dist_self, dist_self]
    exact ⟨hε.le, hε.le⟩⟩

theorem eqEq_step_eq (hl : Struct11 σ lam) (hy : A.Mul2 lam c y) (β : ℝ) :
    (eqEq6 𝔘 lam y).step β = ⨅ b ∈ Set.Iio β, 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [(inner__eqEq_lam_eqEq 𝔘 hy hy).2.2]
  exact iInf_congr fun b => iInf_congr fun _ =>
    𝔘.eq405 (hl.ne_zero14.mono fun J tendstoAtTop => RFiltration.ge_zero_inv_smul tendstoAtTop _ _)
theorem eqEq_step_le_eq_gt (hl : Struct11 σ lam) (hy : A.Mul2 lam c y) {b β : ℝ} (h : b < β) :
    (eqEq6 𝔘 lam y).step β ≤ 𝔘.cls fun J => (y J).step (b * lam J) :=
  (eqEq_step_eq 𝔘 hl hy β).le.trans (iInf₂_le b h)
theorem cls_eq_gt_step (hl : Struct11 σ lam) (hy : A.Mul2 lam c y) (β : ℝ) :
    (𝔘.cls fun J => (y J).step (β * lam J)) ≤ (eqEq6 𝔘 lam y).step β := by
  rw [eqEq_step_eq 𝔘 hl hy]
  exact le_iInf₂ fun _ hb => OrderHomClass.mono 𝔘.cls fun J =>
    (y J).anti (mul_le_mul_of_nonneg_right (le_of_lt hb) (lam J).cast_nonneg)
theorem eqEq_lam (hl : Struct11 σ lam) (hy : A.Mul2 lam c y) : (eqEq6 𝔘 lam y).Eq5 c where
  low a ha := by
    refine top_le_iff.1 (𝔘.top_eq_top.ge.trans (le_trans (𝔘.eq405 ?_).le (cls_eq_gt_step 𝔘 hl hy a)))
    filter_upwards [hl.ne_zero14] with J tendstoAtTop
    rw [← RFiltration.ge_zero_inv_smul tendstoAtTop, (hy.aux241 J).low a ha, Pi.top_apply]
  high a ha := by
    obtain ⟨b, h₁, h₂⟩ := exists_between ha
    refine le_bot_iff.1 ((eqEq_step_le_eq_gt 𝔘 hl hy h₂).trans ((𝔘.eq405 ?_).trans 𝔘.eq_bot_eq_bot).le)
    filter_upwards [hl.ne_zero14] with J tendstoAtTop
    rw [← RFiltration.ge_zero_inv_smul tendstoAtTop, (hy.aux241 J).high b h₁, Pi.bot_apply]
theorem lamLam (hl : Struct11 σ lam) (hy : A.Mul2 lam c y) (hz : A.Mul2 lam c z) :
    Tendsto (fun J => inner_ (y J) (z J) / (lam J : ℝ) ^ 2) σ.𝒰 (𝓝 (inner_ (eqEq6 𝔘 lam y) (eqEq6 𝔘 lam z))) := by
  have bound : ∀ J, |inner_ ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)| ≤ c * c := fun J =>
    (abs_inner__abs_le_nrm_mul_nrm _ _).trans (mul_le_mul ((hy.aux241 J).nrm_le2 c.cast_nonneg (totalOf_sub_unit_le A J))
      ((hz.aux241 J).nrm_le2 c.cast_nonneg (totalOf_sub_unit_le A J)) (zero_le_nrm _) c.cast_nonneg)
  rw [(inner__eqEq_lam_eqEq 𝔘 hy hz).1]
  refine (tendsto5 σ.𝒰 (.of_forall bound)).congr' (hl.ne_zero14.mono fun J _ => ?_)
  simp only [inner__smul_eq_inner_, NNReal.coe_inv, NNReal.coe_natCast]
  ring
private theorem eqEq_lam_eq_gt (hl : Struct11 σ lam) : (eqEq6 𝔘 lam fun J => (RFiltration.const (lam J) : A.M.F)) = RFiltration.const 1 := by
  have hy := Mul2.const A lam
  ext β
  rcases le_or_gt β 1 with h | h
  · rw [RFiltration.const_rFiltration_step_eq_top h]
    refine top_le_iff.1 (𝔘.top_eq_top.ge.trans (le_trans (congrArg _ (funext fun J => ?_)).ge (cls_eq_gt_step 𝔘 hl hy β)))
    exact RFiltration.const_rFiltration_step_eq_top (mul_le_of_le_one_left (lam J).cast_nonneg h)
  · rw [RFiltration.const_rFiltration_step_eq h, (eqEq_lam 𝔘 hl hy).high β (by simpa using h)]
theorem lamTendstoEq (hl : Struct11 σ lam) (hy : A.Mul2 lam c y) :
    Tendsto (fun J => (y J).average / lam J) σ.𝒰 (𝓝 (eqEq6 𝔘 lam y).average) := by
  have lim := lamLam 𝔘 hl ((Mul2.const A lam).aux217 (Nat.le_add_left 1 c)) (hy.aux217 (Nat.le_add_right c 1))
  rw [eqEq_lam_eq_gt 𝔘 hl, RFiltration.inner__const_eq_mul, one_mul] at lim
  refine lim.congr' (hl.ne_zero14.mono fun J tendstoAtTop => ?_)
  simp only [RFiltration.inner__const_eq_mul]
  field_simp
theorem lamLam2 (hl : Struct11 σ lam) (hy : A.Mul2 lam c y) (hz : A.Mul2 lam c z) :
    eqEq6 𝔘 lam (fun J => y J ⊞₂ z J) = eqEq6 𝔘 lam y ⊞₂ eqEq6 𝔘 lam z := by
  have _ := hl
  rw [← (inner__eqEq_lam_eqEq 𝔘 hy hz).2.1, eqEq6]
  simp only [smul_eq_smul]
theorem lam3 (hl : Struct11 σ lam) (hy : A.Mul2 lam c y) (hz : A.Mul2 lam c z) (ξ : ℝ≥0) :
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) σ.𝒰 (𝓝 (dist (ξ • eqEq6 𝔘 lam y) (eqEq6 𝔘 lam z))) := by
  have expand : ∀ {L : Type} [ValLattice L] (a b : RFiltration L), dist (ξ • a) b ^ 2 = ξ ^ 2 * inner_ a a + inner_ b b - 2 * ξ * inner_ a b :=
    fun a b => by rw [dist_pow_eq_pow_add, nrm_smul_eq_mul_nrm, inner__smul_eq_mul_inner_, inner__eq_nrm_pow2, inner__eq_nrm_pow2]; ring
  have lim := ((((lamLam 𝔘 hl hy hy).const_mul ((ξ : ℝ) ^ 2)).add (lamLam 𝔘 hl hz hz)).sub
    ((lamLam 𝔘 hl hy hz).const_mul (2 * (ξ : ℝ)))).sqrt
  rw [← expand, Real.sqrt_sq dist_nonneg] at lim
  refine lim.congr fun J => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (lam J).cast_nonneg), div_pow, expand]
  congr 1
  ring
theorem eqEq_lam_eq_gt_eqEq_step_eq (hl : Struct11 σ lam) (hy : A.Mul2 lam c y) (g : ℕ → RenamingGroup CoordIdx) {γ₀ : 𝔏 → 𝔏}
    (h : ∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) (β : ℝ) :
    (eqEq6 𝔘 lam fun J => A.toFieldSystem.eqEq9 (g J) (y J)).step β = γ₀ ((eqEq6 𝔘 lam y).step β) := by
  obtain ⟨γ, hγ, subLe⟩ := 𝔘.eq491 𝔘 (fun J => (A.act.hom (g J)).app Unit) 1 (.of_forall fun J =>
    ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by simp only [FinSystem.eq_dimOf, A.fintypeSubDimOf, one_mul, le_refl]⟩)
  obtain rfl : γ₀ = γ := funext fun S => by
    obtain ⟨S, rfl⟩ := 𝔘.surj S
    rw [h, hγ]
  have anti : Antitone fun b : Set.Iio β => 𝔘.cls fun J => (y J).step (b * lam J) := fun _ _ hb =>
    OrderHomClass.mono 𝔘.cls fun J => (y J).anti (mul_le_mul_of_nonneg_right hb (lam J).cast_nonneg)
  rw [eqEq_step_eq 𝔘 hl hy, eqEq_step_eq 𝔘 hl (hy.eqEq9 g), iInf_subtype', iInf_subtype',
    ValLattice.iInf_eq_iInf3 γ.mono subLe anti.directed_ge]
  exact iInf_congr fun b => (hγ _).symm

theorem mul_lam {r : ℕ → ℕ} (hy : ∀ J, A.RangeStepFinite (y J) ∧ ProjLine.IntegralIn (y J) (r J) ∧ r J ≤ c * lam J) :
    A.Mul2 lam c y := fun J => ⟨(hy J).1, (hy J).2.1.aux217 (hy J).2.2⟩
theorem tendsto_eq_gt_average (hl : Struct11 σ lam) (hz : A.Mul2 lam c z) {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => (z J).average * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 (ξ • eqEq6 𝔘 lam z).average) := by
  rw [RFiltration.smul_average_eq_mul]
  refine (hx.mul (lamTendstoEq 𝔘 hl hz)).congr' (hl.ne_zero14.mono fun J tendstoAtTop => ?_)
  field_simp

theorem aux475 (hl : Struct11 σ lam) {r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hz : ∀ J, A.RangeStepFinite (z J) ∧ ProjLine.IntegralIn (z J) (r J) ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ l : ImpSubFin A σ, l.ExistsSubLe ∧ R.U l = ((fam R 𝔘).rFiltrationImp (ξ • eqEq6 𝔘 lam z)).pt.1 ∧
      ∀ J U, A.Struct70 U →
        d.prodOnePullbackDef (l.S J) (l.t J) U = d.prodOnePullbackDef (boxProdEqGtStepSub (z J) (r J)) (powSubDef (x J) (r J)) U := by
  have T : LamFinInt σ lam c z r x ξ :=
    ⟨hl.le, fun J => (hz J).1, fun J => (hz J).2.1, fun J => (hz J).2.2.1, fun J => (hz J).2.2.2, hx⟩
  have hs : A.Mul2 lam c z := mul_lam fun J => ⟨T.fin J, T.int J, T.range J⟩
  refine ⟨T.eqGt14, T.existsSub, ?_, fun _ _ _ => rfl⟩
  have mem := (T.existsSub.U R).1
  have x2 := fun S => ((fam R 𝔘).pure S).1
  have low : ∀ b b', b' < b →
      R.C.powerOf (-(ξ * b')) ((fam R 𝔘).inclOf ((eqEq6 𝔘 lam z).step b)) ≤ R.U T.eqGt14 := fun b b' hb => by
    have word := fun J => (T.fin J).2 (b' * lam J)
    refine ((Closed2.powerOf_le_powerOf_iff _ (x2 _) (x2 _)).2 ((fam R 𝔘).inclOf.mono (eqEq_step_le_eq_gt 𝔘 hl hs hb))).trans ?_
    rw [fam_inclOf_cls_eq R 𝔘 _ word]
    exact (R.eqPowerOfSub _ _).ge.trans (R.mono (T.mul_aux_le_eqGt b' word fun _ => le_rfl))
  have le : ((fam R 𝔘).rFiltrationImp (ξ • eqEq6 𝔘 lam z)).pt.1 ≤ R.U T.eqGt14 := by
    refine (fam R 𝔘).rFiltration_one_le ((eqEq_lam 𝔘 hl hs).smul ξ) mem fun β => ?_
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [MetricCone.zero_ge_zero_smul, RFiltration.zero_rFiltration_step_zero]
      split_ifs with hβ
      · have := low (-c) (-c - 1) (sub_one_lt _)
        rw [(eqEq_lam 𝔘 hl hs).low _ le_rfl] at this
        exact (Closed2.powerOf_le_powerOf2 (by simpa using hβ) (x2 _)).trans this
      · rw [Place2.inclOf_bot_eq_bot, Closed2.powerOf_bot_sub_eq_bot]
        exact bot_le
    · have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
      refine Closed2.le168 mem fun ε hε => ?_
      have := low (β / ξ) ((β - ε) / ξ) (by gcongr; linarith)
      rw [mul_div_cancel₀ _ pos.ne'] at this
      rw [RFiltration.smul_step_step hξ, show -β = -ε + -(β - ε) by ring, Closed2.powerOf_add_powerOf _ _ (x2 _)]
      exact (Closed2.powerOf_le_powerOf_iff _ (R.C.fintypeMemPowerOf _ _ (x2 _)) (R.mem _)).2 this
  refine (Closed2.eq178 ((fam R 𝔘).rFiltrationImp _).pt.2 mem le ?_).symm
  exact (T.le181 R (tendsto_eq_gt_average 𝔘 hl hs hx)).trans ((fam R 𝔘).rFiltration_eq_average _).ge
theorem tendsto_eq_gt_prodOne {l : ImpSubFin A σ} (h : l.ExistsSubLe) (U : ℕ → A.M.Sub Unit) (hU : ∀ J, A.Struct70 (U J)) :
    Tendsto (fun J => d.prodOnePullbackDef (l.S J) (l.t J) (U J) / σ.u J) σ.𝒰 (𝓝 (R.C.limUnderAtTopEqGtPow (R.U (aux36 U hU)) (R.U l))) := by
  obtain ⟨mem, ⟨φ₀, hφ₀⟩, fn269⟩ := h.U R
  obtain ⟨pure, rk⟩ := memAnd_aux_and_tendsto R U hU
  obtain ⟨C, hC⟩ := l.norm
  obtain ⟨φ, h₀, h₁, h₂⟩ : ∃ φ, 0 ≤ φ ∧ φ₀ ≤ φ ∧ C ≤ φ := ⟨max 0 (max φ₀ C), by simp, by simp, by simp⟩
  have value := (Closed2.pow_powerOf_sub_mem pure mem φ).2
  rw [← Closed2.limUnder_eq_pow_powerOf pure mem (Closed2.Bounded2.mono hφ₀ h₁).2, Closed2.pow_unit_eq2, mul_comm] at value
  have lim := (fn269.sub (tendsto_eq_gt_prodOne_aux_fromCols_zeroLe R h hU φ)).add (rk.mul (σ.tendsto_eq_gt_log4 φ))
  have err := (((UltrafilterFilterLe.ExistsFilterPow.eq_gt_mul2 l.rank 2).add σ.existsFilter_eq_gt_one).tendsto_eq_gt_mulLog_div_zero).const_mul 3
  rw [mul_zero] at err
  rw [value]
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err)
  filter_upwards [hC, h.map_sub_unit_eq, σ.zero_lt2] with J tendstoAtTop top hu
  have norm : AbsLeDef (l.t J) (zeroLeExp (σ.u J) φ) := fun k i => (tendstoAtTop k i).trans <| by
    rw [zeroLeExp, ite_eq_left h₀, Rat.cast_intCast]
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h₂ hu.le)).trans (Int.le_ceil _)
  have h6 := d.abs_prodOne_sub_prodOne_sub_prodOne_aux (l.word J) top (hU J) (zero_lt_zeroLe2 (σ.u J) φ) norm
  rw [Fintype.card_fin] at h6
  rw [Real.dist_eq, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div, ← sub_div, abs_div, abs_of_pos hu,
    abs_sub_comm]
  gcongr

section Sum
variable {v : Place2 𝔏} {n : v.T.toSubUnitFintype.X} {φ : ℝ} {χ : ℕ → A.M.Sub Unit → ℝ}
  (lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.Struct70 (U J)) →
    Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (v.T.limUnderAtTopEqGtPow (v.inclOf (𝔘.cls U)) n.pt.1)))
include lim

theorem abs_step_sub_step (hy : ∀ J, A.RangeStepFinite (y J)) (hb : v.T.Bounded2 n.pt.1 φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ a b, a ≤ b → |χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε := by
  have h6 : ∀ J, ∃ a b, a ≤ b ∧ (|χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε → ∀ a b, a ≤ b →
        |χ J ((y J).step a) - χ J ((y J).step b)| ≤ φ * (val ((y J).step a) - val ((y J).step b)) + ε) := fun J => by
    by_contra! h
    obtain ⟨-, a, b, hab, fn136⟩ := h 0 0 le_rfl
    exact fn136.not_ge (h a b hab).1
  choose a b hab h6 using h6
  have left := ((lim _ fun J => (hy J).2 (a J)).sub (lim _ fun J => (hy J).2 (b J))).abs
  have right := (((𝔘.tendsto_eq_gt4 fun J => (y J).step (a J)).sub
    (𝔘.tendsto_eq_gt4 fun J => (y J).step (b J))).const_mul φ).add_const ε
  have lt := (v.aux419 hb
    (OrderHomClass.mono 𝔘.cls fun J => (y J).anti (hab J))).trans_lt (lt_add_of_pos_right _ hε)
  exact (left.eventually_lt right lt).mono fun J tendstoAtTop => h6 J tendstoAtTop.le

theorem tendsto_eq_gt_integral_zero (hl : Struct11 σ lam) (hy : A.Mul2 lam c y) (hφ : 0 ≤ φ) (hb : v.T.Bounded2 n.pt.1 φ)
    (h0 : v.fn269 n = 0) (bot : ∀ J, χ J ⊥ = 0) (top : ∀ J, χ J ⊤ = 0) :
    Tendsto (fun J => ∫ a, χ J (((lam J : ℝ≥0)⁻¹ • y J).step a)) σ.𝒰 (𝓝 (v.b (eqEq6 𝔘 lam y) n)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K, hK, small⟩ := ((eventually_ge_atTop (c + 1)).and ((tendsto_const_div_atTop_nhds_zero_nat
    ((c + 1) * (2 * dist n PosPath.o + 2 * φ))).eventually_lt_const (show 0 < ε / 3 by positivity))).exists
  have hK' : (c : ℝ) + 1 ≤ K := by exact_mod_cast hK
  have h6 : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK'
  obtain ⟨δ, hδ, h8⟩ : ∃ δ : ℝ, 0 < δ ∧ K * δ = c + 1 := ⟨(c + 1) / K, by positivity, by field_simp⟩
  have δ₁ : δ ≤ 1 := le_of_mul_le_mul_left (by rw [h8, mul_one]; exact hK') h6
  rw [← h8, mul_assoc, mul_div_cancel_left₀ _ h6.ne'] at small
  have imp2 := v.aux272 (eqEq_lam 𝔘 hl hy) hδ hφ h0 hb
    (C := fun i => 𝔘.cls fun J => (y J).step (i * δ * lam J))
    (fun i => eqEq_step_le_eq_gt 𝔘 hl hy (by push_cast; linarith)) (fun i => cls_eq_gt_step 𝔘 hl hy _) (K := K) (by linarith)
  have x2 := (tendsto_finsetSum (Finset.Ioc (-(K : ℤ)) K) fun i _ =>
    lim _ fun J => (hy J).1.2 (i * δ * lam J)).const_mul δ
  have hη : 0 < ε / 3 / (2 * (c + 1)) := by positivity
  filter_upwards [Metric.tendsto_nhds.1 x2 (ε / 3) (by positivity), hl.ne_zero14,
    abs_step_sub_step 𝔘 lim (fun J => (hy J).1.smul (lam J : ℝ≥0)⁻¹) hb hη] with J h₁ ne subLe
  have h₂ := (hy.aux241 J).aux199 ((hy J).1.smul _).1 hδ hφ (χ J) (bot J) (top J) subLe (K := K)
    (by linarith)
  have e : δ * (2 * K * (ε / 3 / (2 * (c + 1)))) = ε / 3 := by rw [← h8]; field_simp
  have m : totalOf (A.M.Sub Unit) = 1 := A.mass
  simp only [RFiltration.ge_zero_inv_smul ne _ (_ * δ), m, mul_add δ, e] at h₂
  rw [Real.dist_eq, abs_lt] at h₁ ⊢
  rw [abs_le] at h₂ imp2
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, imp2.1, imp2.2]
end Sum

theorem tendsto_eq_gt_sum_mem_ioc_sub (hl : Struct11 σ lam) {r : ℕ → ℕ} (hr : ∀ J, r J ≤ c * lam J) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 0)) : Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), FinSystem.dimOf ((y J).step i) * a J) / (lam J * σ.u J)) σ.𝒰 (𝓝 0) := by
  have lim := ha.abs.const_mul (2 * c : ℝ)
  rw [abs_zero, mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hl.ne_zero14] with J tendstoAtTop
  have pos : (0 : ℝ) < lam J := by positivity
  have bound : ∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), FinSystem.dimOf ((y J).step i) ≤ 2 * c * lam J := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => (ValLattice.le_totalOf2 _).trans (totalOf_sub_unit_le A J)).trans ?_
    have := hr J
    rw [nsmul_eq_mul, mul_one, Int.card_Ioc, mul_assoc]
    exact_mod_cast (by omega : ((r J : ℤ) - -(r J : ℤ)).toNat ≤ 2 * (c * lam J))
  rw [← Finset.sum_mul, mul_div_mul_comm, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun i _ => FinSystem.zero_le_dimOf _) pos.le)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 bound) (abs_nonneg _)

theorem tendsto_eq_gt_sum2 (hl : Struct11 σ lam) {l : ImpSubFin A σ} (h : l.ExistsSubLe) {r : ℕ → ℕ}
    (hy : ∀ J, A.RangeStepFinite (y J) ∧ ProjLine.IntegralIn (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.powerOf (R.C.toSubUnitFintype.fn269 (R.U l)) (R.U l)) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 (R.C.toSubUnitFintype.fn269 (R.U l)))) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.prodOnePullbackDef (l.S J) (l.t J) ((y J).step i) -
      FinSystem.dimOf ((y J).step i) * a J)) / (lam J * σ.u J)) σ.𝒰 (𝓝 ((fam R 𝔘).b (eqEq6 𝔘 lam y) n)) := by
  obtain ⟨mem, ⟨φ, hφ⟩, fn269⟩ := h.U R
  let χ : ℕ → A.M.Sub Unit → ℝ := fun J U =>
    (d.prodOnePullbackDef (l.S J) (l.t J) U - FinSystem.dimOf U * d.prodOneSubDimOf (l.S J) (l.t J)) / σ.u J
  have bot : ∀ J, χ J ⊥ = 0 := fun J => by simp [χ, d.prodOne_bot_eq_zero (l.word J), FinSystem.dimOf_bot_sub_eq]
  have top : ∀ J, χ J ⊤ = 0 := fun J => by simp [χ, d.prodOne_top_eq_prodOne, show FinSystem.dimOf (⊤ : A.M.Sub Unit) = 1 from A.mass]
  have lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.Struct70 (U J)) →
      Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (R.C.limUnderAtTopEqGtPow ((fam R 𝔘).inclOf (𝔘.cls U)) n.pt.1)) := fun U hU => by
    obtain ⟨pure, rk⟩ := memAnd_aux_and_tendsto R U hU
    rw [fam_inclOf_cls_eq R 𝔘 U hU, hn, ← neg_neg (R.C.toSubUnitFintype.fn269 _), Closed2.limUnder_powerOf_sub_eq pure mem, neg_mul, mul_comm]
    exact ((tendsto_eq_gt_prodOne R h U hU).sub (rk.mul fn269)).congr fun J => by simp only [χ]; ring
  have hb : R.C.Bounded2 n.pt.1 (|φ| + |R.C.toSubUnitFintype.fn269 (R.U l)|) :=
    hn ▸ (Closed2.Bounded2.mono hφ (le_abs_self φ)).powerOf (R.mem l) _
  have h0 : (fam R 𝔘).fn269 n = 0 := by
    change R.C.toSubUnitFintype.fn269 n.pt.1 = 0
    rw [hn, Closed2.powerOf_eq_sub_mul _ mem]
    simp
  have main := tendsto_eq_gt_integral_zero 𝔘 (v := fam R 𝔘) lim hl (mul_lam hy) (by positivity) hb h0 bot top
  have diff : Tendsto (fun J => (d.prodOneSubDimOf (l.S J) (l.t J) - a J) / σ.u J) σ.𝒰 (𝓝 0) := by
    simpa only [sub_div, sub_self] using fn269.sub ha
  have sum := main.add (tendsto_eq_gt_sum_mem_ioc_sub (y := y) hl (fun J => (hy J).2.2) diff)
  rw [add_zero] at sum
  refine sum.congr' (hl.ne_zero14.mono fun J tendstoAtTop => ?_)
  simp only [RFiltration.ge_zero_inv_smul tendstoAtTop]
  rw [Measure.integral_comp_mul_right (fun a => χ J ((y J).step a)), (hy J).2.1.integral_eq _ (bot J) (top J),
    abs_of_nonneg (by positivity), smul_eq_mul, ← Finset.sum_div, ← div_eq_inv_mul, div_div, mul_comm (σ.u J),
    ← add_div, ← Finset.sum_add_distrib]
  exact congrArg (· / _) (Finset.sum_congr rfl fun i _ => by ring)

theorem tendsto_eq_gt_sum3 (hl : Struct11 σ lam) {l : ImpSubFin A σ} (h : l.ExistsSubLe) {r : ℕ → ℕ}
    (hy : ∀ J, A.RangeStepFinite (y J) ∧ ProjLine.IntegralIn (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.powerOf (R.C.toSubUnitFintype.fn269 (R.U l)) (R.U l)) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.prodOnePullbackDef (l.S J) (l.t J) ((y J).step i) -
      FinSystem.dimOf ((y J).step i) * (R.C.toSubUnitFintype.fn269 (R.U l) * σ.u J))) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((fam R 𝔘).b (eqEq6 𝔘 lam y) n)) :=
  tendsto_eq_gt_sum2 R 𝔘 hl h hy n hn <| tendsto_const_nhds.congr' <|
    σ.zero_lt2.mono fun _ hu => (mul_div_cancel_right₀ _ hu.ne').symm

end ImpSubFin
end CoreLib
