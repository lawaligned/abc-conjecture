module

public import Arithmetic.CoreLib.ModP.AlmostAll
public import Arithmetic.CoreLib.ModP.StepSubEq
public import Arithmetic.CoreLib.ModP.OppositeOfRVCoordsOnLeSub
import Arithmetic.CoreLib.RFiltration.StepLeStepAdd
import Arithmetic.CoreLib.RFiltration.AverageEqZero
import Arithmetic.CoreLib.RFiltration.DistAuxEqAbs
import Arithmetic.CoreLib.IntegralPowMulGaussianReal

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone

section Exact
variable {L : Type*} [ValLattice L]
private theorem stepSub_iff {z : RFiltration L} {R : ℝ} : StepSubEq z R ↔ z.Eq5 R :=
  ⟨fun h => ⟨fun _ ha => top_le_iff.1 (h.1.ge.trans (z.anti ha)), h.2⟩, fun h => ⟨h.low _ le_rfl, h.high⟩⟩
theorem StepSubEq.mono {z : RFiltration L} {R R' : ℝ} (h : StepSubEq z R) (hR : R ≤ R') : StepSubEq z R' :=
  stepSub_iff.2 ((stepSub_iff.1 h).mono hR)
theorem StepSubEq.zero_le31 {z : RFiltration L} {R : ℝ} (h : StepSubEq z R) (hL : totalOf L = 1) : 0 ≤ R := not_lt.1 fun hR => by
  have e := congrArg val (h.1.symm.trans (h.2 (-R) (by linarith)))
  rw [ValLattice.val_bot, ← totalOf, hL] at e
  exact one_ne_zero e
theorem StepSubEq.nrm_le2 {z : RFiltration L} {R : ℝ} (h : StepSubEq z R) (hL : totalOf L = 1) : nrm z ≤ R ∧ |z.average| ≤ R :=
  have le := (stepSub_iff.1 h).nrm_le2 (h.zero_le31 hL) hL.le
  ⟨le, (RFiltration.abs_average_abs_le_nrm hL z).trans le⟩
theorem StepSubEq.smul {z : RFiltration L} {R : ℝ} (h : StepSubEq z R) (c : ℝ≥0) : StepSubEq (c • z) (c * R) :=
  stepSub_iff.2 ((stepSub_iff.1 h).smul c)
theorem StepSubEq.aux30 {z : RFiltration L} {R : ℝ} (h : StepSubEq z R) (c : ℝ) : StepSubEq (z.aux30 c) (R + |c|) :=
  ⟨(stepSub_iff.1 h).low _ (by linarith [neg_abs_le c]), fun a ha => h.2 _ (by linarith [le_abs_self c])⟩
theorem StepSubEq.box {y z : RFiltration L} {R R' : ℝ} (h : StepSubEq y R) (h' : StepSubEq z R') :
    StepSubEq (y ⊞₂ z) (R + R') := by
  refine ⟨top_le_iff.1 ?_, fun a ha => ?_⟩
  · have := RFiltration.step_le_step_add y z (-R) (-R')
    rwa [h.1, h'.1, inf_idem, ← neg_add] at this
  · obtain ⟨c, h₁, h₂⟩ := exists_between ha
    rw [RFiltration.step_eq_step7]
    refine le_bot_iff.1 (iInf₂_le_of_le c h₂ (iSup_le fun b => ?_))
    rcases lt_or_ge R b with hb | hb
    · exact inf_le_of_left_le (h.2 b hb).le
    · exact inf_le_of_right_le (h'.2 _ (by linarith)).le
theorem stepSub_aux (a : ℝ≥0) (z : RFiltration L) : StepSubEq (z.aux11 a) a := stepSub_iff.2 (z.aux323 a)
theorem StepSubEq.aux_eq4 {z : RFiltration L} {a : ℝ≥0} (h : StepSubEq z a) : z.aux11 a = z := (stepSub_iff.1 h).aux_eq4
theorem dist_average_le_dist_average (hL : totalOf L = 1) (y : RFiltration L) {x : RFiltration L} (hx : x.average = 0) :
    dist y.average2 x ≤ dist y x ∧ |y.average| ≤ dist y x := by
  have e : x.average2 = x := by rw [RFiltration.average2, hx, neg_zero, RFiltration.aux_zero_eq2]
  exact ⟨by simpa only [e] using RFiltration.dist_average_le_dist_average hL y x, by simpa only [hx, sub_zero] using RFiltration.abs_average_sub_average hL y x⟩

private theorem max_abs_sub_zero_pow_le_pow {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rw [← (even_two_mul k).pow_abs t]
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (sub_nonpos.2 h), zero_pow two_ne_zero]
    positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc max (|t| - a) 0 ^ 2 ≤ |t| ^ 2 := by
        gcongr
        exact max_le (by linarith) (abs_nonneg t)
    _ = a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * a ^ (2 * m)) := by field
    _ ≤ a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * |t| ^ (2 * m)) := by gcongr
    _ = _ := by ring
theorem Pred42.dist_aux {L : Type} [ValLattice L] {x : RFiltration L} (h : Pred42 x) {σ : ℝ} (hσ : nrm x ≤ σ) {a : ℝ≥0} (ha : 0 < a)
    {k : ℕ} (hk : 1 ≤ k) : dist x (x.aux11 a) ^ 2 ≤ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k := by
  have ha' : (0 : ℝ) < a := ha
  have fact : (Nat.doubleFactorial (2 * k - 1) : ℝ) ≤ (2 * k) ^ k := by exact_mod_cast doubleFactorial_mul_sub_one k
  have := zero_le_nrm x
  calc dist x (x.aux11 a) ^ 2 = ∫ t, max (|t| - a) 0 ^ 2 ∂x.lawOn := RFiltration.dist_aux_pow_eq_integral_max_abs a x
    _ ≤ ∫ t, a ^ 2 / a ^ (2 * k) * t ^ (2 * k) ∂x.lawOn :=
        integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((h k).1.const_mul _)
          (.of_forall (max_abs_sub_zero_pow_le_pow ha' hk))
    _ ≤ a ^ 2 / a ^ (2 * k) * ((2 * k) ^ k * σ ^ (2 * k)) := by
        rw [integral_const_mul]
        gcongr
        exact (h k).2.trans (by gcongr)
    _ = _ := by rw [div_pow, mul_pow (2 * k : ℝ), ← pow_mul, ← pow_mul]; ring
private theorem mul_pow_div_pow_le_exp_sub {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 10 * √t * σ ≤ a) :
    (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq : 100 * t * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10 : ℝ) ^ 2 = 100 by norm_num] at this
  have ratio : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1 : ℝ) / 25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
theorem dist_aux_le_lamInv_of_abs_valLattice (c : ℕ) : ∀ᶠ s : Sc in abs5, ∀ {L : Type} [ValLattice L] (x : RFiltration L) (a : ℝ≥0), Pred42 x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √s.t * nrm x ≤ a → dist x (x.aux11 a) ≤ s.lamInvPow c := by
  filter_upwards [aux494, mul_lam_pow_le 1 (4 * c), zero_lt_invPow_and_antitone_invPow_and] with s ⟨ht, hl, tendstoAtTop⟩ x2 ⟨_, _, lamInvPow, _⟩ L _ x a hx ha hσ
  have h6 : 0 < s.lam := by linarith
  have h8 : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √s.t := by positivity
    have zero : x = 0 := nrm_eq_zero_iff.1   (le_antisymm (nonpos_of_mul_nonpos_right hσ root) (zero_le_nrm x))
    have range : StepSubEq x (0 : ℝ≥0) := zero ▸ ⟨RFiltration.const_rFiltration_step_eq_top (by simp), fun _ => RFiltration.const_rFiltration_step_eq⟩
    rw [range.aux_eq4, dist_self]
    exact (lamInvPow c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (lamInvPow c).le two_ne_zero).1 ?_
  calc dist x (x.aux11 a) ^ 2 ≤ a ^ 2 * (2 * ⌈s.t⌉₊ * nrm x ^ 2 / a ^ 2) ^ ⌈s.t⌉₊ :=
        hx.dist_aux le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-s.t) := by
        gcongr
        exact mul_pow_div_pow_le_exp_sub ht pos (zero_le_nrm x) hσ
    _ = (s.lam ^ c) ^ 2 * s.J⁻¹ := by rw [Real.exp_neg, Sc.t, Real.exp_log h8]
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using x2
    _ = s.lamInvPow c ^ 2 := by rw [Sc.lamInvPow, inv_pow]; field
end Exact

section Model
variable {K : Type} [Field K] {W : FieldSystem K}
theorem pred54 {x : VarPath CoordIdx} (h : x.IsTame) : Pred42 (W.F x) := fun k => by
  have law : (W.F x).lawOn = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
    refine RFiltration.lawOn_eq _ fun a => ?_
    rw [FinSystem.eq_dimOf, W.dimOf_step_eq_gaussianReal_norm h, gaussianRealZeroOneRealAbs, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    rfl
  rw [law, integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    (W.average_eq_zero_eq h).2]
  simp only [Function.comp_def, mul_pow, integral_const_mul, integral_pow_mul_gaussianReal]
  exact ⟨(integrable_eq_gt_pow2 _).const_mul _, (mul_comm _ _).le⟩
theorem leSub_top_isTame (I : Finset CoordIdx) : (VarPath.leSubOne ⊤ I).IsTame := ⟨I, VarPath.leSub_tame le_top⟩
end Model
theorem pred_ofRV {K : Type} [Field K] {W : FieldSystem K} {Γ : Type} {Z : Omega → Γ} (h : Loc Z) : Pred42 (ofRV W Z) :=
  pred54 (ker_isTame h)
theorem pred_leSub_and_nrm {K : Type} [Field K] {W : FieldSystem K} (I : Finset CoordIdx) :
    Pred42 (leSubTopDef W I) ∧ nrm (leSubTopDef W I) ^ 2 = H (coordsOn I) :=
  ⟨pred54 (leSub_top_isTame I), by rw [(nrm_eq_nrm_and (opposite_ofRV_coordsOn_leSub (W := W) I)).1, nrm_ofRV_pow_eq (isUniform_coordsOn I).1]⟩
theorem smul_aux_eq_smul2 {K : Type} [Field K] {W : FieldSystem K} (g : Ren) (a : ℝ≥0) (u : W.M.F) :
    g • u.aux11 a = (g • u).aux11 a := RFiltration.pushforward_aux_eq_aux _ (W.fintypeSubDimOf g Unit) (W.act.hom g).app_top_eq_top a u
theorem StepSubEq.condProj {K : Type} [Field K] {W : FieldSystem K} {Γ : Type} (Z : Omega → Γ) {u : W.M.F} {R : ℝ}
    (h : StepSubEq u R) : StepSubEq (condProj Z u) R := by
  lift R to ℝ≥0 using h.zero_le31 W.mass
  have cc := (zeroZero_abs_dependsOnRV_and (X := W.M.F) Z).1.isClosedConvex (zeroZero_abs_dependsOnRV_and Z).2
  have fix : DependsOnRV Z ((ModP.condProj Z u).aux11 R) := fun g hg =>
    (smul_aux_eq_smul2 g R _).trans (congrArg _ (Convexity.proj_mem cc u g hg))
  have imp2 := (RFiltration.lipschitzWith_one_aux R).dist_le_mul u (ModP.condProj Z u)
  rw [h.aux_eq4, NNReal.coe_one, one_mul] at imp2
  rw [ModP.condProj, ← Convexity.eq_proj cc fix imp2]
  exact stepSub_aux R _
theorem stepSub_imp_stepSub_pushforward {L L' : Type*} [ValLattice L] [ValLattice L'] (f : L →o L') (fn94 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    {u : RFiltration L} {δ R : ℝ} : (StepSubEq u R → StepSubEq (RFiltration.pushforward f fn94 ht u) R) ∧
      (StepEqStepMulDiv u δ R → StepEqStepMulDiv (RFiltration.pushforward f fn94 ht u) δ R) :=
  have range : StepSubEq u R → StepSubEq (RFiltration.pushforward f fn94 ht u) R := fun h =>
    ⟨(congrArg f h.1).trans ht, fun a ha => (congrArg f (h.2 a ha)).trans (RFiltration.bot_eq_bot4 f fn94)⟩
  ⟨range, fun h => ⟨fun a => congrArg f (h.1 a), range h.2⟩⟩
theorem stepSub_imp_stepSub_smul {K : Type} [Field K] {W : FieldSystem K} (g : Ren) {u : W.M.F} {δ R : ℝ} :
    (StepSubEq u R → StepSubEq (g • u) R) ∧ (StepEqStepMulDiv u δ R → StepEqStepMulDiv (g • u) δ R) :=
  stepSub_imp_stepSub_pushforward _ (W.fintypeSubDimOf g Unit) (W.act.hom g).app_top_eq_top

end CoreLib.ModP
