module

public import Arithmetic.CoreLib.NSAbsFinEq.ExistsStructLam
public import Arithmetic.CoreLib.NSAbsFinEq.TendstoComapEqFilter
import Arithmetic.CoreLib.NSAbsFinEq.IntegralInAux
import Arithmetic.CoreLib.NSAbsFinEq.AbsOneDivLam

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq

open MetricCone NSAbsDivLam
namespace ImpImp5
variable {R : UltrafilterFilterLeAtTopImp} (S : ImpImp5 R)
abbrev eqEq23 := CoreLib.NSAbsFinEq.eqEq23 R S.lam S.A
abbrev And2 := CoreLib.NSAbsFinEq.And2 S.d R S.lam
abbrev Struct41 := CoreLib.NSAbsFinEq.Struct41 S.d R S.lam
abbrev Pred23 := CoreLib.NSAbsFinEq.Pred23 S.d R S.lam
abbrev Struct8 := CoreLib.NSAbsFinEq.Struct8 S.d R S.lam
abbrev lam2 := CoreLib.NSAbsFinEq.lam2 S.d R S.lam
def ht (y : ℕ → S.A.M.F) : ℝ := fn139 R.U fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)

theorem lipschitzWith_one_eq_gt_smul (g : ProjectiveVarieties) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => g i • y :=
  (S.A.toFieldSystem.isometry_eqEq (g i)).lipschitzWith
theorem aux485 (g : ProjectiveVarieties) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (g i • (0 : S.A.M.F)) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [FieldSystem.smul_eq11, FieldSystem.aux485, dist_self, mul_zero]⟩
def eqGtSmulOneTheorem (g : ProjectiveVarieties) : S.eqEq23 → S.eqEq23 := (separationQuotientBddExistsNamespace.eq491 (fun i y => g i • y) 1 (S.lipschitzWith_one_eq_gt_smul g) (S.aux485 g)).choose
theorem lipschitzWith_one_aux (a : ℝ≥0) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => (y.aux11 (a * S.lam i)).average2 :=
  .of_dist_le_mul fun y z => (RFiltration.dist_average_le_dist_average (totalOf_eq_one S.A) _ _).trans ((RFiltration.lipschitzWith_one_aux _).dist_le_mul y z)
theorem aux484 (a : ℝ≥0) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (((0 : S.A.M.F).aux11 (a * S.lam i)).average2) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [NSAbsDivLam.aux484, RFiltration.zero_rFiltration_average_eq, dist_self, mul_zero]⟩
def eqGtAux (a : ℝ≥0) : S.eqEq23 → S.eqEq23 :=
  (separationQuotientBddExistsNamespace.eq491 (fun i y => (y.aux11 (a * S.lam i)).average2) 1 (S.lipschitzWith_one_aux a) (S.aux484 a)).choose

private abbrev fn153 := BddExistsFilter R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)

private theorem lipschitzWith_one_eqGt (g : ProjectiveVarieties) : LipschitzWith 1 (S.eqGtSmulOneTheorem g) :=
  (separationQuotientBddExistsNamespace.eq491 _ 1 (S.lipschitzWith_one_eq_gt_smul g) (S.aux485 g)).choose_spec.1

private def fn153.map {S : ImpImp5 R} (f : ℕ → S.A.M.F → S.A.M.F) (subLe : ∀ i, LipschitzWith 1 (f i))
    (zero : ∀ i, f i 0 = 0) (p : S.fn153) : S.fn153 :=
  ⟨fun i => f i (p.val i), p.bdd.imp fun _ h => h.mono fun i hi => le_trans
    (mul_le_mul_of_nonneg_left (by simpa [zero] using (subLe i).dist_le_mul (p.val i) 0) (abs_nonneg _)) hi⟩
private def fn153.eqEq9 {S : ImpImp5 R} (g : ProjectiveVarieties) : S.fn153 → S.fn153 :=
  fn153.map (fun i y => g i • y) (S.lipschitzWith_one_eq_gt_smul g) fun i => S.A.toFieldSystem.aux485 (g i)
private def fn153.aux11 {S : ImpImp5 R} (a : ℝ≥0) : S.fn153 → S.fn153 :=
  fn153.map (fun i y => (y.aux11 (a * S.lam i)).average2) (S.lipschitzWith_one_aux a) fun i => by rw [NSAbsDivLam.aux484, RFiltration.zero_rFiltration_average_eq]

private theorem eqGt_eq_eqEq (g : ProjectiveVarieties) (p : S.fn153) : S.eqGtSmulOneTheorem g (separationQuotientBddExistsNamespace.mk p) = separationQuotientBddExistsNamespace.mk (p.eqEq9 g) :=
  (separationQuotientBddExistsNamespace.eq491 _ 1 (S.lipschitzWith_one_eq_gt_smul g) (S.aux485 g)).choose_spec.2 p _ fun _ => rfl
private theorem eqGt_eq_aux (a : ℝ≥0) (p : S.fn153) : S.eqGtAux a (separationQuotientBddExistsNamespace.mk p) = separationQuotientBddExistsNamespace.mk (p.aux11 a) :=
  (separationQuotientBddExistsNamespace.eq491 _ 1 (S.lipschitzWith_one_aux a) (S.aux484 a)).choose_spec.2 p _ fun _ => rfl

variable {S} {x z : S.eqEq23} {y y' : ℕ → S.A.M.F}
private theorem fn153.tendsto_eq_gt_dist2 (p q : S.fn153) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (separationQuotientBddExistsNamespace.mk p) (separationQuotientBddExistsNamespace.mk q))) :=
  (separationQuotientBddExistsNamespace.tendsto_eq_gt_dist2 p q).congr fun i => abs_one_div_lam S i _

private theorem fn153.rep (p : S.fn153) (h : S.And2 y)
    (e : Tendsto (fun i => dist (p.val i) (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.Struct41 y (separationQuotientBddExistsNamespace.mk p) := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨h, ⟨1 + C, ?_⟩, separationQuotientBddExistsNamespace.eq_iff_tendsto_eq_gt_abs_mul.2 (e.congr fun i => (abs_one_div_lam S i _).symm)⟩
  filter_upwards [hC, e.eventually_le_const one_pos] with i h₁ h₂
  rw [abs_one_div_lam] at h₁ ⊢
  refine (div_le_div_of_nonneg_right (dist_triangle_left (y i) 0 (p.val i)) (Nat.cast_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add h₂ h₁

private theorem eq_gt_average_eq (h : (fun i => (y i).average) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    (fun i => (y' i).average) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have diff : (fun i => (y i).average - (y' i).average) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (RFiltration.abs_average_sub_average (totalOf_eq_one S.A) _ _).trans (le_abs_self _))
  simpa using h.sub (diff.trans_isLittleO (eq_filter_eq_gt S e))

private theorem aux161 {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (y' i) ≤ c) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_eq_gt_div_lam_filter_zero S (h.mono fun _ hi => (abs_of_nonneg dist_nonneg).trans_le hi)

private theorem And2.eq_gt_eq_filter_eq_gt_lam (h : S.And2 y) (fin : ∀ i, S.A.RangeStepFinite (y' i)) {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.zero_le2 (fin i))).trans_le ((le i).trans (le_abs_self _)))) (h.height.const_mul_left t)

theorem Struct41.tendsto_eq_gt_dist2 (h : S.Struct41 y x) (h' : S.Struct41 y' z) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  exact fn153.tendsto_eq_gt_dist2 ⟨y, b⟩ ⟨y', b'⟩
theorem Struct41.tendsto_eq_gt_inner__inner_ (h : S.Struct41 y x) (h' : S.Struct41 y' z) :
    Tendsto (fun i => MetricCone.inner_ (y i) (y' i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (MetricCone.inner_ x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  refine (separationQuotientBddExistsNamespace.tendsto_eq_gt_inner__inner_ ⟨y, b⟩ ⟨y', b'⟩).congr fun i => ?_
  rw [one_div, inv_pow, inv_mul_eq_div]
theorem Struct41.tendsto_eq_gt_nrm2 (h : S.Struct41 y x) :
    Tendsto (fun i => MetricCone.nrm (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (MetricCone.nrm x)) ∧
    Tendsto (fun i => MetricCone.nrm (y i).average2 / S.lam i) (R.U : Filter ℕ) (𝓝 (MetricCone.nrm x)) ∧
    Tendsto (fun i => dist (y i) (y i).average2 / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  have centre : Tendsto (fun i => dist (y i) (y i).average2 / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [dist_average_eq_abs_average_abs (totalOf_eq_one S.A)] using h.1.mean.abs_left.tendsto_div_nhds_zero
  have mulAddTheoremComm : Tendsto (fun i => MetricCone.nrm (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (MetricCone.nrm x)) := by
    obtain ⟨-, b, rfl⟩ := h
    exact (separationQuotientBddExistsNamespace.tendsto_eq_gt_nrm2 ⟨y, b⟩).congr fun i => abs_one_div_lam S i _
  refine ⟨mulAddTheoremComm, mulAddTheoremComm.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) centre), centre⟩
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ 0) (Nat.cast_nonneg _)
theorem And2.tendsto_eq_gt_div7 (h : S.And2 y) :
    Tendsto (fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (S.ht y)) ∧ 0 ≤ S.ht y := by
  obtain ⟨C, hC⟩ := abs_div_lam_pow S h.height
  have lim := tendsto5 R.U hC
  exact ⟨lim, ge_of_tendsto lim ((zero_lt_lam_mul S).mono fun i hi => div_nonneg (S.d.zero_le2 (h.fin i)) hi.le)⟩
theorem And2.eq103 (h : S.And2 y) (hb : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), MetricCone.nrm (y i) ≤ C * S.lam i) :
    ∃ x, S.Struct41 y x := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨_, h, ⟨C, ?_⟩, rfl⟩
  filter_upwards [hC, one_le_lam S] with i hi h₁
  rwa [abs_one_div_lam, div_le_iff₀ (by linarith)]
theorem Struct41.aux474 (h : S.Struct41 y x) (h' : S.And2 y')
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.Struct41 y' x := by
  obtain ⟨-, b, rfl⟩ := h
  exact fn153.rep ⟨y, b⟩ h' e
theorem and_integralIn_and_filter (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.RangeStepFinite (y i) ∧ ProjLine.IntegralIn (y i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (hm : (fun i => (y i).average) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (hD : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ y', S.And2 y' ∧ (∀ i, ProjLine.IntegralIn (y' i) (ρ i)) ∧ ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  classical
  set y' : ℕ → S.A.M.F := fun i => if S.A.RangeStepFinite (y i) ∧ ProjLine.IntegralIn (y i) (ρ i) then y i else 0
  have good : ∀ i, S.A.RangeStepFinite (y' i) ∧ ProjLine.IntegralIn (y' i) (ρ i) := fun i => by
    simp only [y']
    split_ifs with hi
    exacts [hi, ⟨.trivObj, ProjLine.IntegralIn.trivObj.aux217 (Nat.zero_le _)⟩]
  have statement_eq : ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := h.mono fun i hi => ite_eq_left hi
  exact ⟨y', ⟨fun i => (good i).1, ⟨ρ, fun i => (good i).2, hρ⟩,
    hm.congr' (statement_eq.mono fun i hi => by simp only [hi]) .rfl,
    hD.congr' (statement_eq.mono fun i hi => by simp only [hi]) .rfl⟩, fun i => (good i).2, statement_eq⟩
private theorem And2.le_mul11 (h : S.And2 y) (h' : S.And2 y') {t : ℝ} (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    S.ht y' ≤ t * S.ht y :=
  le_of_tendsto_of_tendsto h'.tendsto_eq_gt_div7.1 (h.tendsto_eq_gt_div7.1.const_mul t) ((zero_lt_lam_mul S).mono fun i hi => by
    simp only [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le i) hi.le)

theorem struct_eq_gt_zero : S.Struct41 (fun _ => 0) 0 :=
  ⟨⟨fun _ => .trivObj, ⟨fun _ => 0, fun _ => .trivObj, eq_gt_eq_filter_eq_gt_pow R _⟩,
    by simpa only [RFiltration.zero_average_eq_zero] using isLittleO_zero _ _,
    by simpa only [S.d.zero_eq8] using isBigO_zero _ _⟩, _, separationQuotientBddExistsNamespace.zero_eq_zero15⟩
private theorem And2.box (h : S.And2 y) (h' : S.And2 y') :
    S.And2 (fun i => y i ⊞₂ y' i) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨ρ, fn225, hρ⟩ := h.range
  obtain ⟨ρ', elimEqGtElimEq, x2⟩ := h'.range
  have range : (fun i => ((ρ i + ρ' i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    simpa only [Nat.cast_add] using (hρ.add x2).add (eq_gt_eq_filter_eq_gt_pow R _)
  have mul_mul_add := (eq_gt_pow_eq S range).const_mul_left (2 * S.c₀)
  have le : ∀ i, S.d.D (y i ⊞₂ y' i) ≤
      S.d.D (y i) + S.d.D (y' i) + 2 * S.c₀ * ((ρ i + ρ' i + 1 : ℕ) : ℝ) ^ 2 := fun i =>
    le_add_mul_pow2 S.d S.hA.nonneg S.hA.box (by omega) (h.fin i) (h'.fin i) ((fn225 i).aux217 (by omega))
      ((elimEqGtElimEq i).aux217 (by omega))
  have fin := fun i => (h.fin i).box (h'.fin i)
  have adm : S.And2 fun i => y i ⊞₂ y' i := by
    refine ⟨fin, ⟨fun i => ρ i + ρ' i, fun i => (fn225 i).integralIn_add (elimEqGtElimEq i), ?_⟩, ?_, ?_⟩
    · simpa only [Nat.cast_add] using hρ.add x2
    · simpa only [RFiltration.average_eq_average_add_average] using h.mean.add h'.mean
    · refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) ((h.height.add h'.height).add mul_mul_add.isBigO)
      exact (Real.norm_of_nonneg (S.d.zero_le2 (fin i))).trans_le ((le i).trans (le_abs_self _))
  have lim := (h.tendsto_eq_gt_div7.1.add h'.tendsto_eq_gt_div7.1).add mul_mul_add.tendsto_div_nhds_zero
  rw [add_zero] at lim
  refine ⟨adm, le_of_tendsto_of_tendsto adm.tendsto_eq_gt_div7.1 lim ((zero_lt_lam_mul S).mono fun i hi => ?_)⟩
  simp only [← add_div]
  exact div_le_div_of_nonneg_right (le i) hi.le
theorem Struct41.box (h : S.Struct41 y x) (h' : S.Struct41 y' z) :
    S.Struct41 (fun i => y i ⊞₂ y' i) (x ⊞₂ z) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨h6, b', rfl⟩ := h'
  obtain ⟨⟨w, hw⟩, e, sum⟩ := separationQuotientBddExistsNamespace.eq_and_eq7 (⟨y, b⟩ : S.fn153) ⟨y', b'⟩
  obtain rfl : w = fun i => y i ⊞₂ y' i := funext e
  exact ⟨⟨(And2.box adm h6).1, hw, sum⟩, (And2.box adm h6).2⟩
theorem Struct41.smul (h : S.Struct41 y x) (t : ℝ≥0) : ∃ y', S.Struct41 y' (t • x) ∧ S.ht y' ≤ t * S.ht y ∧
    (∀ i, dist (y' i) (t • y i) ≤ 2) ∧
    ∀ i ρ, ProjLine.IntegralIn (y i) ρ → ProjLine.IntegralIn (y' i) (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨adm, b, rfl⟩ := h
  choose y' fin hD imp2 fn225 using fun i => aux477 S.d (adm.fin i) t
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  have e : Tendsto (fun i => dist (t • y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    aux161 (.of_forall fun i => (dist_comm _ _).trans_le (imp2 i))
  have h6 : S.And2 y' :=
    ⟨fin, ⟨_, fun i => fn225 i _ (hy i), eq_gt_add_eq (fun i => by positivity) (hρ.const_mul_left t) 1⟩,
      eq_gt_average_eq (by simpa only [RFiltration.smul_average_eq_mul] using adm.mean.const_mul_left t) e, And2.eq_gt_eq_filter_eq_gt_lam adm fin hD⟩
  exact ⟨y', fn153.rep (separationQuotientBddExistsNamespace.eqGtSmul t ⟨y, b⟩) h6 e, And2.le_mul11 adm h6 hD, imp2, fn225⟩
theorem Struct41.eqEq9 (h : S.Struct41 y x) (g : ProjectiveVarieties) :
    S.Struct41 (fun i => g i • y i) (S.eqGtSmulOneTheorem g x) ∧ S.ht (fun i => g i • y i) = S.ht y := by
  obtain ⟨adm, b, rfl⟩ := h
  have hD : ∀ i, S.d.D (g i • y i) = S.d.D (y i) := fun i => S.d.eqEq_eq5 (g i) (adm.fin i)
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  refine ⟨⟨⟨fun i => (adm.fin i).eqEq9 _, ⟨ρ, fun i => integralIn_eqEq (hy i) _, hρ⟩, ?_, ?_⟩, _, S.eqGt_eq_eqEq g ⟨y, b⟩⟩, ?_⟩
  · simpa only [FieldSystem.smul_eq11, FieldSystem.eqEq_average_eq_average] using adm.mean
  · simpa only [hD] using adm.height
  · simp only [ht, hD]
theorem Struct41.aux11 (h : S.Struct41 y x) (a : ℝ≥0) : ∃ y', S.Struct41 y' (S.eqGtAux a x) ∧ S.ht y' ≤ S.ht y ∧
    (∀ i, dist (y' i) (((y i).aux11 (a * S.lam i)).average2) ≤ 3) ∧
    ∀ i, ProjLine.IntegralIn (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨ρ, hy, -⟩ := adm.range
  choose y' fin hD imp2 fn225 using fun i => and_and_dist_aux S.d (adm.fin i) (hy i) (a * S.lam i)
  have elimEqGtElimEq : ∀ i, ProjLine.IntegralIn (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, mul_assoc] using fn225 i
  have hD' : ∀ i, S.d.D (y' i) ≤ 1 * S.d.D (y i) := fun i => (hD i).trans_eq (one_mul _).symm
  have e : Tendsto (fun i => dist ((y i).aux11 (a * S.lam i)).average2 (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    aux161 (.of_forall fun i => (dist_comm _ _).trans_le (imp2 i))
  have h6 : S.And2 y' :=
    ⟨fin, ⟨_, elimEqGtElimEq, eq_gt_add_eq (fun i => by positivity) ((eq_gt_lam_eq_filter_eq_gt S).const_mul_left _) 0⟩,
      eq_gt_average_eq (by simpa only [RFiltration.average_eq_zero5 (totalOf_eq_one S.A)] using isLittleO_zero _ _) e,
      And2.eq_gt_eq_filter_eq_gt_lam adm fin hD'⟩
  refine ⟨y', ?_, one_mul (S.ht y) ▸ And2.le_mul11 adm h6 hD', fun i => (imp2 i).trans (by norm_num), elimEqGtElimEq⟩
  rw [S.eqGt_eq_aux a ⟨y, b⟩]
  exact fn153.rep _ h6 e

theorem Pred23.struct2 {a} (h : x ∈ S.Pred23 a) : x ∈ S.Struct8 :=
  ⟨h.imp fun _ hy => hy.1, subset_closure (Set.mem_iUnion.2 ⟨a, h⟩)⟩
theorem Pred23.mono {a a'} (h : x ∈ S.Pred23 a) (ha : a ≤ a') : x ∈ S.Pred23 a' :=
  h.imp fun _ hy => ⟨hy.1, hy.2.mono fun _ hi => hi.aux217 (Nat.ceil_mono (by gcongr))⟩
theorem Pred23.smul {a} (h : x ∈ S.Pred23 a) (t : ℝ≥0) : t • x ∈ S.Pred23 (t * a) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', h8, -, -, fn225⟩ := Struct41.smul rep t
  obtain ⟨ρ, hy', -⟩ := h8.1.range
  set n : ℕ → ℕ := fun i => ⌈((t * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  have e : Tendsto (fun i => dist (y' i) ((y' i).aux11 (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    refine aux161 (c := t + 2) (hy.mono fun i hi => ?_)
    have move := dist_aux_le_abs (totalOf_eq_one S.A) (y' i) (⌈(t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊⌉₊ + 1 : ℕ) (n i)
    rw [aux_eq4 (fn225 i _ hi)] at move
    refine move.trans (abs_le.2 ?_)
    have h₁ := mul_le_mul_of_nonneg_left (Nat.le_ceil ((a : ℝ) * S.lam i)) t.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)).le
      t.coe_nonneg
    have h₃ := Nat.le_ceil ((t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊)
    have h₄ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊ by positivity)
    have h₅ := Nat.le_ceil ((t : ℝ) * a * S.lam i)
    have h₆ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * a * S.lam i by positivity)
    simp only [n]
    push_cast
    constructor <;> linarith [t.coe_nonneg]
  have fin := fun i => (h8.1.fin i).aux11 (n i)
  have elimEqGtElimEq := fun i => integralIn_aux (hy' i) (n i)
  refine ⟨fun i => (y' i).aux11 (n i), h8.aux474 ⟨fin, ⟨n, elimEqGtElimEq, ?_⟩, eq_gt_average_eq h8.1.mean e, ?_⟩ e,
    .of_forall elimEqGtElimEq⟩
  · exact eq_gt_add_eq (fun i => by positivity) ((eq_gt_lam_eq_filter_eq_gt S).const_mul_left _) 0
  · exact And2.eq_gt_eq_filter_eq_gt_lam h8.1 fin fun i => (S.d.aux_le2 (h8.1.fin i) _).trans_eq (one_mul _).symm
private theorem Pred23.box {a a'} (h : x ∈ S.Pred23 a) (h' : z ∈ S.Pred23 a') : x ⊞₂ z ∈ S.Pred23 (a + a' + 2) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', h8, hy'⟩ := h'
  refine ⟨_, (Struct41.box rep h8).1, ?_⟩
  filter_upwards [hy, hy', one_le_lam S] with i hi hi' h₁
  refine (hi.integralIn_add hi').aux217 (Nat.cast_le (α := ℝ).1 (le_trans ?_ (Nat.le_ceil _)))
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := Nat.ceil_lt_add_one (show 0 ≤ (a' : ℝ) * S.lam i by positivity)
  push_cast
  linarith
private theorem Pred23.eqEq9 {a} (h : x ∈ S.Pred23 a) (g : ProjectiveVarieties) : S.eqGtSmulOneTheorem g x ∈ S.Pred23 a := by
  obtain ⟨y, rep, hy⟩ := h
  exact ⟨_, (Struct41.eqEq9 rep g).1, hy.mono fun i hi => integralIn_eqEq hi (g i)⟩
private theorem Struct41.eqGt_mem_pred_mul (h : S.Struct41 y x) (a : ℝ≥0) : S.eqGtAux a x ∈ S.Pred23 (2 * a) := by
  obtain ⟨y', rep, -, -, fn225⟩ := h.aux11 a
  exact ⟨y', rep, .of_forall fn225⟩
theorem Struct41.struct2 (h : S.Struct41 y x)
    (ht : ∀ ε > 0, ∃ a : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) ((y i).aux11 (a * S.lam i)) ≤ ε * S.lam i) :
    x ∈ S.Struct8 := by
  refine ⟨⟨y, h⟩, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := ht (ε / 2) (half_pos hε)
  refine ⟨S.eqGtAux a x, Set.mem_iUnion.2 ⟨_, h.eqGt_mem_pred_mul a⟩, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  have bound := h.tendsto_eq_gt_nrm2.2.2.add_const (ε / 2)
  obtain ⟨-, b, rfl⟩ := h
  rw [S.eqGt_eq_aux a ⟨y, b⟩, ← zero_add (ε / 2)]
  refine le_of_tendsto_of_tendsto (fn153.tendsto_eq_gt_dist2 _ _) bound ?_
  filter_upwards [ha, one_le_lam S] with i hi h₁
  have fn103 := dist_triangle (y i) (y i).average2 ((y i).aux11 (a * S.lam i)).average2
  have short := RFiltration.dist_average_le_dist_average (totalOf_eq_one S.A) (y i) ((y i).aux11 (a * S.lam i))
  rw [div_add' _ _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (fn103.trans (by linarith)) (Nat.cast_nonneg _)
private theorem mem_struct {f : S.eqEq23 → S.eqEq23} (hf : Continuous f) (rep : ∀ y x, S.Struct41 y x → ∃ y', S.Struct41 y' (f x))
    (bdd : ∀ a, ∀ x ∈ S.Pred23 a, ∃ a', f x ∈ S.Pred23 a') : ∀ x ∈ S.Struct8, f x ∈ S.Struct8 := by
  rintro x ⟨⟨y, hy⟩, hx⟩
  refine ⟨rep y x hy, map_mem_closure hf hx fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 (bdd a z ha)
variable (S)
theorem zero_eqEq_mem_struct : (0 : S.eqEq23) ∈ S.Struct8 :=
  Pred23.struct2 (a := 0) ⟨_, struct_eq_gt_zero, .of_forall fun _ => ProjLine.IntegralIn.trivObj.aux217 (Nat.zero_le _)⟩
theorem smul_mem_struct (t : ℝ≥0) : ∀ x ∈ S.Struct8, t • x ∈ S.Struct8 :=
  mem_struct (LipschitzWith.of_dist_le_mul fun x z => (MetricCone.dist_smul_eq_mul_dist t x z).le).continuous
    (fun _ _ h => (h.smul t).imp fun _ h' => h'.1) fun _ _ h => ⟨_, Pred23.smul h t⟩
theorem mem_struct2 : ∀ x ∈ S.Struct8, ∀ z ∈ S.Struct8, x ⊞₂ z ∈ S.Struct8 := by
  rintro x ⟨⟨y, hy⟩, hx⟩ z ⟨⟨y', hy'⟩, hz⟩
  refine ⟨⟨_, (Struct41.box hy hy').1⟩, map_mem_closure₂ continuous_eq_gt_one hx hz fun x hx z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', ha'⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 ⟨_, Pred23.box ha ha'⟩
theorem eqGt_mem_struct (g : ProjectiveVarieties) : ∀ x ∈ S.Struct8, S.eqGtSmulOneTheorem g x ∈ S.Struct8 :=
  mem_struct (S.lipschitzWith_one_eqGt g).continuous (fun _ _ h => ⟨_, (h.eqEq9 g).1⟩) fun a _ h => ⟨a, Pred23.eqEq9 h g⟩
theorem eqGt_mem_pred_mul (a : ℝ≥0) : ∀ x ∈ S.Struct8, S.eqGtAux a x ∈ S.Pred23 (2 * a) :=
  fun _ ⟨⟨_, hy⟩, _⟩ => Struct41.eqGt_mem_pred_mul hy a
theorem eqGt_one_eq (x : S.eqEq23) : S.eqGtSmulOneTheorem 1 x = x := by
  obtain ⟨p, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient x
  exact (S.eqGt_eq_eqEq 1 p).trans (separationQuotientBddExistsNamespace.eq136 (.of_forall fun i => one_smul _ (p.val i)))
theorem eqGt_mul_eq_eqGt (g h : ProjectiveVarieties) (x : S.eqEq23) : S.eqGtSmulOneTheorem (g * h) x = S.eqGtSmulOneTheorem g (S.eqGtSmulOneTheorem h x) := by
  obtain ⟨p, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient x
  rw [S.eqGt_eq_eqEq, S.eqGt_eq_eqEq, S.eqGt_eq_eqEq]
  exact separationQuotientBddExistsNamespace.eq136 (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem eqGt_eq_eqGt12 (g : ProjectiveVarieties) (x z : S.eqEq23) : S.eqGtSmulOneTheorem g (x ⊞₂ z) = S.eqGtSmulOneTheorem g x ⊞₂ S.eqGtSmulOneTheorem g z := by
  obtain ⟨p, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient x
  obtain ⟨q, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient z
  obtain ⟨w, hw, sum⟩ := separationQuotientBddExistsNamespace.eq_and_eq7 p q
  obtain ⟨w', hw', sum'⟩ := separationQuotientBddExistsNamespace.eq_and_eq7 (fn153.eqEq9 g p) (fn153.eqEq9 g q)
  rw [sum, S.eqGt_eq_eqEq, S.eqGt_eq_eqEq, S.eqGt_eq_eqEq, sum']
  refine separationQuotientBddExistsNamespace.eq136 (.of_forall fun i => ?_)
  rw [hw']
  exact (congrArg (g i • ·) (hw i)).trans (S.A.toFieldSystem.eqEq_eq_eqEq11 (g i) _ _)
theorem eqGt_smul_eq_smul_eqGt (g : ProjectiveVarieties) (t : ℝ≥0) (x : S.eqEq23) : S.eqGtSmulOneTheorem g (t • x) = t • S.eqGtSmulOneTheorem g x := by
  obtain ⟨p, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient x
  rw [separationQuotientBddExistsNamespace.smul_eq9, S.eqGt_eq_eqEq, S.eqGt_eq_eqEq, separationQuotientBddExistsNamespace.smul_eq9]
  exact separationQuotientBddExistsNamespace.eq136 (.of_forall fun i => S.A.toFieldSystem.eqEq_smul_eq_smul (g i) t (p.val i))
theorem inner__eqGt_eq_inner_ (g : ProjectiveVarieties) (x z : S.eqEq23) : MetricCone.inner_ (S.eqGtSmulOneTheorem g x) (S.eqGtSmulOneTheorem g z) = MetricCone.inner_ x z := by
  obtain ⟨p, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient x
  obtain ⟨q, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient z
  rw [S.eqGt_eq_eqEq, S.eqGt_eq_eqEq]
  refine tendsto_nhds_unique (separationQuotientBddExistsNamespace.tendsto_eq_gt_inner__inner_ _ _) ((separationQuotientBddExistsNamespace.tendsto_eq_gt_inner__inner_ p q).congr fun i => ?_)
  exact congrArg _ (S.A.toFieldSystem.inner__eqEq_eq_inner_ (g i) (p.val i) (q.val i)).symm
end ImpImp5

end CoreLib.NSAbsFinEq
