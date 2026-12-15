module

public import Arithmetic.CoreLib.NSAbsFinEq.WordDegExists
public import Arithmetic.CoreLib.RFiltration.InnerIndicStepEqInnerIndicStep
import Arithmetic.CoreLib.RFiltration.StepLeStepAdd
import Arithmetic.CoreLib.NSAbsFinEq.IntegralInAux
import Arithmetic.CoreLib.NSAbsFinEq.AbsOneDivLam

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace CoreLib.RFiltration
open MetricCone
variable {L : Type*} [ValLattice L] {T K : L} {x : RFiltration L} {c : ℝ}

theorem inner__indic_sub_inner_ (h : K ≤ T) (hc : T ⊓ x.step c ≤ K) :
    inner_ (indic T) x - inner_ (indic K) x ≤ c * (val T - val K) := by
  have : Fact (K ≤ T) := ⟨h⟩
  have le : eq52 K T x ≤ const c := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [const_rFiltration_step_eq_top ha]; exact le_top
    · rw [const_rFiltration_step_eq ha]
      change x.step a ⊓ T ⊔ K ≤ K
      exact sup_le ((le_inf inf_le_right (inf_le_left.trans (x.anti ha.le))).trans hc) le_rfl
  have mean := le263 le
  rwa [average_eq_inner__indic_sub_inner__indic, eq163] at mean

theorem mul_sub_le_inner_ (h : K ≤ T) (hc : T ≤ x.step c) : c * (val T - val K) ≤ inner_ (indic T) x - inner_ (indic K) x := by
  have : Fact (K ≤ T) := ⟨h⟩
  have le : const c ≤ eq52 K T x := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [const_rFiltration_step_eq_top ha]
      change T ≤ x.step a ⊓ T ⊔ K
      exact le_sup_of_le_left (le_inf (hc.trans (x.anti ha)) le_rfl)
    · rw [const_rFiltration_step_eq ha]; exact bot_le
  have mean := le263 le
  rwa [average_eq_inner__indic_sub_inner__indic, eq163] at mean

private theorem indic_step_indic_step (T K : L) {a b : ℝ} (h : b ≤ a) :
    (indic T).step a ⊓ (indic K).step b ≤ (indic (T ⊔ K)).step a ⊓ (indic (T ⊓ K)).step b := by
  refine le_inf (inf_le_left.trans ?_) ((inf_le_inf_right _ ((indic T).anti h)).trans ?_)
  · simp only [indic_step_eq_le]
    split_ifs <;> simp
  · simp only [indic_step_eq_le]
    split_ifs <;> simp

theorem indic_eq_indic2 (T K : L) : indic T ⊞₂ indic K = indic (T ⊔ K) ⊞₂ indic (T ⊓ K) := by
  refine eq465 (fun c => ?_) ?_
  · rw [step_eq_step7, step_eq_step7]
    refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
    rcases le_total (c' - a) a with h | h
    · exact le_iSup_of_le a (indic_step_indic_step T K h)
    · refine le_iSup_of_le (c' - a) ?_
      rw [inf_comm, sup_comm T, inf_comm T, sub_sub_cancel]
      exact indic_step_indic_step K T h
  · simp only [average_eq_average_add_average, indic_average_eq, ModularVal.modular, le_refl]

theorem step_le_step_add2 (x y : RFiltration L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) :=
  step_le_step_add x y a b

end CoreLib.RFiltration

namespace CoreLib.NSAbsFinEq
open MetricCone ModularVal

namespace ImpImp5
variable {R : UltrafilterFilterLeAtTopImp} {S : ImpImp5 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.ImpImp2}

theorem totalOf_valLattice_eq_one : CoreLib.totalOf S.ValLatticeEqDef = 1 :=
  tendsto_nhds_unique S.someAbbrevEqEq.tendsto_eq_gt_totalOf (by simpa only [NSAbsDivLam.totalOf_eq_one] using tendsto_const_nhds)

private theorem dist_lamGe_eq_dist (y y' : ℕ → S.A.M.F) (i : ℕ) :
    dist (S.lamGeZero y i) (S.lamGeZero y' i) = dist (y i) (y' i) / S.lam i := by
  rw [lamGeZero, lamGeZero, MetricCone.dist_smul_eq_mul_dist, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]

private theorem inner__lamGe_eq_inner_ (y y' : ℕ → S.A.M.F) (i : ℕ) :
    MetricCone.inner_ (S.lamGeZero y i) (S.lamGeZero y' i) = MetricCone.inner_ (y i) (y' i) / (S.lam i : ℝ) ^ 2 := by
  rw [lamGeZero, lamGeZero, inner__smul_eq_mul_inner_, inner__smul_eq_mul_inner_2, NNReal.coe_inv, NNReal.coe_natCast]
  ring

private theorem lamGe_average_eq_average (y : ℕ → S.A.M.F) (i : ℕ) : (S.lamGeZero y i).average = (y i).average / S.lam i := by
  rw [lamGeZero, RFiltration.smul_average_eq_mul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]

private theorem lamGe_step_eq_step (y : ℕ → S.A.M.F) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) (a : ℝ) :
    (S.lamGeZero y i).step a = (y i).step (a * S.lam i) := by
  have ne : (S.lam i : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith))
  rw [lamGeZero, RFiltration.smul_step_step ne, NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]

private theorem gtZero_lamGe {a : ℝ≥0} (h : ∀ᶠ i in (R.U : Filter ℕ), ProjLine.IntegralIn (y i) ⌈(a : ℝ) * S.lam i⌉₊) :
    RFiltration.GtZeroExistsZero R.U (S.lamGeZero y) := by
  refine .aux166 (a + 1) ?_
  filter_upwards [h, S.one_le_lam] with i hi h₁
  refine ((hi.aux241.smul _).mono ?_).aux_eq4
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  push_cast
  rw [inv_mul_le_iff₀ (by linarith)]
  linarith

private theorem Struct41.gtZero (h : S.Struct41 y x.1) : RFiltration.GtZeroExistsZero R.U (S.lamGeZero y) := by
  refine .aux474 fun ε hε => ?_
  obtain ⟨w, hw, close⟩ := Metric.mem_closure_iff.1 x.2.2 ε hε
  obtain ⟨a, y', rep, fn225⟩ := Set.mem_iUnion.1 hw
  refine ⟨S.lamGeZero y', gtZero_lamGe fn225, ?_⟩
  simp only [dist_lamGe_eq_dist]
  exact (h.tendsto_eq_gt_dist2 rep).eventually_le_const close

theorem Struct41.gtZero_lamGe_and_lamGe (h : S.Struct41 y x.1) : RFiltration.GtZeroExistsZero R.U (S.lamGeZero y) ∧ S.someAbbrevEqEq.eq25 (S.lamGeZero y) = S.eqEq x := by
  refine ⟨h.gtZero, dist_eq_zero.1 ?_⟩
  have lim := S.someAbbrevEqEq.tendsto_eq_gt_dist2 h.gtZero (Struct41.gtZero (S.struct_rep_one x))
  simp only [dist_lamGe_eq_dist] at lim
  exact (tendsto_nhds_unique lim (h.tendsto_eq_gt_dist2 (S.struct_rep_one x))).trans (dist_self _)

theorem innerEq_eqEq : Inner_EqInner_ S.eqEq := by
  refine ⟨fun x z => ?_⟩
  have lim := S.someAbbrevEqEq.tendsto_eq_gt_inner__inner_ (Struct41.gtZero (S.struct_rep_one x)) (Struct41.gtZero (S.struct_rep_one z))
  simp only [inner__lamGe_eq_inner_] at lim
  exact tendsto_nhds_unique lim (Struct41.tendsto_eq_gt_inner__inner_ (S.struct_rep_one x) (S.struct_rep_one z))

theorem eqEq_average_eq_zero (x : S.X) : (S.eqEq x).average = 0 := by
  have lim := S.someAbbrevEqEq.tendsto_eq_gt_average2 (Struct41.gtZero (S.struct_rep_one x))
  simp only [lamGe_average_eq_average] at lim
  exact tendsto_nhds_unique lim (S.struct_rep_one x).1.mean.tendsto_div_nhds_zero

theorem injective_eqEq : Function.Injective S.eqEq := fun x z h =>
  dist_eq_zero.1 (by rw [← innerEq_eqEq.dist_eq_dist12, h, dist_self])

private theorem eqEq24 (h : ∀ᶠ i in (R.U : Filter ℕ), T i ≤ T' i) : S.eqEq6 T ≤ S.eqEq6 T' :=
  S.someAbbrevEqEq.cls_le_cls_iff.2 (tendsto_const_nhds.congr' (h.mono fun _ hi => (rel2 hi).symm))

theorem Struct41.eqEq_step_le_eq_gt (h : S.Struct41 y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (le : β ≤ β') :
    S.eqEq6 (fun i => (y i).step (b i)) ≤ (S.eqEq x).step β := by
  rw [← h.gtZero_lamGe_and_lamGe.2, S.someAbbrevEqEq.stepEq h.gtZero]
  refine le_iInf₂ fun c hc => eqEq24 ?_
  filter_upwards [hb.eventually_const_le (lt_of_lt_of_le hc le), S.one_le_lam] with i hi h₁
  rw [lamGe_step_eq_step y h₁]
  exact (y i).anti ((le_div_iff₀ (by linarith)).1 hi)

theorem Struct41.eqEq_step_le_eqEq (h : S.Struct41 y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (lt : β' < β) :
    (S.eqEq x).step β ≤ S.eqEq6 fun i => (y i).step (b i) := by
  obtain ⟨c, hc, hc'⟩ := exists_between lt
  rw [← h.gtZero_lamGe_and_lamGe.2, S.someAbbrevEqEq.stepEq h.gtZero]
  refine (iInf₂_le c hc').trans (eqEq24 ?_)
  filter_upwards [hb.eventually_le_const hc, S.one_le_lam] with i hi h₁
  rw [lamGe_step_eq_step y h₁]
  exact (y i).anti ((div_le_iff₀ (by linarith)).1 hi)

private theorem le_lam_mul (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ S.lam i * R.J i :=
  (S.tendsto_eq_gt_lam.atTop_mul_atTop₀ UltrafilterFilterLeAtTopImp.tendsto_filter_atTop).eventually_ge_atTop c

private theorem WordDegExists.sub_mul_lam_mul (h : S.WordDegExists T) (h' : S.WordDegExists T') : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ),
    -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i ⊔ T' i) + S.d.deg (T i ⊓ T' i) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine ⟨C + C' + 1, ?_⟩
  filter_upwards [hC, hC', le_lam_mul (S := S) 4] with i hi hi' four
  have main := S.d.aux214 (h.word i) (h'.word i)
  have sub5 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.relInclOfToReal ℓ (T i) (T' i) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Fintype.card_unit, Nat.cast_one] at main
  linarith

theorem WordDegExists.aux20 (h : S.WordDegExists T) (h' : S.WordDegExists T') : S.WordDegExists (T ⊔ T') :=
  ⟨fun i => GlobalSystem.struct42 (h.word i) (h'.word i), (h.sub_mul_lam_mul h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_right (S.d.nonpos _ (GlobalSystem.struct43 (h.word i) (h'.word i))))⟩

theorem WordDegExists.aux41 (h : S.WordDegExists T) (h' : S.WordDegExists T') : S.WordDegExists (T ⊓ T') :=
  ⟨fun i => GlobalSystem.struct43 (h.word i) (h'.word i), (h.sub_mul_lam_mul h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_left (S.d.nonpos _ (GlobalSystem.struct42 (h.word i) (h'.word i))))⟩

private theorem WordDegExists.abs_deg_abs_le (h : S.WordDegExists T) :
    ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), |S.d.deg (T i)| ≤ C * (S.lam i * R.J i) :=
  h.deg.imp fun _ hC => hC.mono fun i hi => by
    rw [abs_of_nonpos (S.d.nonpos _ (h.word i))]
    linarith

theorem WordDegExists.tendsto_eq_gt_deg (h : S.WordDegExists T) :
    Tendsto (fun i => S.d.deg (T i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.fn179 T)) := by
  obtain ⟨C, hC⟩ := h.abs_deg_abs_le
  refine tendsto5 R.U (C := C) ?_
  filter_upwards [hC, le_lam_mul (S := S) 1] with i hi h₁
  rwa [abs_div, abs_of_pos (one_pos.trans_le h₁), div_le_iff₀ (one_pos.trans_le h₁)]

private theorem integralIn_indic_one (U : S.A.M.Sub Unit) : ProjLine.IntegralIn (RFiltration.indic U) 1 := by
  refine ⟨fun a => ?_, RFiltration.indic_step_eq_top U (by simp), RFiltration.indic_step_eq_bot U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [RFiltration.indic_step_eq_le, low, high]

private theorem lam_mul_dimOf_mem (T : S.ImpImp2) (i : ℕ) :
    ((⌊(S.lam i : ℝ) * FinSystem.dimOf (T i)⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) (S.lam i) := by
  have h₀ : 0 ≤ FinSystem.dimOf (T i) := ValLattice.zero_le28 (T i)
  have h₁ : FinSystem.dimOf (T i) ≤ 1 := (ValLattice.le_totalOf2 (T i)).trans_eq (NSAbsDivLam.totalOf_eq_one S.A)
  exact ⟨by exact_mod_cast Int.floor_nonneg.2 (by positivity),
    (Int.floor_le _).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₁)⟩

theorem integralIn_lamGe_lam (T : S.ImpImp2) (i : ℕ) : ProjLine.IntegralIn (S.lamGeZeroSmulIndic T i) (S.lam i) := by
  have fn225 := (integralIn_indic_one (T i)).smul (S.lam i)
  have shift := lam_mul_dimOf_mem T i
  refine ⟨?_, ?_, fn225.aux241.high _ ?_⟩
  · simpa only [lamGeZeroSmulIndic, Int.cast_neg] using (fn225.aux30 (-⌊(S.lam i : ℝ) * FinSystem.dimOf (T i)⌋)).1
  · rw [lamGeZeroSmulIndic, RFiltration.aux_step_eq_step_sub, RFiltration.smul_eq11, RFiltration.rescaleBy_step_eq_zero]
    split_ifs
    · exact RFiltration.const_rFiltration_step_eq_top (by linarith [shift.2])
    · exact RFiltration.indic_step_eq_top _ (div_nonpos_of_nonpos_of_nonneg (by linarith [shift.2]) (NNReal.coe_nonneg _))
  · push_cast
    linarith [shift.1]

private theorem lamGe_average_eq_fract (T : S.ImpImp2) (i : ℕ) : (S.lamGeZeroSmulIndic T i).average = Int.fract (S.lam i * FinSystem.dimOf (T i)) := by
  rw [lamGeZeroSmulIndic, RFiltration.aux_average_eq_average, RFiltration.smul_average_eq_mul, RFiltration.indic_average_eq, NSAbsDivLam.totalOf_eq_one, Int.fract, FinSystem.eq_dimOf,
    NNReal.coe_natCast]
  ring

private theorem lamGe_eq_sub_lam (T : S.ImpImp2) (i : ℕ) : S.d.D (S.lamGeZeroSmulIndic T i) = -(S.lam i * S.d.deg (T i)) := by
  rw [lamGeZeroSmulIndic, S.d.smul_eq_mul2, S.d.indic_eq_sub_deg, NNReal.coe_natCast, mul_neg]

private theorem WordDegExists.and_lamGe (h : S.WordDegExists T) : S.And2 (S.lamGeZeroSmulIndic T) := by
  refine ⟨fun i => ((GlobalSystem.RangeStepFinite.indic (h.word i)).smul _).aux30 _, ⟨S.lam, integralIn_lamGe_lam T, NSAbsDivLam.eq_gt_lam_eq_filter_eq_gt S⟩,
    NSAbsDivLam.eq_filter_eq_gt S (NSAbsDivLam.tendsto_eq_gt_div_lam_filter_zero S (c := 1) (.of_forall fun i => ?_)), ?_⟩
  · rw [lamGe_average_eq_fract, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · obtain ⟨C, hC⟩ := h.abs_deg_abs_le
    refine .of_bound C ?_
    filter_upwards [hC, NSAbsDivLam.zero_lt_lam_mul S] with i hi pos
    rw [lamGe_eq_sub_lam, Real.norm_of_nonneg pos.le, norm_neg, norm_mul, Real.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq (by ring)

theorem WordDegExists.struct_lamGe_absExists_one (h : S.WordDegExists T) : S.Struct41 (S.lamGeZeroSmulIndic T) (S.absExistsZero T).1 := by
  obtain ⟨w, hw⟩ := h.and_lamGe.eq103 ⟨1, .of_forall fun i => by
    simpa only [one_mul] using (integralIn_lamGe_lam T i).aux241.nrm_le2 (Nat.cast_nonneg _) (NSAbsDivLam.totalOf_eq_one S.A).le⟩
  have bdd : w ∈ S.Pred23 1 := ⟨_, hw, .of_forall fun i => by simpa using integralIn_lamGe_lam T i⟩
  have ex : ∃ x : S.X, S.Struct41 (S.lamGeZeroSmulIndic T) x.1 := ⟨⟨w, Pred23.struct2 bdd⟩, hw⟩
  rw [absExistsZero, dite_eq_left ex]
  exact ex.choose_spec

theorem WordDegExists.lamGe_eq_sub (h : S.WordDegExists T) : S.ht (S.lamGeZeroSmulIndic T) = -S.fn179 T := by
  refine eq_eq5 (h.tendsto_eq_gt_deg.neg.congr' ?_)
  filter_upwards [S.one_le_lam] with i h₁
  rw [lamGe_eq_sub_lam, sq, mul_assoc, neg_div, mul_div_mul_left _ _ (by linarith)]

theorem WordDegExists.absExists_le_sub (h : S.WordDegExists T) : S.D (S.absExistsZero T) ≤ -S.fn179 T := (S.le167 h.struct_lamGe_absExists_one).trans_eq h.lamGe_eq_sub

private theorem lamGe_eq_indic_aux (T : S.ImpImp2) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) : S.lamGeZero (S.lamGeZeroSmulIndic T) i =
    (RFiltration.indic (T i)).aux30 (-(((⌊(S.lam i : ℝ) * FinSystem.dimOf (T i)⌋ : ℤ) : ℝ) / S.lam i)) := by
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine RFiltration.ext (funext fun a => ?_)
  rw [lamGe_step_eq_step _ hi, lamGeZeroSmulIndic, RFiltration.aux_step_eq_step_sub, RFiltration.aux_step_eq_step_sub, RFiltration.smul_step_step ne, NNReal.coe_natCast]
  congr 1
  field_simp

private theorem tendsto_eq_gt_lam_mul_dimOf_div (T : S.ImpImp2) : Tendsto (fun i => ((⌊(S.lam i : ℝ) * FinSystem.dimOf (T i)⌋ : ℤ) : ℝ) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (val (S.eqEq6 T))) := by
  have small := NSAbsDivLam.tendsto_eq_gt_div_lam_filter_zero S (f := fun i => Int.fract (S.lam i * FinSystem.dimOf (T i))) (c := 1)
    (.of_forall fun i => (abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le)
  have lim := (S.someAbbrevEqEq.tendsto_eq_gt4 T).sub small
  rw [sub_zero] at lim
  refine lim.congr' ?_
  filter_upwards [S.one_le_lam] with i h₁
  rw [Int.fract, FinSystem.eq_dimOf]
  field_simp
  ring

theorem WordDegExists.eqEq_absExists_eq_indic (h : S.WordDegExists T) : S.eqEq (S.absExistsZero T) = (RFiltration.indic (S.eqEq6 T)).average2 := by
  rw [← h.struct_lamGe_absExists_one.gtZero_lamGe_and_lamGe.2, S.someAbbrevEqEq.eq470 (S.one_le_lam.mono fun _ => lamGe_eq_indic_aux T),
    (S.someAbbrevEqEq.gtZero_eq_gt_aux (S.someAbbrevEqEq.gtZero_eq_gt_indic T).1 (tendsto_eq_gt_lam_mul_dimOf_div T).neg).2, (S.someAbbrevEqEq.gtZero_eq_gt_indic T).2, RFiltration.average2,
    RFiltration.indic_average_eq]

theorem WordDegExists.inner__absExists_eq_inner_ (h : S.WordDegExists T) (x : S.X) : MetricSpaceZeroMulAction.inner_ (S.absExistsZero T) x = MetricCone.inner_ (RFiltration.indic (S.eqEq6 T)) (S.eqEq x) := by
  rw [← innerEq_eqEq.inner_, h.eqEq_absExists_eq_indic, RFiltration.average2, RFiltration.inner__aux_eq_inner_, eqEq_average_eq_zero, mul_zero, add_zero]

theorem WordDegExists.dist_absExists_pow_le (h : S.WordDegExists T) (h' : S.WordDegExists T') : dist (S.absExistsZero T) (S.absExistsZero T') ^ 2 ≤ spread (S.eqEq6 T) (S.eqEq6 T') := by
  rw [← innerEq_eqEq.dist_eq_dist12, h.eqEq_absExists_eq_indic, h'.eqEq_absExists_eq_indic, ← RFiltration.dist_indic_pow_eq_spread]
  exact pow_le_pow_left₀ dist_nonneg (RFiltration.dist_average_le_dist_average totalOf_valLattice_eq_one _ _) 2

private theorem average_eq_average5 {L : Type*} [ValLattice L] (u v : RFiltration L) : u.average2 ⊞₂ v.average2 = (u ⊞₂ v).average2 := by
  rw [RFiltration.average2, RFiltration.average2, RFiltration.average2, RFiltration.aux_eq_aux6, MetricCone.eq70, RFiltration.aux_eq_aux6, MetricCone.eq70,
    RFiltration.aux_eq_aux_add, RFiltration.average_eq_average_add_average, neg_add_rev]

theorem WordDegExists.absExists_eq_absExists2 (h : S.WordDegExists T) (h' : S.WordDegExists T') :
    (S.absExistsZero T ⊞ S.absExistsZero T' : S.X) = S.absExistsZero (T ⊔ T') ⊞ S.absExistsZero (T ⊓ T') := by
  refine injective_eqEq ?_
  rw [innerEq_eqEq.box, innerEq_eqEq.box, h.eqEq_absExists_eq_indic, h'.eqEq_absExists_eq_indic, (h.aux20 h').eqEq_absExists_eq_indic, (h.aux41 h').eqEq_absExists_eq_indic, average_eq_average5, average_eq_average5,
    S.eq68, S.eq65, RFiltration.indic_eq_indic2]

end ImpImp5
end CoreLib.NSAbsFinEq
