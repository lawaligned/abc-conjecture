module

public import Arithmetic.CoreLib.NSAbsFinEq.StructLamGeAbsExistsOne
import Arithmetic.CoreLib.NSAbsFinEq.StepSmul
import Arithmetic.CoreLib.NSAbsFinEq.AbsOneDivLam
import Arithmetic.CoreLib.NSAbsFinEq.LipschitzWithOneEqGt
import Arithmetic.CoreLib.NSAbsFinEq.SumDepthMulFamFieldAddFam

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace CoreLib.NSAbsFinEq
open MetricCone ModularVal

namespace ImpImp5
variable {R : UltrafilterFilterLeAtTopImp} {S : ImpImp5 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.ImpImp2}

theorem integralIn_add_and_sum {y y' : S.A.M.F} {ρ ρ' : ℕ} (h : ProjLine.IntegralIn y ρ) (h' : ProjLine.IntegralIn y' ρ')
    (hc : StepLeStep y y') (φ : S.A.M.Sub Unit → ℝ) :
    ProjLine.IntegralIn (y ⊞₂ y') (ρ + ρ') ∧ ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) :=
  ⟨h.box h', NSStep.sum_mem_ioc_sub2 h h' hc φ⟩

theorem Struct41.eq_gt_eq_add3 (h : S.Struct41 y x.1) (h' : S.Struct41 y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepLeStep (y i) (y' i)) : S.ht (fun i => y i ⊞₂ y' i) = S.ht y + S.ht y' := by
  obtain ⟨ρ, fn225, -⟩ := h.1.range
  obtain ⟨ρ', elimEqGtElimEq, -⟩ := h'.1.range
  refine eq_eq5 (((And2.tendsto_eq_gt_div7 h.1).1.add (And2.tendsto_eq_gt_div7 h'.1).1).congr' ?_)
  filter_upwards [hc] with i hi
  rw [NSStep.add12 S.d (h.1.fin i) (h'.1.fin i) (fn225 i) (elimEqGtElimEq i) hi, add_div]

private theorem Struct41.and_and_dist_aux (h : S.Struct41 y x.1) (a : ℕ) : ∃ w, S.Struct41 w (S.aux11 a x).1 ∧
    (∀ i, ProjLine.IntegralIn (w i) (2 * a * S.lam i)) ∧ ∀ i, NSStep.Step2 (w i) (y i) := by
  obtain ⟨ρ, fn225, -⟩ := h.1.range
  obtain ⟨v, fn94, le, close, -⟩ := Struct41.aux11 h a
  choose w fin hD imp2 int steps using fun i => NSStep.and_and_dist_aux S.d (h.1.fin i) (fn225 i) (a * S.lam i)
  have integralIn2 : ∀ i, ProjLine.IntegralIn (w i) (2 * a * S.lam i) := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast, mul_assoc] using int i
  refine ⟨w, (NSEq9.struct_and_le2 fn94 fin integralIn2 ?_ (NSAbsDivLam.tendsto_eq_gt_div_lam_filter_zero S (c := 5) (.of_forall fun i => ?_))
    (c := S.ht y) fun ε hε => ?_).1, integralIn2, steps⟩
  · simpa only [Nat.cast_mul] using (NSAbsDivLam.eq_gt_lam_eq_filter_eq_gt S).const_mul_left ((2 : ℕ) * a : ℝ)
  · rw [abs_of_nonneg dist_nonneg]
    linarith [dist_triangle_right (v i) (w i) ((y i).aux11 (a * S.lam i)).average2, close i, imp2 i]
  · filter_upwards [(And2.tendsto_eq_gt_div7 h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), NSAbsDivLam.zero_lt_lam_mul S]
      with i hi pos
    exact (div_le_div_of_nonneg_right (hD i) pos.le).trans hi

private theorem tendsto_eq_gt_div9 {w : ℕ → S.A.M.F} (h : S.Struct41 y x.1) (hw : S.Struct41 w z.1) {ρ r : ℕ → ℕ} {c : ℕ}
    (int : ∀ i, ProjLine.IntegralIn (y i) (ρ i)) (integralIn2 : ∀ i, ProjLine.IntegralIn (w i) (r i)) (hρ : ∀ i, ρ i ≤ c * S.lam i)
    (hr : ∀ i, r i ≤ c * S.lam i) :
    Tendsto (fun i => S.d.fn229 (y i) (w i) (ρ i) (r i) (u₀ R i) / ((S.lam i : ℝ) ^ 2 * Real.log (u₀ R i)))
      (R.U : Filter ℕ) (𝓝 (S.fieldDefAddAbs x z)) := by
  have ok : (P₀ R).IsValid R := inf_isValid_and_inf.1
  have lim := (S.impGe_fam_inf ok).fn229 x z y w ρ r c (fun i => u₀ R i) 1 h hw ?_ (tendsto_const_nhds.congr' ?_)
  · rwa [one_smul] at lim
  · filter_upwards [ok.1] with i hi
    refine ⟨int i, integralIn2 i, by exact_mod_cast hρ i, by exact_mod_cast hr i, ?_⟩
    rw [Nat.abs_cast]
    exact_mod_cast one_le_two.trans hi
  · filter_upwards [ok.zero_lt_log2] with i hi
    rw [Rat.cast_natCast, Nat.abs_cast, NNReal.coe_one]
    exact (div_self hi.ne').symm

private theorem fieldDef_aux_eq_fieldDef (h : S.Struct41 y x.1) (h' : S.Struct41 y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepLeStep (y i) (y' i)) (z : S.X) (a : ℕ) :
    S.fieldDefAddAbs (S.aux11 a x ⊞ S.aux11 a x') (S.aux11 a z) =
      S.fieldDefAddAbs (S.aux11 a x) (S.aux11 a z) + S.fieldDefAddAbs (S.aux11 a x') (S.aux11 a z) := by
  obtain ⟨v, fn94, int, steps⟩ := h.and_and_dist_aux a
  obtain ⟨v', hv', integralIn2, steps'⟩ := h'.and_and_dist_aux a
  obtain ⟨w, hw, x2, -⟩ := (S.struct_rep_one z).and_and_dist_aux a
  have fn230 : ∀ i, 2 * a * S.lam i ≤ 4 * a * S.lam i := fun i => by gcongr; norm_num
  have mulAddTheoremComm := tendsto_eq_gt_div9 (x := S.aux11 a x ⊞ S.aux11 a x') (fn94.box hv').1 hw (c := 4 * a)
    (fun i => (int i).box (integralIn2 i)) x2 (fun i => le_of_eq (by ring)) fn230
  refine tendsto_nhds_unique mulAddTheoremComm (((tendsto_eq_gt_div9 fn94 hw int x2 fn230 fn230).add
    (tendsto_eq_gt_div9 hv' hw integralIn2 x2 fn230 fn230)).congr' ?_)
  filter_upwards [hc] with i hi
  rw [NSStep.add_eq_add17 S.d (int i) (integralIn2 i) ((steps i).stepLe (steps' i) hi), add_div]

theorem Struct41.fieldDef_eq_fieldDef_add (h : S.Struct41 y x.1) (h' : S.Struct41 y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepLeStep (y i) (y' i)) (z : S.X) : S.fieldDefAddAbs (x ⊞ x') z = S.fieldDefAddAbs x z + S.fieldDefAddAbs x' z := by
  have field133 := S.field133 (inf_isValid_and_inf (R := R)).1
  have clip : ∀ x : S.X, Tendsto (fun a : ℕ => S.aux11 a x) atTop (𝓝 x) := fun x =>
    (S.tendstoEqGtAtTop x).comp tendsto_natCast_atTop_atTop
  have point := (field133.continuous8.tendsto z).comp (clip z)
  have box : Tendsto (fun a : ℕ => S.aux11 a x ⊞ S.aux11 a x') atTop (𝓝 (x ⊞ x')) :=
    (MetricSpaceZeroMulAction.continuous_eq_gt_one.tendsto (x, x')).comp (f := fun a : ℕ => (S.aux11 a x, S.aux11 a x'))
      ((clip x).prodMk_nhds (clip x'))
  exact tendsto_nhds_unique (field133.tendsto_eq_gt10 box point)
    (((field133.tendsto_eq_gt10 (clip x) point).add (field133.tendsto_eq_gt10 (clip x') point)).congr fun a =>
      (fieldDef_aux_eq_fieldDef h h' hc z a).symm)

private theorem zero_le_sum_primes (U U' : S.A.M.Sub Unit) :
    0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.relInclOfToReal ℓ U U' :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem one_le_lam_mul : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ S.lam i * R.J i :=
  S.one_le_lam_and.mono fun _ hi => one_le_mul_of_one_le_of_one_le hi.1 hi.2

theorem WordDegExists.tendsto_eq_gt_sum_primes_log_mul (h : S.WordDegExists T) (h' : S.WordDegExists T') : Tendsto (fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.relInclOfToReal ℓ (T i) (T' i)) / (S.lam i * R.J i)) (R.U : Filter ℕ)
    (𝓝 (S.eqGtSum T T')) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine tendsto5 R.U (C := C + C' + 4) ?_
  filter_upwards [hC, hC', one_le_lam_mul (S := S)] with i hi hi' one
  have sup := S.d.aux214 (h.word i) (h'.word i)
  rw [Fintype.card_unit, Nat.cast_one] at sup
  rw [abs_of_nonneg (div_nonneg (zero_le_sum_primes _ _) (by linarith)), div_le_iff₀ (by linarith)]
  linarith [S.d.nonpos _ ((h.word i).sup (h'.word i)), S.d.nonpos _ ((h.word i).inf (h'.word i))]

theorem WordDegExists.zero_le_eqGt (h : S.WordDegExists T) (h' : S.WordDegExists T') : 0 ≤ S.eqGtSum T T' :=
  ge_of_tendsto (h.tendsto_eq_gt_sum_primes_log_mul h') ((one_le_lam_mul (S := S)).mono fun _ one =>
    div_nonneg (zero_le_sum_primes _ _) (by linarith))

private theorem WordDegExists.tendsto_eq_gt_addSub (h : S.WordDegExists T) (h' : S.WordDegExists T') :
    Tendsto (fun i => S.d.addSubSum (S.lamGeZeroSmulIndic T i) (S.lamGeZeroSmulIndic T' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.fn179 (T ⊔ T') + S.fn179 (T ⊓ T') - S.fn179 T - S.fn179 T' - S.eqGtSum T T')) := by
  refine ((((((h.aux20 h').tendsto_eq_gt_deg.add (h.aux41 h').tendsto_eq_gt_deg).sub h.tendsto_eq_gt_deg).sub h'.tendsto_eq_gt_deg).sub
    (h.tendsto_eq_gt_sum_primes_log_mul h'))).congr' ?_
  filter_upwards [S.one_le_lam] with i one
  rw [lamGeZeroSmulIndic, lamGeZeroSmulIndic, NSStep.addSub_smul_indic_aux S.d (h.word i) (h'.word i), NNReal.coe_natCast, sq, mul_assoc,
    mul_div_mul_left _ _ (by linarith)]
  simp only [← add_div, ← sub_div, Pi.sup_apply, Pi.inf_apply]

private theorem stepLe_lamGe (le : T' ≤ T) (i : ℕ) : StepLeStep (S.lamGeZeroSmulIndic T i) (S.lamGeZeroSmulIndic T' i) :=
  ((NSStep.step_smul _ _).aux30 _).stepLe ((NSStep.step_smul _ _).aux30 _) (NSStep.stepLe_indic (le i))

theorem WordDegExists.addAbs_add_addAbs_add (h : S.WordDegExists T) (h' : S.WordDegExists T') (z : S.X) :
    S.addAbsExistsDef z T + S.addAbsExistsDef z T' + S.eqGtSum T T' ≤ S.addAbsExistsDef z (T ⊔ T') + S.addAbsExistsDef z (T ⊓ T') := by
  have col := depth_mul_fam_field (c := 1) inf_isValid_and_inf.1 rfl (S.eq27.ν (P₀ R) z) h.struct_lamGe_absExists_one h'.struct_lamGe_absExists_one
    (fun i => (one_mul (S.lam i)).symm ▸ integralIn_lamGe_lam T i) (fun i => (one_mul (S.lam i)).symm ▸ integralIn_lamGe_lam T' i)
    (.of_forall fun _ => le_rfl) (h.tendsto_eq_gt_addSub h')
  rw [inf_isValid_and_inf.2, one_mul, h.absExists_eq_absExists2 h'] at col
  have chain := (h.aux20 h').struct_lamGe_absExists_one.fieldDef_eq_fieldDef_add (h.aux41 h').struct_lamGe_absExists_one (.of_forall (stepLe_lamGe inf_le_sup)) z
  change S.fieldDefAddAbs _ z + S.fieldDefAddAbs _ z - S.fieldDefAddAbs _ z ≤ _ at col
  simp only [addAbsExistsDef]
  linarith

theorem rescaleBy (S : ImpImp5 R) : S.eq27.ZeroZero2 := by
  intro u u' ξ field47 x z hu hu' e
  have size : R.fn65 (fun i => Real.log (u₀ R i / (1 : ℕ))) = 1 := by
    simp only [Nat.cast_one, div_one]
    exact inf_isValid_and_inf.2
  have mul2 : ∀ {u : ℕ → ℕ} (ξ 𝔡 : ℝ≥0), (fn3.inf u).IsValid R → (𝔡 : ℝ) = (fn3.inf u).depth R →
      (fn3.inf u).depth R * (S.fam _).field5 x ((S.fam (.inf u)).ν (ξ • z)) =
        S.fn208 (fun _ => 1) (u₀ R) x ((ξ * 𝔡) • z) := fun {u} ξ 𝔡 hu h6 => by
    have ne : 𝔡 ≠ 0 := (NNReal.coe_pos.1 (h6 ▸ hu.2.2 u rfl)).ne'
    rw [S.inf2 (c := u₀ R) (fun i => ⟨one_pos, Nat.ceil_pos.2 (Real.exp_pos _)⟩) inf_isValid_and_inf.1.2.1 u 𝔡⁻¹ x _ hu
      (by rw [size, ← h6, ← NNReal.coe_mul, inv_mul_cancel₀ ne, NNReal.coe_one]), ← mul_smul, mul_comm ξ,
      inv_mul_cancel_left₀ ne]
  lift (fn3.inf u).depth R to ℝ≥0 using (hu.2.2 u rfl).le with 𝔡 h6
  lift (fn3.inf u').depth R to ℝ≥0 using (hu'.2.2 u' rfl).le with h8 h9
  rw [h6, h9]
  refine (mul2 ξ 𝔡 hu h6).trans (Eq.trans ?_ (mul2 field47 h8 hu' h9).symm)
  rw [show ξ * 𝔡 = field47 * h8 by exact_mod_cast e]

end ImpImp5
end CoreLib.NSAbsFinEq
