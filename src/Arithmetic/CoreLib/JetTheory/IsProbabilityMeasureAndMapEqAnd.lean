module
public import Arithmetic.CoreLib.JetTheory.ActSysActionStruct
import Arithmetic.CoreLib.JetTheory.GaussianRealZeroPowToNNReal
import Arithmetic.CoreLib.MetricCone.BigSumMem
import Arithmetic.CoreLib.RFiltration.IntegralUnivIci

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone

theorem map_eq_gt_sum_mul_eq_gaussianReal {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (h : ∀ a : ι → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun x => ∑ i, (a i : ℝ) * x i) = gaussianReal 0 v) (c : ι → ℝ) :
    μ.map (fun x => ∑ i, c i * x i) = gaussianReal 0 (∑ i, ∑ k, c i * c k * ∫ x, x i * x k ∂μ).toNNReal :=
  ExistsFintypeDecidableDef.map_eq_gt_sum_mul_eq_gaussianReal (X := fun i (x : ι → ℝ) => x i) measurable_pi_apply h c

theorem eq_gt_gaussianReal_zero {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] (v : ι → ℝ≥0)
    (h : ∀ c : ι → ℝ, μ.map (fun x => ∑ i, c i * x i) = gaussianReal 0 (∑ i, (c i ^ 2).toNNReal * v i)) :
    μ = Measure.pi fun i => gaussianReal 0 (v i) := by
  classical
  refine Measure.ext_of_charFunDual (funext fun φ => ?_)
  set c : ι → ℝ := fun i => φ (Pi.single i 1) with hc
  have form : ⇑φ = fun x => ∑ i, c i * x i := funext fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, _root_.map_smul, smul_eq_mul, hc, mul_comm]
  have single : ∀ i, ⇑(φ.comp (.single ℝ (fun _ => ℝ) i)) = (c i * ·) := fun i => funext fun t => by
    simp [form, Pi.single_apply]
  rw [charFunDual_pi]
  simp only [charFunDual_eq_charFun_map_one, single, gaussianReal_map_const_mul]
  rw [form, h]
  simp only [charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  simp [Finset.sum_div, Real.coe_toNNReal _ (sq_nonneg _)]

variable {L : Type} [ValLattice L]

theorem Pred14.aux461 {y : RFiltration L} {v : ℝ≥0} (h : y.lawOn = gaussianReal 0 v) : Pred14 y := by
  rw [Pred14, RFiltration.nrm_pow_eq_integral, h, ExistsFintypeDecidableDef.integral_pow_gaussianReal_zero_eq, Real.toNNReal_coe]
theorem Pred14.eq49 {y : RFiltration L} (h : Pred14 y) (h0 : y ≠ 0) (a : ℝ) : y.lawOn {a} = 0 := by
  have pos : 0 < nrm y ^ 2 := pow_pos ((zero_le_nrm y).lt_of_ne' (mt nrm_eq_zero_iff.1 h0)) 2
  have := nullSingletonClass_gaussianReal (μ := 0) (Real.toNNReal_pos.2 pos).ne'
  rw [h, measure_singleton]
theorem Pred14.totalOf {y : RFiltration L} (h : Pred14 y) : totalOf L = 1 := by
  rw [← RFiltration.real_univ_eq_totalOf y, h, probReal_univ]
theorem Pred14.pred_pred_pred_pred {y : RFiltration L} (h : Pred14 y) : ModP.Pred42 y := fun k => by
  rw [h, ExistsFintypeDecidableDef.gaussianReal_zero_pow_toNNReal, integrable_map_measure (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_pow, integral_const_mul, integral_pow_mul_gaussianReal]
  exact ⟨(integrable_eq_gt_pow2 _).const_mul _, (mul_comm _ _).le⟩

section Cells
variable {Ω : Type} [MeasurableSpace Ω] (C : MeasureFinIsFiniteMeasure Ω L)

private theorem sum_mem_eq_eq_gt {J : Type} (s : Finset J) (g : J → Lp ℝ 2 C.ν) :
    C.fn162 (∑ j ∈ s, g j) = ModP.bigSum s fun j => C.fn162 (g j) := by
  rw [ModP.bigSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => exact C.zero_zero2
  | cons j l ih => rw [List.map_cons, List.sum_cons, C.add_eq18, ih, List.map_cons, List.foldr_cons]

private theorem isProbabilityMeasure (h : totalOf L = 1) : IsProbabilityMeasure C.ν :=
  isProbabilityMeasure_iff_real.2 (by rw [← C.measurableSetImpCell _ .univ, C.cellUnivEq]; exact h)

variable {C} {z : RFiltration L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (h6 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  {g : Lp ℝ 2 C.ν} {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include h6 hg eg

private theorem joint_eq_map_eq_gt2 : RFiltration.joint (C.fn162 g) z = μ.map fun q => (g' q.1, q.2) :=
  RFiltration.joint_eq _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.step_eq_cell_abs g hg eg]
    exact h6 _ _ (hg measurableSet_Ici)

private theorem lawOn_eq_map_eq_gt_one (b : ℝ≥0) : (b • z ⊞₂ C.fn162 g).lawOn = μ.map fun q => g' q.1 + b * q.2 := by
  have scale := RFiltration.joint_rescaleBy_eq_joint_map_eq_gt 1 b (C.fn162 g) z
  rw [RFiltration.rescaleBy_one_eq, ← RFiltration.smul_eq11, joint_eq_map_eq_gt2 h6 hg eg, Measure.map_map (by fun_prop) (by fun_prop)] at scale
  rw [eq70, RFiltration.lawOn_eq_joint_map, scale, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, NNReal.coe_one, one_mul]

end Cells

section Sec142
variable {J : Type} [Fintype J] (C : MeasureFinIsFiniteMeasure (J → ℝ) L) {x : J → RFiltration L} {f : J → Lp ℝ 2 C.ν}
  (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.fn162 (f j) = x j)
include hf hx

private theorem eq_gt_sum_mul (a : J → ℝ≥0) : ∃ g : Lp ℝ 2 C.ν, (g =ᵐ[C.ν] fun q => ∑ j, (a j : ℝ) * q j) ∧
    C.fn162 g = ModP.bigSum Finset.univ fun j => a j • x j := by
  refine ⟨∑ j, (a j : ℝ) • f j, ?_, by simp only [sum_mem_eq_eq_gt, C.smul_eq_smul34, hx]⟩
  have term : ∀ j, ⇑((a j : ℝ) • f j) =ᵐ[C.ν] fun q => (a j : ℝ) * q j :=
    fun j => (Lp.coeFn_smul _ _).trans ((hf j).const_smul (a j : ℝ))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun j => (a j : ℝ) • f j, ae_all_iff.2 term] with q sum hq
  rw [sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hq j

omit [Fintype J] in
private theorem integral_mul_eq_inner_ (j k : J) : ∫ q, q j * q k ∂C.ν = inner_ (x j) (x k) := by
  rw [← hx, ← hx, RFiltration.inner__eq, C.joint_eq_map_eq_gt2, Measure.map_congr ((hf j).prodMk (hf k)),
    integral_map (by fun_prop) (by fun_prop)]

end Sec142

theorem isProbabilityMeasure_and_map_eq_and {J : Type} [Fintype J] (C : MeasureFinIsFiniteMeasure (J → ℝ) L) {x : J → RFiltration L} {f : J → Lp ℝ 2 C.ν}
    (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.fn162 (f j) = x j) {z : RFiltration L} (hz : ∀ a, C.Pred37 (z.step a))
    (h : ∀ (a : J → ℝ≥0) (b : ℝ≥0), Pred14 (b • z ⊞₂ ModP.bigSum Finset.univ fun j => a j • x j)) :
    ∃ μ : Measure ((J → ℝ) × ℝ), IsProbabilityMeasure μ ∧ μ.map Prod.fst = C.ν ∧
      (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
      ∀ (c : J → ℝ) (b : ℝ), μ.map (fun q => ∑ j, c j * q.1 j + b * q.2) = gaussianReal 0
        (∑ j, ∑ k, c j * c k * inner_ (x j) (x k) + 2 * b * ∑ j, c j * inner_ (x j) z + b ^ 2 * nrm z ^ 2).toNNReal := by
  obtain ⟨μ, _, fst, snd, h6, -⟩ := C.isFiniteMeasure_and_map_eq hz
  have zeroLtAnd : IsProbabilityMeasure μ := isProbabilityMeasure_iff_real.2 (by
    rw [← (h 0 0).totalOf, ← RFiltration.real_univ_eq_totalOf z, ← snd, map_measureReal_apply measurable_snd .univ, Set.preimage_univ])
  refine ⟨μ, zeroLtAnd, fst, h6, fun c b => ?_⟩
  let X : Option J → (J → ℝ) × ℝ → ℝ := fun i q => i.elim q.2 q.1
  have field91 : ∀ i, Measurable (X i) := by rintro (_ | j) <;> simp only [X, Option.elim] <;> fun_prop
  have cone : ∀ a : Option J → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun q => ∑ i, (a i : ℝ) * X i q) = gaussianReal 0 v := by
    intro a
    obtain ⟨g, eg, fn162⟩ := eq_gt_sum_mul C hf hx fun j => a (some j)
    have normal := h (fun j => a (some j)) (a none)
    rw [Pred14, ← fn162, lawOn_eq_map_eq_gt_one h6 (by fun_prop) eg] at normal
    exact ⟨_, by simpa only [Fintype.sum_option, X, Option.elim, add_comm] using normal⟩
  have h8 : ∀ j k, ∫ q, q.1 j * q.1 k ∂μ = inner_ (x j) (x k) := fun j k => by
    rw [← integral_mul_eq_inner_ C hf hx, ← fst, integral_map (by fun_prop) (by fun_prop)]
  have xz : ∀ j, ∫ q, q.1 j * q.2 ∂μ = inner_ (x j) z := fun j => by
    rw [← hx, RFiltration.inner__eq, joint_eq_map_eq_gt2 h6 (measurable_pi_apply j) (hf j), integral_map (by fun_prop) (by fun_prop)]
  have h9 : ∀ j, ∫ q, q.2 * q.1 j ∂μ = inner_ (x j) z := fun j => by simpa only [mul_comm] using xz j
  have impPolynomialMvPolynomial : ∫ q, q.2 * q.2 ∂μ = nrm z ^ 2 := by
    rw [RFiltration.nrm_pow_eq_integral, ← snd, integral_map (by fun_prop) (by fun_prop)]
    simp only [sq]
  have law := ExistsFintypeDecidableDef.map_eq_gt_sum_mul_eq_gaussianReal field91 cone fun i => i.elim b c
  simp only [Fintype.sum_option, X, Option.elim, h8, xz, h9, impPolynomialMvPolynomial, Finset.sum_add_distrib] at law
  simp only [add_comm (∑ j, c j * _) (b * _)]
  rw [law]
  congr 2
  simp only [mul_comm (c _) b, mul_assoc, ← Finset.mul_sum]
  ring

theorem eq_gt_gaussianReal_zero_nrm_pow_toNNReal {J : Type} [Fintype J] (C : MeasureFinIsFiniteMeasure (J → ℝ) L) {x : J → RFiltration L} {f : J → Lp ℝ 2 C.ν}
    (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.fn162 (f j) = x j)
    (h : ∀ a : J → ℝ≥0, Pred14 (ModP.bigSum Finset.univ fun j => a j • x j))
    (neImpImp : ∀ j k, j ≠ k → inner_ (x j) (x k) = 0) :
    C.ν = Measure.pi fun j => gaussianReal 0 (nrm (x j) ^ 2).toNNReal := by
  have := isProbabilityMeasure C (h 0).totalOf
  refine eq_gt_gaussianReal_zero _ _ fun c => (map_eq_gt_sum_mul_eq_gaussianReal C.ν (fun a => ?_) c).trans ?_
  · obtain ⟨g, eg, fn162⟩ := eq_gt_sum_mul C hf hx a
    have normal := h a
    rw [Pred14, ← fn162, C.lawOn_eq_map, Measure.map_congr eg] at normal
    exact ⟨_, normal⟩
  · have diag : ∀ j, ∑ k, c j * c k * inner_ (x j) (x k) = c j ^ 2 * nrm (x j) ^ 2 := fun j => by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ hk => by rw [neImpImp j k hk.symm, mul_zero],
        inner__eq_nrm_pow2, ← sq]
    simp only [integral_mul_eq_inner_ C hf hx, diag, ← Real.toNNReal_mul (sq_nonneg _)]
    rw [Real.toNNReal_sum_of_nonneg fun j _ => by positivity]

theorem pred_smul4 {V V' z : RFiltration L} (o : RFiltration.Opposite V V') (k : RFiltration.Pred64 V V' z)
    (h : ∀ a b : ℝ≥0, Pred14 (a • z ⊞₂ b • V)) (c : ℝ≥0) : Pred14 (z ⊞₂ c • V') := by
  have comm : RFiltration.Struct48 (fun _ : Unit => V) fun _ => V' := ⟨fun _ => o, fun _ _ => ⟨o.pred87, o.pred81⟩⟩
  obtain ⟨C, coord, pred5⟩ := comm.aux489
  obtain ⟨f, x2, fn162, h8⟩ := RFiltration.aux463 C coord ()
  obtain ⟨μ, _, -, h6, law⟩ := isProbabilityMeasure_and_map_eq_and C (x := fun _ => V) (f := fun _ => f) (fun _ => x2) (fun _ => fn162)
    (fun a => pred5 _ fun _ => k a) fun a b => by simpa using h b (a ())
  have eg : ⇑((c : ℝ) • -f) =ᵐ[C.ν] fun q => ∑ j, -(c : ℝ) * q j := by
    filter_upwards [Lp.coeFn_smul (c : ℝ) (-f), Lp.coeFn_neg f, x2] with q h₁ h₂ h₃
    rw [h₁, Pi.smul_apply, h₂, Pi.neg_apply, h₃]
    simp
  have box := lawOn_eq_map_eq_gt_one h6 (by fun_prop) eg 1
  rw [one_smul, C.smul_eq_smul34, h8] at box
  exact .aux461 (box.trans (law (fun _ => -c) _))

end CoreLib.JetTheory
