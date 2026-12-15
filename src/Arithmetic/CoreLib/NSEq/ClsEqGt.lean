module

public import Arithmetic.CoreLib.NSEq.DistAuxPowEq
public import Arithmetic.CoreLib.NSEq.IInfMemIioEq

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.NSEq18
universe u
open MetricCone RFiltration

section One
variable {L : Type*} [ValLattice L]

theorem norm_pow_le_one (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |p.1| |p.2| with h | h
  · rw [max_eq_right h, sq_abs]; linarith [sq_nonneg p.1]
  · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg p.2]

theorem pow_add_pow_le2 (p : ℝ × ℝ) : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
  rw [Real.norm_eq_abs, sq_abs] at h₁ h₂
  linarith

theorem integrable_eq_gt_norm (x y : RFiltration L) : Integrable (fun p : ℝ × ℝ => ‖p‖ ^ 2) (joint x y) :=
  ((memLp_eq_gt_one x y).integrable_sq.add (memLp_eq_gt_joint x y).integrable_sq).mono' (by fun_prop)
    (ae_of_all _ fun p => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (norm_pow_le_one p))

theorem integral_joint_le_dist (x y : RFiltration L) (A : ℝ≥0) :
    ∫ p, fn198 A p ∂joint x y ≤ dist x (x.aux11 A) ^ 2 + dist y (y.aux11 A) ^ 2 := by
  have cont := continuous_imp (E := ℝ) A
  have integralIn := integrable6 (integrable_eq_gt_norm_pow_lawOn x) A
  have h6 := integrable6 (integrable_eq_gt_norm_pow_lawOn y) A
  rw [dist_aux_pow_eq, dist_aux_pow_eq]
  rw [← joint_map_eq_lawOn2 x y] at integralIn ⊢
  rw [← joint_map_eq_lawOn x y] at h6 ⊢
  have x2 := integralIn.comp_measurable measurable_fst
  have x3 := h6.comp_measurable measurable_snd
  rw [integral_map measurable_fst.aemeasurable cont.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable cont.aestronglyMeasurable]
  refine (integral_mono (integrable6 (integrable_eq_gt_norm x y) A) (x2.add x3) fun p => ?_).trans_eq
    (integral_add x2 x3)
  simp only [fn198, Pi.add_apply, Function.comp_apply, Prod.norm_def]
  rcases le_total ‖p.1‖ ‖p.2‖ with h | h
  · rw [max_eq_right h]; linarith [sq_nonneg (max (‖p.1‖ - A) 0)]
  · rw [max_eq_left h]; linarith [sq_nonneg (max (‖p.2‖ - A) 0)]
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, ValLattice (L i)] {N : Type u} [ValLattice N]
  (U : ValLattice.Struct29 𝒰 L N) {x y : ∀ i, RFiltration (L i)}

theorem GtZeroExistsZero.integral_joint_le (hx : GtZeroExistsZero 𝒰 x) (hy : GtZeroExistsZero 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), ∫ p, fn198 A p ∂joint (x i) (y i) ≤ ε := by
  obtain ⟨A, hA⟩ := hx.paired hy (Real.sqrt_pos.2 (half_pos hε))
  refine ⟨A, hA.mono fun i hi => (integral_joint_le_dist _ _ A).trans ?_⟩
  linarith [pow_le_pow_left₀ dist_nonneg hi.1 2, pow_le_pow_left₀ dist_nonneg hi.2 2, Real.sq_sqrt (half_pos hε).le]

def clsEqGt (x : ∀ i, RFiltration (L i)) (a : ℝ) : N := U.cls fun i => (x i).step a

def iInfMemIio (x : ∀ i, RFiltration (L i)) (a : ℝ) : N := ⨅ b ∈ Iio a, clsEqGt U x b

theorem antitone_clsEq (x : ∀ i, RFiltration (L i)) : Antitone (clsEqGt U x) :=
  fun _ _ h => OrderHomClass.mono U.cls fun i => (x i).anti h

theorem antitone_iInf (x : ∀ i, RFiltration (L i)) : Antitone (iInfMemIio U x) :=
  fun _ _ h => biInf_mono (Iio_subset_Iio h)

theorem iInf_le_clsEq (x : ∀ i, RFiltration (L i)) {a b : ℝ} (h : b < a) : iInfMemIio U x a ≤ clsEqGt U x b :=
  biInf_le _ (mem_Iio.2 h)

theorem tendsto_eq_gt_joint (x y : ∀ i, RFiltration (L i)) (a b : ℝ) :
    Tendsto (fun i => (joint (x i) (y i)).real (Ici a ×ˢ Ici b)) 𝒰 (𝓝 (val (clsEqGt U x a ⊓ clsEqGt U y b))) := by
  simp only [joint_real_ici_eq_step, clsEqGt, ← map_inf U.cls]
  exact U.tendsto_eq_gt4 _

theorem real_ici_eq_iInf {γ : Measure (ℝ × ℝ)} [IsFiniteMeasure γ] (h : ImpContinuousImp (fun i => joint (x i) (y i)) 𝒰 γ)
    (a b : ℝ) : γ.real (Ici a ×ˢ Ici b) = val (iInfMemIio U x a ⊓ iInfMemIio U y b) := by
  have pos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => Nat.one_div_pos_of_nat
  have h6 : ∀ c : ℝ, Monotone fun n : ℕ => c - 1 / ((n : ℝ) + 1) := fun c m n hmn =>
    sub_le_sub_left (Nat.one_div_le_one_div hmn) c
  have step : ∀ {a b a' b' : ℝ}, a' < a → b' < b → val (clsEqGt U x a ⊓ clsEqGt U y b) ≤ γ.real (Ici a' ×ˢ Ici b') ∧
      γ.real (Ici a ×ˢ Ici b) ≤ val (clsEqGt U x a' ⊓ clsEqGt U y b') := fun {a b a' b'} ha hb => by
    have sub : Ioi a' ×ˢ Ioi b' ⊆ Ici a' ×ˢ Ici b' := prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self
    have key := h.real_le_of_tendsto_eq (F := Ici a ×ˢ Ici b) (G := Ioi a' ×ˢ Ioi b') (isClosed_Ici.prod isClosed_Ici)
      (isOpen_Ioi.prod isOpen_Ioi) (prod_mono (Ici_subset_Ioi.2 ha) (Ici_subset_Ioi.2 hb))
    refine ⟨(key.1 _ (tendsto_eq_gt_joint U x y a b)).trans (measureReal_mono sub), ?_⟩
    exact key.2 _ _ (tendsto_eq_gt_joint U x y a' b') fun i => measureReal_mono sub
  refine le_antisymm ?_ ?_
  · have lim := ValLattice.tendsto_eq_gt_atTop_iInf (a := fun n : ℕ => clsEqGt U x (a - 1 / (n + 1)) ⊓ clsEqGt U y (b - 1 / (n + 1)))
      fun m n hmn => inf_le_inf (antitone_clsEq U x (h6 a hmn)) (antitone_clsEq U y (h6 b hmn))
    rw [iInf_inf_eq, ← iInf_mem_iio_eq (antitone_clsEq U x), ← iInf_mem_iio_eq (antitone_clsEq U y)] at lim
    exact ge_of_tendsto' lim fun n => (step (sub_lt_self a (pos n)) (sub_lt_self b (pos n))).2
  · have lim := tendsto_measure_iInter_atTop (μ := γ)
      (s := fun n : ℕ => Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)))
      (fun n => (measurableSet_Ici.prod measurableSet_Ici).nullMeasurableSet)
      (fun m n hmn => prod_mono (Ici_subset_Ici.2 (h6 a hmn)) (Ici_subset_Ici.2 (h6 b hmn))) ⟨0, measure_ne_top _ _⟩
    have meet : ∀ c : ℝ, ⋂ n : ℕ, Ici (c - 1 / ((n : ℝ) + 1)) = Ici c := fun c =>
      (iInf_mem_iio_eq (s := fun c : ℝ => Ici c) (fun _ _ => Ici_subset_Ici.2) c).symm.trans <| by
        ext t; simpa using ⟨fun h => le_of_forall_lt_imp_le_of_dense h, fun h b hb => hb.le.trans h⟩
    have both : ⋂ n : ℕ, Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)) = Ici a ×ˢ Ici b := by
      simp only [Set.prod_eq, iInter_inter_distrib, ← preimage_iInter, meet]
    rw [both] at lim
    refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim) fun n => ?_
    obtain ⟨a', h₁, h₂⟩ := exists_between (sub_lt_self a (pos n))
    obtain ⟨b', h₃, h₄⟩ := exists_between (sub_lt_self b (pos n))
    exact (ModularVal.le79 (inf_le_inf (iInf_le_clsEq U x h₂) (iInf_le_clsEq U y h₄))).trans (step h₁ h₃).1

include U in
theorem impContinuous_eq_gt_joint (hx : GtZeroExistsZero 𝒰 x) (hy : GtZeroExistsZero 𝒰 y) : ∃ γ : Measure (ℝ × ℝ), ∃ _ : IsFiniteMeasure γ,
    ImpContinuousImp (fun i => joint (x i) (y i)) 𝒰 γ ∧ Integrable (fun p => ‖p‖ ^ 2) γ := by
  obtain ⟨C, hC⟩ := U.bdd
  obtain ⟨A, hA⟩ := hx.integral_joint_le hy 1 one_pos
  have hM : ∀ᶠ i in (𝒰 : Filter I), ∫ p, ‖p‖ ^ 2 ∂joint (x i) (y i) ≤ 2 * A ^ 2 * C + 2 := by
    filter_upwards [hC, hA] with i h₁ h₂
    have := integral_norm_pow_le (integrable_eq_gt_norm (x i) (y i)) A
    rw [joint_real_univ_eq] at this
    nlinarith [sq_nonneg A]
  obtain ⟨γ, fin, hγ⟩ := isFiniteMeasure_and_impContinuous 𝒰 (fun i => joint (x i) (y i)) (fun i => integrable_eq_gt_norm _ _)
    (hC.mono fun i hi => (joint_real_univ_eq _ _).trans_le hi) hM
  exact ⟨γ, fin, hγ, (hγ.integral_le (by fun_prop) (fun p => sq_nonneg _)
    (fun i => integrable_eq_gt_norm _ _) hM).1⟩

theorem antiAntitone_iInf (hx : GtZeroExistsZero 𝒰 x) : AntiAntitoneStep (iInfMemIio U x) := by
  obtain ⟨γ, _, hγ, int⟩ := impContinuous_eq_gt_joint U hx hx
  have hm : Measurable fun p : ℝ × ℝ => min p.1 p.2 := by fun_prop
  refine antiAntitone5 (antitone_iInf U x) (iInf_mem_iio_eq_iInf_mem_iio _) (μ := γ.map fun p => min p.1 p.2) (fun a => ?_) ?_ ?_
  · rw [map_measureReal_apply hm measurableSet_Ici, ← inf_idem (iInfMemIio U x a), ← real_ici_eq_iInf U hγ]
    congr 1
    ext p
    simp [Prod.le_def]
  · have lim := hγ (fun _ => 1) continuous_const 1 fun _ => abs_one.le
    simp only [integral_const, joint_real_univ_eq, smul_eq_mul, mul_one] at lim
    rw [map_measureReal_apply hm MeasurableSet.univ, preimage_univ]
    exact tendsto_nhds_unique lim U.tendsto_eq_gt_totalOf
  · refine (integrable_map_measure (by fun_prop) hm.aemeasurable).2 (integrable2 int (K := 0) (K' := 2)
      (by fun_prop) fun p => ?_)
    rw [Function.comp_apply, abs_of_nonneg (sq_nonneg _), zero_add]
    refine le_trans ?_ (pow_add_pow_le2 p)
    rcases min_choice p.1 p.2 with h | h <;> rw [h] <;> linarith [sq_nonneg p.1, sq_nonneg p.2]

structure Eq12 (x : ∀ i, RFiltration (L i)) (z : RFiltration N) : Prop where
  gtZero : GtZeroExistsZero 𝒰 x
  step : ∀ a, z.step a = iInfMemIio U x a

theorem aux422 (hx : GtZeroExistsZero 𝒰 x) : ∃ z, Eq12 U x z := ⟨.ofData _ (antiAntitone_iInf U hx), hx, fun _ => rfl⟩

variable {U} {z w : RFiltration N}

theorem Eq12.eq301 (h : Eq12 U x z) (h' : Eq12 U x w) : z = w :=
  RFiltration.ext (funext fun a => (h.step a).trans (h'.step a).symm)

theorem Eq12.tendsto_eq_gt_integral_joint_integral_joint (hx : Eq12 U x z) (hy : Eq12 U y w) {f : ℝ × ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ p, |f p| ≤ C * (1 + p.1 ^ 2 + p.2 ^ 2)) :
    Tendsto (fun i => ∫ p, f p ∂joint (x i) (y i)) 𝒰 (𝓝 (∫ p, f p ∂joint z w)) := by
  obtain ⟨γ, _, hγ, int⟩ := impContinuous_eq_gt_joint U hx.gtZero hy.gtZero
  have h6 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  rw [joint_eq z w fun a b => by rw [real_ici_eq_iInf U hγ, hx.step, hy.step]]
  refine hγ.tendsto_eq_gt_integral (fun i => integrable_eq_gt_norm _ _) int (hx.gtZero.integral_joint_le hy.gtZero) hf (K := 2 * C)
    fun p => (hC p).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (pow_add_pow_le2 p) h6]

end CoreLib.NSEq18
