module

public import Arithmetic.CoreLib.NSAddLeAdd.MemUnit

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace CoreLib.NSAddLeAdd2
open LatticeSystem LatticeSystem.Sub Closed2
variable {T : Closed2} {n : T.toLatticeSystem.Sub Unit}

theorem integrableOn_ioi_zero {f : ℝ → ℝ} (hf : Antitone f) {a : ℝ} (h : ∀ r, a ≤ r → f r = 0) :
    IntegrableOn f (Ioi 0) := by
  have h₁ : IntegrableOn f (Icc 0 a) := (hf.antitoneOn _).integrableOn_isCompact isCompact_Icc
  have h₂ : IntegrableOn f (Ici a) := (integrableOn_congr_fun h measurableSet_Ici).2 integrableOn_zero
  exact (h₁.union h₂).mono_set fun r hr => (le_total r a).imp (fun hra => ⟨le_of_lt hr, hra⟩) id

def drop (A B : T.toLatticeSystem.Sub Unit) (r : ℝ) : ℝ := (T.rel A (T.powerOf (-r) B)).toReal

theorem zero_le_drop (A B : T.toLatticeSystem.Sub Unit) (r : ℝ) : 0 ≤ drop A B r := ENNReal.toReal_nonneg

theorem rel_shift_eq_drop (A B : T.L Unit) (r : ℝ) : ModularVal.rel A (ShiftLattice.shift r B) = drop A.1 B.1 r := by
  have e : (ShiftLattice.shift r B).1 = T.powerOf (-r) B.1 := by rw [T.fintypePowerOfOne, neg_neg]; rfl
  rw [drop, ← e, ← T.fintypeSubRelEqRel, ← eq_rel_toReal inf_le_left]
  exact (eq_sub4 A.2 (A ⊓ ShiftLattice.shift r B).2).symm

theorem eq_sub (x x' : T.toSubUnitFintype.X) (r : ℝ) : PosPath.fn87 x x' r = drop x.pt.1 x'.pt.1 r := rel_shift_eq_drop _ _ r

theorem base_unit_one_eq : (ShiftLattice.base : T.L Unit).1 = T.o := LatticeSystem.Sub.pow_unit_eq2 T.o

variable {A A' B B' : T.toLatticeSystem.Sub Unit}

theorem drop_zero_eq_rel (hB : B ∈ T.L Unit) : drop A B 0 = (T.rel A B).toReal := by
  rw [drop, neg_zero, powerOf_zero_eq2 (T.fintypeLe _ hB)]

theorem antitone_drop (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : Antitone (drop A B) := fun r _ h =>
  ENNReal.toReal_mono (rel_ne6 (T.fintypeLe _ hA) (powerOf_mem (-r) hB))
    (T.rel_le_rel3 A (powerOf_le_powerOf2 (neg_le_neg h) (T.fintypeLe _ hB)))

theorem drop_eq_zero (hB : B ∈ T.L Unit) {a b r : ℝ} (h : A ≤ T.powerOf (-a) T.o) (h' : T.powerOf b T.o ≤ B)
    (hr : a + b ≤ r) : drop A B r = 0 := by
  have ho := T.fintypeLe _ (mem_unit7 (T := T))
  have : A ≤ T.powerOf (-r) B :=
    calc A ≤ T.powerOf (-r + b) T.o := h.trans (powerOf_le_powerOf2 (by linarith) ho)
      _ ≤ T.powerOf (-r) B := by
        rw [powerOf_add_powerOf _ _ ho]
        exact (powerOf_le_powerOf_iff _ (T.fintypeMemPowerOf _ _ ho) (T.fintypeLe _ hB)).2 h'
  rw [drop, T.rel2 this, ENNReal.toReal_zero]

def eqEq4 (hn : n ∈ T.L Unit) {φ : ℝ} (h : T.powerOf φ T.o ≤ n) (h' : n ≤ T.powerOf (-φ) T.o) : T.toSubUnitFintype.X where
  pt := ⟨n, hn⟩
  chain s hs := by
    have := T.fintypePowerOfOne (-s) (⟨n, hn⟩ : T.L Unit)
    rw [neg_neg] at this
    exact ((powerOf_zero_eq2 (T.fintypeLe _ hn)).ge.trans (powerOf_le_powerOf2 (neg_nonpos.2 hs) (T.fintypeLe _ hn))).trans this.le
  field160 := by
    simp only [rel_shift_eq_drop, base_unit_one_eq]
    exact integrableOn_ioi_zero (antitone_drop hn mem_unit7) (a := φ + 0) fun r =>
      drop_eq_zero mem_unit7 h' (powerOf_zero_eq2 (T.fintypeLe _ mem_unit7)).le
  field158 := by
    simp only [rel_shift_eq_drop, base_unit_one_eq]
    refine integrableOn_ioi_zero (antitone_drop mem_unit7 hn) (a := 0 + φ) fun r => drop_eq_zero hn ?_ h
    rw [neg_zero, powerOf_zero_eq2 (T.fintypeLe _ mem_unit7)]

theorem rel_one_toReal_le_dist (x x' : T.toSubUnitFintype.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := by
  rcases (dist_nonneg (x := x) (y := x')).eq_or_lt with h | h
  · rw [← h, dist_eq_zero.1 h.symm, T.rel_eq_zero2, ENNReal.toReal_zero]
  obtain ⟨μ, hμ, hell, -, hd⟩ := PosPath.and_eq2 x x'
  have : IsProbabilityMeasure μ := ⟨hμ.trans (by change ENNReal.ofReal (Fintype.card Unit) = 1; simp)⟩
  have hint : Integrable (fun a => a ^ 2) μ := Integrable.of_integral_ne_zero (hd ▸ (pow_pos h 2).ne')
  set d := dist x x'
  calc (T.rel x.pt.1 x'.pt.1).toReal = ∫ a, max (a - 0) 0 ∂μ := by rw [← hell, eq_sub, drop_zero_eq_rel x'.pt.2]
    _ ≤ ∫ a, (a ^ 2 / (2 * d) + d / 2) ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun a => le_max_right _ _)
        ((hint.div_const _).add (integrable_const _)) (.of_forall fun a => max_le ?_ (by positivity))
      rw [sub_zero, ← sub_nonneg, show a ^ 2 / (2 * d) + d / 2 - a = (a - d) ^ 2 / (2 * d) by field_simp; ring]
      positivity
    _ = d := by
      rw [integral_add (hint.div_const _) (integrable_const _), integral_div, ← hd]
      simp only [integral_const, probReal_univ, one_smul]
      field_simp
      ring

theorem dist_eq_dist10 (x x' : T.toSubUnitFintype.X) :
    dist x x' = √(2 * ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r)) := by
  simp only [PosPath.dist_eq_sqrt_mul_integral_ioi_zero, eq_sub]

theorem dist_pow_le_pow (x x' : T.toSubUnitFintype.X) {φ : ℝ} (h₁ : T.powerOf φ T.o ≤ x.pt.1) (h₂ : x.pt.1 ≤ T.powerOf (-φ) T.o)
    (h₁' : T.powerOf φ T.o ≤ x'.pt.1) (h₂' : x'.pt.1 ≤ T.powerOf (-φ) T.o) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) := by
  have hφ := zero_le49 (h₁.trans h₂)
  set c := (T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal with hc
  have hpos : ∀ r, 0 ≤ drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r := fun r =>
    add_nonneg (zero_le_drop _ _ r) (zero_le_drop _ _ r)
  have hle : ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r) ≤
      ∫ r in Ioi (0 : ℝ), (Iic (2 * φ)).indicator (fun _ => c) r := by
    refine integral_mono_of_nonneg (.of_forall hpos) ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioi]
      exact integrableOn_const measure_Ioc_lt_top.ne
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      by_cases hr' : r ≤ 2 * φ
      · rw [indicator_of_mem (mem_Iic.2 hr'), hc, ← drop_zero_eq_rel x'.pt.2, ← drop_zero_eq_rel x.pt.2]
        exact add_le_add (antitone_drop x.pt.2 x'.pt.2 (le_of_lt hr)) (antitone_drop x'.pt.2 x.pt.2 (le_of_lt hr))
      · have h6 : φ + φ ≤ r := by linarith [not_le.1 hr']
        simp only [indicator_of_notMem  (show r ∉ Iic (2 * φ) from hr'), drop_eq_zero x'.pt.2 h₂ h₁' h6,
          drop_eq_zero x.pt.2 h₂' h₁         h6, add_zero, le_refl]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
    setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), smul_eq_mul] at hle
  rw [dist_eq_dist10, Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg hpos))]
  linarith

def trunc (x : T.toSubUnitFintype.X) (φ : ℕ) : T.toSubUnitFintype.X :=
  eqEq4 (n := x.pt.1 ⊓ T.powerOf (-(φ : ℝ)) T.o ⊔ T.powerOf φ T.o) (φ := φ)
    ((T.L Unit).sup_mem ((T.L Unit).inf_mem x.pt.2 (powerOf_mem _ mem_unit7)) (powerOf_mem _ mem_unit7)) le_sup_right
    (sup_le inf_le_right (powerOf_le_powerOf2 (neg_le_self φ.cast_nonneg) (T.fintypeLe _ mem_unit7)))

theorem trunc_one_eq_one (x : T.toSubUnitFintype.X) (φ : ℕ) :
    (trunc x φ).pt.1 = x.pt.1 ⊓ T.powerOf (-(φ : ℝ)) T.o ⊔ T.powerOf φ T.o := rfl

theorem tendsto_eq_gt_rel (x : T.toSubUnitFintype.X) :
    Tendsto (fun φ => T.rel (trunc x φ).pt.1 x.pt.1 + T.rel x.pt.1 (trunc x φ).pt.1) atTop (𝓝 0) := by
  have h := (T.tails x.pt.1 x.pt.2).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun φ => ?_
  simp only [Function.comp, LatticeSystem.Sub.pow_unit_eq2, trunc_one_eq_one]
  rw [add_comm, T.rel_eq_rel6 inf_le_left]
  exact add_le_add ((T.rel_le_rel3 _ le_sup_left).trans_eq (T.fintypeSubRelEqRel _ _)) le_rfl

theorem drop_trunc_one_add (x : T.toSubUnitFintype.X) (φ : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r ≤ drop T.o x.pt.1 r + drop x.pt.1 T.o r := by
  have ho := T.fintypeLe _ (mem_unit7 (T := T))
  have hx := T.fintypeLe _ x.pt.2
  have hxr : x.pt.1 ≤ T.powerOf (-r) x.pt.1 := (powerOf_zero_eq2 hx).ge.trans (powerOf_le_powerOf2 (neg_nonpos.2 hr) hx)
  refine add_le_add (ENNReal.toReal_mono (rel_ne6 ho (powerOf_mem _ x.pt.2)) ?_)
    (ENNReal.toReal_mono (rel_ne6 hx (powerOf_mem _ mem_unit7)) ?_)
  · rw [trunc_one_eq_one, T.rel_eq_rel6 (inf_le_left.trans hxr)]
    exact T.rel_le_rel7 (T.zeroLeImpFintypeMem _ φ.cast_nonneg _ ho) _
  · rw [← T.fintypeSubRelEqRel x.pt.1 (T.powerOf (-r) T.o)]
    refine T.rel_le_rel3 _ ?_
    rw [trunc_one_eq_one, powerOf_eq_powerOf _ ((T.C _).inf_mem hx (T.fintypeMemPowerOf _ _ ho)) (T.fintypeMemPowerOf _ _ ho), powerOf_eq_powerOf2 _ hx (T.fintypeMemPowerOf _ _ ho),
      ← powerOf_add_powerOf _ _ ho]
    exact le_sup_of_le_left (inf_le_inf hxr (powerOf_le_powerOf2 (add_le_of_nonpos_right (neg_nonpos.2 φ.cast_nonneg)) ho))

theorem tendsto_trunc_atTop (x : T.toSubUnitFintype.X) : Tendsto (trunc x) atTop (𝓝 x) := by
  have hdom : IntegrableOn (fun r => drop T.o x.pt.1 r + drop x.pt.1 T.o r) (Ioi 0) := by
    have h₁ := x.field160
    have h₂ := x.field158
    simp only [rel_shift_eq_drop, base_unit_one_eq] at h₁ h₂
    exact h₂.add h₁
  have hanti : ∀ φ, Antitone fun r => drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r := fun φ =>
    (antitone_drop (trunc x φ).pt.2 x.pt.2).add (antitone_drop x.pt.2 (trunc x φ).pt.2)
  have hpos : ∀ φ r, 0 ≤ drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r := fun φ r =>
    add_nonneg (zero_le_drop _ _ r) (zero_le_drop _ _ r)
  have h6 : Tendsto (fun φ => drop (trunc x φ).pt.1 x.pt.1 0 + drop x.pt.1 (trunc x φ).pt.1 0) atTop (𝓝 0) := by
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_eq_gt_rel x)).congr fun φ => ?_
    rw [drop_zero_eq_rel x.pt.2, drop_zero_eq_rel (trunc x φ).pt.2, Function.comp, ENNReal.toReal_add
      (rel_ne6 (T.fintypeLe _ (trunc x φ).pt.2) x.pt.2) (rel_ne6 (T.fintypeLe _ x.pt.2) (trunc x φ).pt.2)]
  have hint := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) _
    (fun φ => (hanti φ).measurable.aestronglyMeasurable) hdom
    (fun φ => (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => by
      rw [Real.norm_of_nonneg (hpos φ r)]
      exact drop_trunc_one_add x φ (le_of_lt hr)))
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr =>
      squeeze_zero (hpos · r) (fun φ => hanti φ (le_of_lt hr)) h6))
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_eq_dist10, integral_zero, mul_zero, Real.sqrt_zero] using (hint.const_mul 2).sqrt

end CoreLib.NSAddLeAdd2
