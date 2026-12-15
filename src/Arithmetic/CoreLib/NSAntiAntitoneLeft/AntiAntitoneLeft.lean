module

public import Arithmetic.CoreLib.RFiltration.RealIciEqStep

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace CoreLib.NSAntiAntitoneLeft

structure AntiAntitoneLeft (E : ℝ) (e : ℝ → ℝ) : Prop where
  anti : Antitone e
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Ioc (t - ε) t, e s = e t
  low : ∃ a, ∀ t ≤ a, e t = E
  high : ∃ b, ∀ t, b ≤ t → e t = 0

def sSupAbsLeTheoremImp (e : ℝ → ℝ) (h : ℝ) : ℝ := sSup {t | h ≤ e t}

theorem sSup_eq {e : ℝ → ℝ} {h a : ℝ} (ha : ∀ t, h ≤ e t ↔ t ≤ a) : sSupAbsLeTheoremImp e h = a := by
  rw [sSupAbsLeTheoremImp, show {t | h ≤ e t} = Iic a from Set.ext ha, csSup_Iic]

namespace AntiAntitoneLeft
variable {E F G : ℝ} {e e' f f' g g' : ℝ → ℝ}

theorem le (p : AntiAntitoneLeft E e) (t : ℝ) : e t ≤ E :=
  let ⟨a, ha⟩ := p.low
  (p.anti (min_le_left t a)).trans_eq (ha _ (min_le_right t a))

theorem zero_le29 (p : AntiAntitoneLeft E e) (t : ℝ) : 0 ≤ e t :=
  let ⟨b, hb⟩ := p.high
  (hb _ (le_max_right t b)).ge.trans (p.anti (le_max_left t b))

theorem zero_le25 (p : AntiAntitoneLeft E e) : 0 ≤ E := (p.zero_le29 0).trans (p.le 0)

theorem le_sSup_iff_le (p : AntiAntitoneLeft E e) {h : ℝ} (hh : h ∈ Ioc 0 E) (t : ℝ) : t ≤ sSupAbsLeTheoremImp e h ↔ h ≤ e t := by
  obtain ⟨a, ha⟩ := p.low
  obtain ⟨b, hb⟩ := p.high
  have bdd : BddAbove {t | h ≤ e t} := ⟨b, fun s hs => le_of_not_gt fun hbs =>
    hh.1.not_ge (le_of_le_of_eq hs (hb s hbs.le))⟩
  have ne : {t | h ≤ e t}.Nonempty := ⟨a, hh.2.trans_eq (ha a le_rfl).symm⟩
  refine ⟨fun ht => ?_, fun ht => le_csSup bdd ht⟩
  obtain ⟨ε, hε, imp2⟩ := p.left (sSupAbsLeTheoremImp e h)
  obtain ⟨s, hs, lt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSupAbsLeTheoremImp e h) hε)
  exact (le_of_le_of_eq hs (imp2 s ⟨lt, le_csSup bdd hs⟩)).trans (p.anti ht)

theorem antitoneOn_sSup_ioc_zero (p : AntiAntitoneLeft E e) : AntitoneOn (sSupAbsLeTheoremImp e) (Ioc 0 E) := fun _ h₁ _ h₂ le =>
  (p.le_sSup_iff_le h₁ _).2 (le.trans ((p.le_sSup_iff_le h₂ _).1 le_rfl))

theorem aEMeasurable_sSup_restrict_ioc (p : AntiAntitoneLeft E e) : AEMeasurable (sSupAbsLeTheoremImp e) (volume.restrict (Ioc 0 E)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioc p.antitoneOn_sSup_ioc_zero

theorem le123 (p : AntiAntitoneLeft E e) : ∃ C, ∀ h ∈ Ioc 0 E, |sSupAbsLeTheoremImp e h| ≤ C := by
  obtain ⟨a, ha⟩ := p.low
  obtain ⟨b, hb⟩ := p.high
  refine ⟨max |a| |b|, fun h hh => abs_le_max_abs_abs ?_ ?_⟩
  · exact (p.le_sSup_iff_le hh a).2 (hh.2.trans_eq (ha a le_rfl).symm)
  · exact le_of_not_ge fun le => hh.1.not_ge (((p.le_sSup_iff_le hh b).1 le).trans_eq (hb b le_rfl))

theorem integrableOn_eq_gt_sSup (p : AntiAntitoneLeft E e) (p' : AntiAntitoneLeft E e') :
    IntegrableOn (fun h => sSupAbsLeTheoremImp e h * sSupAbsLeTheoremImp e' h) (Ioc 0 E) := by
  obtain ⟨C, hC⟩ := p.le123
  obtain ⟨C', hC'⟩ := p'.le123
  refine (integrable_const (C * C')).mono' (p.aEMeasurable_sSup_restrict_ioc.mul p'.aEMeasurable_sSup_restrict_ioc).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun h hh => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC h hh) (hC' h hh) (abs_nonneg _) ((abs_nonneg _).trans (hC h hh))

theorem intervalIntegrable_eq_gt_sSup (p : AntiAntitoneLeft E e) (p' : AntiAntitoneLeft E e') :
    IntervalIntegrable (fun h => sSupAbsLeTheoremImp e h * sSupAbsLeTheoremImp e' h) volume 0 E :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le p.zero_le25).2 (p.integrableOn_eq_gt_sSup p')

def lawOn (E : ℝ) (e e' : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 E)).map fun h => (sSupAbsLeTheoremImp e h, sSupAbsLeTheoremImp e' h)

instance : IsFiniteMeasure (lawOn E e e') := by unfold lawOn; infer_instance

theorem lawOn_real_ici_eq (p : AntiAntitoneLeft E e) (p' : AntiAntitoneLeft E e') (s t : ℝ) :
    (lawOn E e e').real (Ici s ×ˢ Ici t) = min (e s) (e' t) := by
  have aux22 : MeasurableSet (Ici s ×ˢ Ici t) := measurableSet_Ici.prod measurableSet_Ici
  have pre : (fun h => (sSupAbsLeTheoremImp e h, sSupAbsLeTheoremImp e' h)) ⁻¹' (Ici s ×ˢ Ici t) ∩ Ioc 0 E = Ioc 0 (min (e s) (e' t)) := by
    ext h
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ici, mem_Ioc, le_min_iff]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hh⟩
      exact ⟨hh.1, (p.le_sSup_iff_le hh s).1 h₁, (p'.le_sSup_iff_le hh t).1 h₂⟩
    · rintro ⟨h₀, h₁, h₂⟩
      have hh : h ∈ Ioc 0 E := ⟨h₀, h₁.trans (p.le s)⟩
      exact ⟨⟨(p.le_sSup_iff_le hh s).2 h₁, (p'.le_sSup_iff_le hh t).2 h₂⟩, hh⟩
  rw [measureReal_def, lawOn, Measure.map_apply_of_aemeasurable (p.aEMeasurable_sSup_restrict_ioc.prodMk p'.aEMeasurable_sSup_restrict_ioc) aux22,
    Measure.restrict_apply' measurableSet_Ioc, pre, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (le_min (p.zero_le29 s) (p'.zero_le29 t))]

theorem integrable_eq_gt_lawOn (p : AntiAntitoneLeft E e) (p' : AntiAntitoneLeft E e') :
    Integrable (fun z : ℝ × ℝ => z.1 * z.2) (lawOn E e e') :=
  (integrable_map_measure (by fun_prop) (p.aEMeasurable_sSup_restrict_ioc.prodMk p'.aEMeasurable_sSup_restrict_ioc)).2 (p.integrableOn_eq_gt_sSup p')

theorem integral_lawOn_eq_integral2 (p : AntiAntitoneLeft E e) (p' : AntiAntitoneLeft E e') :
    ∫ z, z.1 * z.2 ∂lawOn E e e' = ∫ h in (0 : ℝ)..E, sSupAbsLeTheoremImp e h * sSupAbsLeTheoremImp e' h := by
  rw [lawOn, integral_map (p.aEMeasurable_sSup_restrict_ioc.prodMk p'.aEMeasurable_sSup_restrict_ioc) (by fun_prop),
    intervalIntegral.integral_of_le p.zero_le25]

theorem integral_zero_sSup_mul2 (fn37 : AntiAntitoneLeft E e) (pe' : AntiAntitoneLeft E e') (pf : AntiAntitoneLeft F f) (pf' : AntiAntitoneLeft F f')
    (h6 : AntiAntitoneLeft G g) (h8 : AntiAntitoneLeft G g') (h : ∀ s t, min (g s) (g' t) = min (e s) (e' t) + min (f s) (f' t)) :
    ∫ h in (0 : ℝ)..G, sSupAbsLeTheoremImp g h * sSupAbsLeTheoremImp g' h =
      (∫ h in (0 : ℝ)..E, sSupAbsLeTheoremImp e h * sSupAbsLeTheoremImp e' h) + ∫ h in (0 : ℝ)..F, sSupAbsLeTheoremImp f h * sSupAbsLeTheoremImp f' h := by
  have sum : lawOn G g g' = lawOn E e e' + lawOn F f f' := RFiltration.eq91 fun s t => by
    rw [measureReal_add_apply, h6.lawOn_real_ici_eq h8, fn37.lawOn_real_ici_eq pe', pf.lawOn_real_ici_eq pf', h]
  rw [← h6.integral_lawOn_eq_integral2 h8, ← fn37.integral_lawOn_eq_integral2 pe', ← pf.integral_lawOn_eq_integral2 pf', sum,
    integral_add_measure (fn37.integrable_eq_gt_lawOn pe') (pf.integrable_eq_gt_lawOn pf')]

theorem integral_zero_sSup_mul_sSup_eq_integral (fn37 : AntiAntitoneLeft E e) (pf : AntiAntitoneLeft F f) (h6 : AntiAntitoneLeft G g) (h : ∀ t, g t = e t + f t) :
    ∫ h in (0 : ℝ)..G, sSupAbsLeTheoremImp g h * sSupAbsLeTheoremImp g h =
      (∫ h in (0 : ℝ)..E, sSupAbsLeTheoremImp e h * sSupAbsLeTheoremImp e h) + ∫ h in (0 : ℝ)..F, sSupAbsLeTheoremImp f h * sSupAbsLeTheoremImp f h := by
  refine integral_zero_sSup_mul2 fn37 fn37 pf pf h6 h6 fun s t => ?_
  rcases le_total s t with st | st
  · rw [min_eq_right (h6.anti st), min_eq_right (fn37.anti st), min_eq_right (pf.anti st), h]
  · rw [min_eq_left (h6.anti st), min_eq_left (fn37.anti st), min_eq_left (pf.anti st), h]

theorem zero_lt_imp_eq (p : AntiAntitoneLeft E e) (h : ∫ h in (0 : ℝ)..E, sSupAbsLeTheoremImp e h * sSupAbsLeTheoremImp e h = 0) :
    (∀ t, 0 < t → e t = 0) ∧ ∀ t ≤ 0, e t = E := by
  rw [intervalIntegral.integral_of_le p.zero_le25, setIntegral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ => mul_self_nonneg _) (p.integrableOn_eq_gt_sSup p)] at h
  have null : ∀ a b, 0 ≤ a → b ≤ E → (∀ r ∈ Ioc a b, sSupAbsLeTheoremImp e r ≠ 0) → b ≤ a := fun a b ha hb ne => by
    have : volume (Ioc a b) = 0 := by
      refine measure_mono_null (fun r hr => ?_) ((ae_restrict_iff' measurableSet_Ioc).1 h)
      exact fun zero => ne r hr (mul_self_eq_zero.1 (zero ⟨ha.trans_lt hr.1, hr.2.trans hb⟩))
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
    linarith
  refine ⟨fun t ht => le_antisymm (null 0 _ le_rfl (p.le t) fun r hr => ?_) (p.zero_le29 t), fun t ht => ?_⟩
  · exact (ht.trans_le ((p.le_sSup_iff_le ⟨hr.1, hr.2.trans (p.le t)⟩ t).2 hr.2)).ne'
  · obtain ⟨ε, hε, imp2⟩ := p.left t
    rw [← imp2 (t - ε / 2) ⟨by linarith, by linarith⟩]
    refine le_antisymm (p.le _) (null _ _ (p.zero_le29 _) le_rfl fun r hr zero => hr.1.not_ge ?_)
    exact (p.le_sSup_iff_le ⟨(p.zero_le29 _).trans_lt hr.1, hr.2⟩ _).1 (by rw [zero]; linarith)

theorem integral_sub_pow (p : AntiAntitoneLeft E e) (p' : AntiAntitoneLeft E e') (c : ℝ) :
    ∫ h in (0 : ℝ)..E, (c * sSupAbsLeTheoremImp e h - sSupAbsLeTheoremImp e' h) ^ 2 = c ^ 2 * (∫ h in (0 : ℝ)..E, sSupAbsLeTheoremImp e h * sSupAbsLeTheoremImp e h) +
      (∫ h in (0 : ℝ)..E, sSupAbsLeTheoremImp e' h * sSupAbsLeTheoremImp e' h) - 2 * c * ∫ h in (0 : ℝ)..E, sSupAbsLeTheoremImp e h * sSupAbsLeTheoremImp e' h := by
  have i₁ := (p.intervalIntegrable_eq_gt_sSup p).const_mul (c ^ 2)
  have i₂ := p'.intervalIntegrable_eq_gt_sSup p'
  have i₃ := (p.intervalIntegrable_eq_gt_sSup p').const_mul (2 * c)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i₁ i₂, ← intervalIntegral.integral_sub (i₁.add i₂) i₃]
  exact intervalIntegral.integral_congr fun h _ => by ring

theorem integral_zero_sSup_mul (p : AntiAntitoneLeft E e) (p' : AntiAntitoneLeft E e') :
    (∫ h in (0 : ℝ)..E, sSupAbsLeTheoremImp e h * sSupAbsLeTheoremImp e' h) ^ 2 ≤
      (∫ h in (0 : ℝ)..E, sSupAbsLeTheoremImp e h * sSupAbsLeTheoremImp e h) * ∫ h in (0 : ℝ)..E, sSupAbsLeTheoremImp e' h * sSupAbsLeTheoremImp e' h := by
  have := discrim_le_zero (a := ∫ h in (0 : ℝ)..E, sSupAbsLeTheoremImp e h * sSupAbsLeTheoremImp e h)
    (b := -2 * ∫ h in (0 : ℝ)..E, sSupAbsLeTheoremImp e h * sSupAbsLeTheoremImp e' h) (c := ∫ h in (0 : ℝ)..E, sSupAbsLeTheoremImp e' h * sSupAbsLeTheoremImp e' h)
    fun c => by
      have nonneg : 0 ≤ ∫ h in (0 : ℝ)..E, (c * sSupAbsLeTheoremImp e h - sSupAbsLeTheoremImp e' h) ^ 2 :=
        intervalIntegral.integral_nonneg p.zero_le25 fun _ _ => sq_nonneg _
      rw [p.integral_sub_pow p'] at nonneg
      linarith
  rw [discrim] at this
  linarith

end AntiAntitoneLeft
end CoreLib.NSAntiAntitoneLeft
