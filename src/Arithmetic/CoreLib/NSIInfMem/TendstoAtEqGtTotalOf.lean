module

public import Arithmetic.CoreLib.RFiltration.Basic

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace CoreLib.NSIInfMem
open ModularVal ValLattice

structure TendstoAtTop (w : ℝ → ℝ) : Prop where
  lim : Tendsto w atTop (𝓝 0)
  int : ∃ r, IntegrableOn (fun a => a * w a) (Ioi r)

theorem TendstoAtTop.trivObj : TendstoAtTop fun _ => 0 := ⟨tendsto_const_nhds, 0, by simp⟩

theorem TendstoAtTop.add {u w : ℝ → ℝ} (hu : TendstoAtTop u) (hw : TendstoAtTop w) : TendstoAtTop fun a => u a + w a := by
  obtain ⟨r, hr⟩ := hu.int
  obtain ⟨t, ht⟩ := hw.int
  refine ⟨by simpa using hu.lim.add hw.lim, max r t, ?_⟩
  simp only [mul_add]
  exact (hr.mono_set (Ioi_subset_Ioi (le_max_left r t))).add (ht.mono_set (Ioi_subset_Ioi (le_max_right r t)))

theorem TendstoAtTop.eq_gt_mul2 {w : ℝ → ℝ} (hw : TendstoAtTop w) (C : ℝ) : TendstoAtTop fun a => C * w a := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨by simpa using hw.lim.const_mul C, r, ?_⟩
  simp only [mul_left_comm _ C]
  exact hr.const_mul C

theorem TendstoAtTop.aux104 {w : ℝ → ℝ} (hw : TendstoAtTop w) {k : ℝ} (hk : 0 < k) : TendstoAtTop fun a => w (a / k) := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨hw.lim.comp (tendsto_id.atTop_div_const hk), r * k, ?_⟩
  have h := (integrableOn_Ioi_comp_mul_right_iff (fun a => a * w a) (r * k) (inv_pos.2 hk)).2
    (by rwa [mul_inv_cancel_right₀ hk.ne'])
  refine IntegrableOn.congr_fun (h.const_mul k) (fun a _ => ?_) measurableSet_Ioi
  simp only [div_eq_mul_inv]
  field_simp

theorem TendstoAtTop.integrableOn_eq_gt_mul {v w : ℝ → ℝ} (hw : TendstoAtTop w) (anti : Antitone v) (nonneg : ∀ a, 0 ≤ v a)
    (le : ∀ᶠ a in atTop, v a ≤ w a) : IntegrableOn (fun a => a * v a) (Ioi 0) := by
  obtain ⟨r, hr⟩ := hw.int
  obtain ⟨t, ht⟩ := eventually_atTop.1 le
  set R := max 0 (max r t)
  have hR : 0 ≤ R := le_max_left _ _
  have hrR : r ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have h6 : t ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have imp2 : IntegrableOn (fun a => a * v a) (Icc 0 R) :=
    ((anti.antitoneOn _).integrableOn_isCompact isCompact_Icc).continuousOn_mul continuousOn_id isCompact_Icc
  have field35 : IntegrableOn (fun a => a * v a) (Ioi R) := by
    refine Integrable.mono' (hr.mono_set (Ioi_subset_Ioi hrR))
      (measurable_id.mul anti.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    have ha₀ : 0 ≤ a := hR.trans (le_of_lt ha)
    rw [Real.norm_of_nonneg (mul_nonneg ha₀ (nonneg a))]
    exact mul_le_mul_of_nonneg_left (ht a (h6.trans (le_of_lt ha))) ha₀
  refine (imp2.union field35).mono_set fun a ha => ?_
  rcases le_or_gt a R with h | h
  · exact Or.inl ⟨le_of_lt ha, h⟩
  · exact Or.inr h

variable {L : Type*} [ValLattice L]

theorem integrableOn_eq_gt_mul_iio_zero_iff (v : ℝ → ℝ) :
    IntegrableOn (fun a => a * v a) (Iio 0) ↔ IntegrableOn (fun a => a * v (-a)) (Ioi 0) := by
  constructor
  · intro h
    rw [← neg_zero] at h
    simpa using h.comp_neg_Ioi.neg
  · intro h
    rw [← neg_zero] at h
    simpa using h.comp_neg_Iio.neg

theorem tendstoAt_eq_gt_step (x : RFiltration L) : TendstoAtTop fun a => val (x.step a) := by
  refine ⟨?_, 0, x.integrableOnEqGtMulStep⟩
  have := tendsto_eq_gt_atTop_iInf x.anti
  rwa [x.bot, val_bot] at this

theorem tendstoAt_eq_gt_totalOf (x : RFiltration L) : TendstoAtTop fun a => totalOf L - val (x.step (-a)) := by
  refine ⟨?_, 0, (integrableOn_eq_gt_mul_iio_zero_iff _).1 x.integrableOnEqGtMulTotalOf⟩
  have mono : Monotone fun a => x.step (-a) := fun a b h => x.anti (neg_le_neg h)
  have top : ⨆ a, x.step (-a) = ⊤ := by rw [← x.top]; exact neg_surjective.iSup_comp x.step
  have := (tendsto_eq_gt_atTop_iSup mono).const_sub (totalOf L)
  rwa [top, totalOf, sub_self] at this

def IInfMemIio (s : ℝ → L) : Prop := ∀ a, ⨅ b ∈ Iio a, s b ≤ s a

theorem antiAntitone {s : ℝ → L} (anti : Antitone s) (left : IInfMemIio s) {u w : ℝ → ℝ} (hu : TendstoAtTop u)
    (hw : TendstoAtTop w) (hi : ∀ᶠ a in atTop, val (s a) ≤ u a) (lo : ∀ᶠ a in atTop, totalOf L - val (s (-a)) ≤ w a) :
    AntiAntitoneStep s where
  anti := anti
  left a := le_antisymm (le_iInf₂ fun _ hb => anti (le_of_lt hb)) (left a)
  top := by
    refine eq_top6 (sub_nonpos.1 (ge_of_tendsto hw.lim (lo.mono fun a ha => le_trans ?_ ha)))
    exact sub_le_sub_left (le79 (le_iSup s (-a))) _
  bot := eq_bot6 (ge_of_tendsto hu.lim (hi.mono fun a ha => (le79 (iInf_le s a)).trans ha))
  integrableOnEqGtMulStep := hu.integrableOn_eq_gt_mul (fun _ _ h => le79 (anti h)) (fun _ => zero_le28 _) hi
  integrableOnEqGtMulTotalOf := (integrableOn_eq_gt_mul_iio_zero_iff fun a => totalOf L - val (s a)).2 <|
    hw.integrableOn_eq_gt_mul (fun _ _ h => sub_le_sub_left (le79 (anti (neg_le_neg h))) _)
      (fun _ => sub_nonneg.2 (le_totalOf2 _)) lo

theorem antiAntitone6 {s : ℝ → L} (anti : Antitone s) (left : IInfMemIio s) (x y : RFiltration L) {k : ℝ} (hk : 0 < k)
    (hi : ∀ᶠ a in atTop, s a ≤ x.step (a / k)) (lo : ∀ᶠ a in atTop, y.step (-(a / k)) ≤ s (-a)) : AntiAntitoneStep s :=
  antiAntitone anti left ((tendstoAt_eq_gt_step x).aux104 hk) ((tendstoAt_eq_gt_totalOf y).aux104 hk) (hi.mono fun _ h => le79 h)
    (lo.mono fun _ h => sub_le_sub_left (le79 h) _)

theorem antiAntitone4 {s : ℝ → L} (anti : Antitone s) (left : IInfMemIio s)
    (hi : ∀ᶠ a in atTop, s a = ⊥) (lo : ∀ᶠ a in atTop, s (-a) = ⊤) : AntiAntitoneStep s :=
  antiAntitone anti left .trivObj .trivObj (hi.mono fun _ h => by rw [h, val_bot])
    (lo.mono fun _ h => by rw [h, totalOf, sub_self])

theorem iInf4 {s : ℝ → L} (h : ∀ a, ∀ᶠ b in 𝓝[<] a, s b ≤ s a) : IInfMemIio s := fun a => by
  obtain ⟨b, hb, hba⟩ := ((h a).and self_mem_nhdsWithin).exists
  exact iInf₂_le_of_le b hba hb

theorem le_iff_le2 (a c : ℝ) : ∀ᶠ b in 𝓝[<] a, b ≤ c ↔ a ≤ c := by
  rcases le_or_gt a c with h | h
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact iff_of_true ((le_of_lt hb).trans h) h
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with b hb
    exact iff_of_false (not_le.2 hb) h.not_ge

theorem aux327 (x : RFiltration L) {S : L} {a : ℝ} (h : ∀ b < a, S ≤ x.step b) : S ≤ x.step a := by
  rw [x.left a]
  exact le_iInf₂ h

theorem directed_ge_iio_eq (x : RFiltration L) (a : ℝ) : Directed (· ≥ ·) fun b : Iio a => x.step b :=
  Antitone.directed_ge fun _ _ h => x.anti h

theorem step_eq_iInf_iio (x : RFiltration L) (a : ℝ) : x.step a = ⨅ b : Iio a, x.step b := by
  rw [x.left a, iInf_subtype']

theorem antiAntitone_eq_gt_step3 (x : RFiltration L) {g : ℝ → ℝ} (mono : Monotone g) (left : ∀ a, ∀ b < g a, ∃ c < a, b ≤ g c)
    {k : ℝ} (hk : 0 < k) (hi : ∀ᶠ a in atTop, a / k ≤ g a) (lo : ∀ᶠ a in atTop, g (-a) ≤ -(a / k)) :
    AntiAntitoneStep fun a => x.step (g a) := by
  refine antiAntitone6 (x.anti.comp_monotone mono) (fun a => aux327 x fun b hb => ?_) x x hk
    (hi.mono fun _ h => x.anti h) (lo.mono fun _ h => x.anti h)
  obtain ⟨c, hc, hbc⟩ := left a b hb
  exact iInf₂_le_of_le c hc (x.anti hbc)

end CoreLib.NSIInfMem
