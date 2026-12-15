module

public import Arithmetic.CoreLib.ModP.IInfAddOfReal
public import Arithmetic.CoreLib.ModP.StepSub

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone RFiltration ModularVal

variable {K : Type}

theorem Pred16.le_mul {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π : ℝ} (hν : Pred16 ν π) {f : K → ℝ}
    (hf : ∀ s, 0 ≤ f s) {B : ℝ} (hB : ∀ T : Finset K, ∑ s ∈ T, f s ≤ B) : (𝔼 i, f (ν i)) ≤ π * B := by
  classical
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hπ : 0 ≤ π * Fintype.card ι := (Nat.cast_nonneg _).trans (hν (ν (Classical.arbitrary ι)))
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hcard, Finset.sum_comp f ν, mul_right_comm]
  refine le_trans (Finset.sum_le_sum fun s _ => ?_)
    ((Finset.mul_sum _ _ _).ge.trans (mul_le_mul_of_nonneg_left (hB (Finset.univ.image ν)) hπ))
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by convert hν s) (hf s)

namespace ValLatticeTotalOfEq
variable [Field K] [Infinite K] {M : FinSystem.{0} K} {hM : M.totalOf = 1} (L : ValLatticeTotalOfEq M hM)

theorem botEq3 : BotEqZero L.dg where
  bot := by rw [← map_bot L.fn274, L.eqZero2]
  top := by rw [← TopHomClass.map_top L.fn274, L.eqZero2]
  sub x y := by simpa using L.drop x y ∅
  eq73 := L.aux66

theorem bot_eq_bot2 (s : K) : L.ev s ⊥ = ⊥ := ValLattice.eq_bot10 (by rw [L.eq66, ValLattice.val_bot])

def fn97 (s : K) (x y : L.S) : ℝ := val (L.ev s x ⊓ L.ev s y) - val (x ⊓ y)

theorem zero_le46 (s : K) (x y : L.S) : 0 ≤ L.fn97 s x y := by
  rw [fn97, ← L.eq66 s, sub_nonneg]
  exact ModularVal.le79 ((L.ev s).mono.map_inf_le x y)

variable {L} in
theorem ne_and_ne2 {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) : L.dg (x ⊔ y) ≠ ∞ ∧ L.dg (x ⊓ y) ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (L.botEq3.sub x y))

variable {L} in
theorem sum_mem_le_toReal {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) (T : Finset K) : ∑ s ∈ T, L.fn97 s x y ≤
    (L.dg x).toReal + (L.dg y).toReal - (L.dg (x ⊔ y)).toReal - (L.dg (x ⊓ y)).toReal := by
  obtain ⟨h₁, h₂⟩ := ne_and_ne2 hx hy
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (L.drop x y T)
  simp only [← fn97.eq_1] at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => L.zero_le46 s x y, ENNReal.toReal_add hx hy,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h₁, h₂⟩) ENNReal.ofReal_ne_top, ENNReal.toReal_add h₁ h₂,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun s _ => L.zero_le46 s x y)] at h
  linarith

section Sec39
variable {L} {ξ : RFiltration L.S} {R : ℝ}

theorem step_ne2 (h : L.integralStepTheorem ξ ≠ ∞) : ∀ᵐ a, L.dg (ξ.step a) ≠ ∞ :=
  (ae_lt_top (L.botEq3.measurable_eq_gt_step2 ξ) h).mono fun _ h => h.ne

theorem integrable_eq_gt_step_toReal (h : L.integralStepTheorem ξ ≠ ∞) : Integrable fun a => (L.dg (ξ.step a)).toReal :=
  integrable_toReal_of_lintegral_ne_top (L.botEq3.measurable_eq_gt_step2 ξ).aemeasurable h

private theorem support_eq_gt_step (hξ : StepSubEq ξ R) :
    (Function.support fun a => (L.dg (ξ.step a)).toReal) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp only [hξ.aux479 h, L.botEq3.top, ENNReal.toReal_zero]
  · simp only [hξ.2 a h, L.botEq3.bot, ENNReal.toReal_zero]

theorem integral_sub_step_toReal (hξ : StepSubEq ξ R) (h : L.integralStepTheorem ξ ≠ ∞) :
    ∫ a in -R..R, (L.dg (ξ.step a)).toReal = (L.integralStepTheorem ξ).toReal := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset (support_eq_gt_step hξ),
    integral_toReal (L.botEq3.measurable_eq_gt_step2 ξ).aemeasurable ((step_ne2 h).mono fun _ h => h.lt_top), integralStepTheorem]

theorem integralStep_ne (hξ : StepSubEq ξ R) (fin : ∀ a, L.dg (ξ.step a) ≠ ∞)
    (int : IntervalIntegrable (fun a => (L.dg (ξ.step a)).toReal) volume (-R) R) : L.integralStepTheorem ξ ≠ ∞ := by
  have h := (integrableOn_iff_integrable_of_support_subset (support_eq_gt_step hξ)).1 int.1
  have e := ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
  simp only [ENNReal.ofReal_toReal (fin _)] at e
  rw [integralStepTheorem, ← e]
  exact ENNReal.ofReal_ne_top

theorem integralStep_aux_le_integralStep (A : ℝ≥0) (ξ : RFiltration L.S) : L.integralStepTheorem (ξ.aux11 A) ≤ L.integralStepTheorem ξ := by
  refine lintegral_mono fun a => ?_
  rw [aux_step_eq_le]
  split_ifs
  exacts [L.botEq3.top.le.trans zero_le, le_rfl, L.botEq3.bot.le.trans zero_le]

end Sec39

variable {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) {π R : ℝ}

def fn225 (x : L.S) : ℝ := 𝔼 i, inner_ (z i) (indic (L.ev (ν i) x))

def eqBotSub (x : L.S) : EReal := if L.dg x = ∞ then ⊥ else (L.fn225 ν z x - ϑ * (L.dg x).toReal : ℝ)

variable {z}

theorem botEq2 (hR : 0 ≤ R) (hz : ∀ i, StepSubEq (z i) R) : BotEqZeroAbs_leLe R (L.fn225 ν z) where
  bot := by simp only [fn225, L.bot_eq_bot2, ((hz _).inner_Inner_ hR).bot, Finset.expect_const_zero]
  abs_le {V W} h := by
    rw [fn225, fn225, ← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)
    simpa only [L.eq66] using ((hz i).inner_Inner_ hR).abs_le ((L.ev (ν i)).mono h)

private theorem inner__indic_add_inner_ {y : M.F} (hR : 0 ≤ R) (hy : StepSubEq y R) (s : K) (x x' : L.S) :
    inner_ y (indic (L.ev s x)) + inner_ y (indic (L.ev s x')) ≤
      inner_ y (indic (L.ev s (x ⊔ x'))) + inner_ y (indic (L.ev s (x ⊓ x'))) + 2 * R * L.fn97 s x x' := by
  have h₁ := inner__indic_add_inner__indic_le_inner_ y (L.ev s x) (L.ev s x')
  simp only [inner__eq_inner_ _ y] at h₁
  have h₂ := (abs_le.1 ((hy.inner_Inner_ hR).abs_le ((L.ev s).mono.le_map_sup x x'))).1
  have h₃ := (abs_le.1 ((hy.inner_Inner_ hR).abs_le ((L.ev s).mono.map_inf_le x x'))).2
  have e : val (L.ev s (x ⊔ x')) - val (L.ev s x ⊔ L.ev s x') = L.fn97 s x x' := by
    have m₁ := ModularVal.modular x x'
    have m₂ := ModularVal.modular (L.ev s x) (L.ev s x')
    rw [L.eq66, L.eq66] at m₂
    rw [fn97, L.eq66]
    linarith
  rw [e] at h₂
  rw [L.eq66, ← fn97] at h₃
  linarith

variable {ν ϑ}

omit [Nonempty ι] in
theorem eqBot_eq_sub_mul {x : L.S} (h : L.dg x ≠ ∞) :
    L.eqBotSub ν ϑ z x = (L.fn225 ν z x - ϑ * (L.dg x).toReal : ℝ) := ite_eq_right h

omit [Nonempty ι] in
theorem eqBot_top_eq_top : L.eqBotSub ν ϑ z ⊤ = L.fn225 ν z ⊤ := by
  rw [L.eqBot_eq_sub_mul (by simp [L.botEq3.top]), L.botEq3.top, ENNReal.toReal_zero, mul_zero, sub_zero]

omit [Nonempty ι] in
private theorem eqBot_le_sub_mul (h6 : 0 ≤ ϑ) (N : ℕ) (x : L.S) :
    L.eqBotSub ν ϑ z x ≤ (L.fn225 ν z x - ϑ * (iInfAddOfReal L.dg N x).toReal : ℝ) := by
  rcases eq_or_ne (L.dg x) ∞ with h | h
  · rw [eqBotSub, ite_eq_left h]; exact bot_le
  · rw [L.eqBot_eq_sub_mul h, EReal.coe_le_coe_iff]
    gcongr
    exact iInf_le2 _ N x

omit [Nonempty ι] in
theorem eqBot_le (h6 : 0 ≤ ϑ) (x : L.S) : L.eqBotSub ν ϑ z x ≤ L.fn225 ν z x :=
  (L.eqBot_le_sub_mul h6 0 x).trans (EReal.coe_le_coe_iff.2 (sub_le_self _ (mul_nonneg h6 ENNReal.toReal_nonneg)))

private theorem eqBot_add_eqBot_le (hν : Pred16 ν π) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (hz : ∀ i, StepSubEq (z i) R)
    (x y : L.S) : L.eqBotSub ν ϑ z x + L.eqBotSub ν ϑ z y ≤ L.eqBotSub ν ϑ z (x ⊔ y) + L.eqBotSub ν ϑ z (x ⊓ y) := by
  rcases eq_or_ne (L.dg x) ∞ with hx | hx
  · rw [eqBotSub, ite_eq_left hx, EReal.bot_add]; exact bot_le
  rcases eq_or_ne (L.dg y) ∞ with hy | hy
  · rw [add_comm, eqBotSub, ite_eq_left hy, EReal.bot_add]; exact bot_le
  obtain ⟨h₁, h₂⟩ := ne_and_ne2 hx hy
  rw [L.eqBot_eq_sub_mul hx, L.eqBot_eq_sub_mul hy, L.eqBot_eq_sub_mul h₁, L.eqBot_eq_sub_mul h₂, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  have h8 : L.fn225 ν z x + L.fn225 ν z y ≤
      L.fn225 ν z (x ⊔ y) + L.fn225 ν z (x ⊓ y) + 2 * R * 𝔼 i, L.fn97 (ν i) x y := by
    simp only [fn225, Finset.mul_expect, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun i _ => L.inner__indic_add_inner_ hR (hz i) (ν i) x y
  have mean := hν.le_mul (fun s => L.zero_le46 s x y) (sum_mem_le_toReal hx hy)
  have h₃ := mul_le_mul_of_nonneg_left mean (by positivity : 0 ≤ 2 * R)
  have h₄ := mul_le_mul_of_nonneg_right hπ (by simpa only [Finset.sum_empty] using sum_mem_le_toReal hx hy ∅)
  linarith

private theorem upperSemicontinuous_distEq_eq (h6 : 0 < ϑ) (hR : 0 ≤ R) (hz : ∀ i, StepSubEq (z i) R) :
    @UpperSemicontinuous L.S _ (ModularVal.distEqSpread (L := L.S)).toUniformSpace.toTopologicalSpace _ (L.eqBotSub ν ϑ z) := by
  let := ModularVal.distEqSpread (L := L.S)
  intro x
  refine upperSemicontinuousAt_iff.2 fun c hc => ?_
  obtain ⟨r, hr, hrc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  obtain ⟨N, hN⟩ : ∃ N, L.fn225 ν z x - ϑ * (iInfAddOfReal L.dg N x).toReal < r := by
    by_contra! hN
    have field34 : L.dg x ≤ ENNReal.ofReal ((L.fn225 ν z x - r) / ϑ) := by
      rw [← L.botEq3.iSup_iInf_eq]
      refine iSup_le fun N => ?_
      rw [← ENNReal.ofReal_toReal (L.botEq3.iInf_ne N x)]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ h6).2 (by linarith [hN N]))
    have pos : 0 ≤ (L.fn225 ν z x - r) / ϑ := div_nonneg (by
      linarith [hN 0, mul_nonneg h6.le (ENNReal.toReal_nonneg (a := iInfAddOfReal L.dg 0 x))]) h6.le
    rw [L.eqBot_eq_sub_mul (ne_top_of_le_ne_top ENNReal.ofReal_ne_top field34), EReal.coe_lt_coe_iff] at hr
    have := (le_div_iff₀ h6).1 (ENNReal.toReal_le_of_le_ofReal pos field34)
    linarith
  have c₁ : Continuous (L.fn225 ν z) :=
    (LipschitzWith.of_dist_le' (K := R) fun x y => (L.botEq2 ν hR hz).abs_sub_abs_le_mul_spread x y).continuous
  have c₂ : Continuous fun x => (iInfAddOfReal L.dg N x).toReal :=
    (LipschitzWith.of_le_add_mul' N fun x y => sub_le_iff_le_add'.1 ((L.botEq3.botEq_eq_gt_iInf N).subLe x y)).continuous
  filter_upwards [(c₁.sub (c₂.const_mul ϑ)).continuousAt.eventually_lt_const hN] with y hy
  exact ((L.eqBot_le_sub_mul h6.le N y).trans_lt (EReal.coe_lt_coe_iff.2 hy)).trans hrc

private theorem sum_mem_eReal_mul {κ : Type*} (s : Finset κ) (w : κ → ℝ≥0) {d : κ → EReal} {g : κ → ℝ}
    (h : ∀ i, d i ≤ g i) : ∑ i ∈ s, ((w i : ℝ) : EReal) * d i ≤ (∑ i ∈ s, w i * g i : ℝ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, EReal.coe_add, EReal.coe_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h i) (EReal.coe_nonneg.2 (w i).coe_nonneg)) ih

theorem stepSub_and_ne_imp (hν : Pred16 ν π) (h6 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (hz : ∀ i, StepSubEq (z i) R) :
    ∃ h : RFiltration L.S, StepSubEq h R ∧
      (∀ x, L.dg x ≠ ∞ → L.fn225 ν z x - ϑ * (L.dg x).toReal ≤ inner_ (indic x) h) ∧ ∀ a, L.dg (h.step a) ≠ ∞ ∧
        L.fn225 ν z (h.step a) - ϑ * (L.dg (h.step a)).toReal = inner_ (indic (h.step a)) h := by
  have inner_Inner_ := L.botEq2 ν hR hz
  obtain ⟨h, hle, heq⟩ := leInner (L.eqBotSub ν ϑ z)
    (by rw [L.eqBot_eq_sub_mul (by simp [L.botEq3.bot])]; simp [inner_Inner_.bot, L.botEq3.bot])
    (by rw [L.eqBot_top_eq_top]; exact EReal.coe_ne_bot _)
    (fun x => ((L.eqBot_le h6.le x).trans_lt (EReal.coe_lt_top _)).ne)
    (L.eqBot_add_eqBot_le hν hR hπ hz) (L.upperSemicontinuous_distEq_eq h6 hR hz) (3 * R) fun n S w c x hS hx => by
      refine le_trans ?_ (EReal.coe_le_coe_iff.2 (inner_Inner_.bound hR L.totalOfEqOne hS w c x hx))
      rw [L.eqBot_top_eq_top, EReal.coe_sub, EReal.coe_mul]
      refine EReal.sub_le_sub ?_ le_rfl
      exact sum_mem_eReal_mul _ w fun i => L.eqBot_le h6.le (S i)
  have fin : ∀ a, L.dg (h.step a) ≠ ∞ := fun a hd => by
    have := heq a
    rw [eqBotSub, ite_eq_left hd] at this
    exact EReal.bot_ne_coe _ this
  refine ⟨h, inner_Inner_.stepSub2 ?_ fun a => ?_, fun x hx => ?_, fun a => ⟨fin a, ?_⟩⟩
  · simpa only [L.eqBot_top_eq_top, EReal.coe_le_coe_iff] using hle ⊤
  · simpa only [heq, EReal.coe_le_coe_iff] using L.eqBot_le (ν := ν) (z := z) h6.le (h.step a)
  · simpa only [L.eqBot_eq_sub_mul hx, EReal.coe_le_coe_iff] using hle x
  · simpa only [L.eqBot_eq_sub_mul (fin a), EReal.coe_eq_coe_iff] using heq a

end ValLatticeTotalOfEq

end CoreLib.ModP
