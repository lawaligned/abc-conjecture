module

public import Arithmetic.CoreLib.RFiltration.PushforwardSmulEqSmul
import Arithmetic.CoreLib.NSBotEqZero.InnerIndicBotEq
import Arithmetic.CoreLib.NSBotEqZero.LowerSemicontinuousRFiltrationImpGe
import Arithmetic.CoreLib.Convexity.ProjMem
import Arithmetic.CoreLib.GeodPtEqDivZeroEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace RFiltration
variable {L : Type*} [ValLattice L]
open MetricCone
def LeInner_ (deg : L → EReal) (h : RFiltration L) : Prop :=
  (∀ S, deg S ≤ (inner_ (indic S) h : ℝ)) ∧ ∀ a, deg (h.step a) = (inner_ (indic (h.step a)) h : ℝ)
structure BotDegBot (deg : L → EReal) : Prop where
  bot : deg ⊥ = 0
  top : deg ⊤ ≠ ⊥
  ne_top : ∀ a, deg a ≠ ⊤
  sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)
  field152 : @UpperSemicontinuous L _ (ModularVal.distEqSpread (L := L)).toUniformSpace.toTopologicalSpace _ deg
private theorem BotDegBot.mem_iff_ne_bot {deg : L → EReal} (hd : BotDegBot deg) : ∃ P : Sublattice L, (∀ S, S ∈ P ↔ deg S ≠ ⊥) ∧
    ∀ a ∈ P, ∀ b ∈ P, (deg a).toReal + (deg b).toReal ≤ (deg (a ⊔ b)).toReal + (deg (a ⊓ b)).toReal := by
  have fin : ∀ a b, deg a ≠ ⊥ → deg b ≠ ⊥ → deg (a ⊔ b) ≠ ⊥ ∧ deg (a ⊓ b) ≠ ⊥ := fun a b ha hb =>
    EReal.add_ne_bot_iff.1 (ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.2 ⟨ha, hb⟩) (hd.sup a b))
  refine ⟨⟨{S | deg S ≠ ⊥}, fun a ha b hb => (fin a b ha hb).1, fun a ha b hb => (fin a b ha hb).2⟩,
    fun _ => .rfl, fun a ha b hb => ?_⟩
  have := hd.sup a b
  rw [← EReal.coe_toReal (hd.ne_top a) ha, ← EReal.coe_toReal (hd.ne_top b) hb,
    ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).1, ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).2] at this
  exact_mod_cast this
private theorem BotDegBot.le93 {deg : L → EReal} (hd : BotDegBot deg) {T : L} {c : ℝ}
    (h : ∀ ε > 0, ∃ S, ModularVal.spread S T < ε ∧ ((c - ε : ℝ) : EReal) < deg S) : (c : EReal) ≤ deg T := by
  let _ := ModularVal.distEqSpread (L := L)
  by_contra! lt
  obtain ⟨c', h₁, h₂⟩ := EReal.lt_iff_exists_real_btwn.1 lt
  obtain ⟨δ, hδ, imp2⟩ := Metric.eventually_nhds_iff.1 (hd.field152 T c' h₁)
  obtain ⟨S, h₃, h₄⟩ := h (min δ (c - c')) (lt_min hδ (sub_pos.2 (EReal.coe_lt_coe_iff.1 h₂)))
  have := EReal.coe_lt_coe_iff.1 (h₄.trans (imp2 (h₃.trans_le (min_le_left _ _))))
  linarith [min_le_right δ (c - c')]
theorem BotDegBot.leInner {deg : L → EReal} (hd : BotDegBot deg) (B : ℝ) (hB : ∀ x : RFiltration L, (Set.range x.step).Finite →
    (∀ a, deg (x.step a) ≠ ⊥) → integralIoiZeroStepAdd (fun S => (deg S).toReal) x ≤ B * nrm x) :
    ∃ h : RFiltration L, LeInner_ deg h ∧ nrm h ≤ |B| := by
  obtain ⟨P, mem, sup⟩ := hd.mem_iff_ne_bot
  have coe : ∀ S ∈ P, ((deg S).toReal : EReal) = deg S := fun S hS => EReal.coe_toReal (hd.ne_top S) ((mem S).1 hS)
  have hB' : ∀ x : RFiltration L, (Set.range x.step).Finite → (∀ a, x.step a ∈ P) →
      integralIoiZeroStepAdd (fun S => (deg S).toReal) x ≤ B * nrm x := fun x hx hx' => hB x hx fun a => (mem _).1 (hx' a)
  have bot : ⊥ ∈ P := (mem _).2 (by simp [hd.bot])
  have top : ⊤ ∈ P := (mem _).2 hd.top
  have h0 : (deg ⊥).toReal = 0 := by simp [hd.bot]
  have real : NSBotEqZero.Bot_memBotMem P fun S => (deg S).toReal := by
    refine ⟨bot, top, h0, sup, fun T c imp2 => ?_, |B| * √(totalOf L), fun S hS => ?_⟩
    · have le : (c : EReal) ≤ deg T := hd.le93 fun ε hε =>
        let ⟨S, hS, h₁, h₂⟩ := imp2 ε hε
        ⟨S, h₁, (EReal.coe_lt_coe_iff.2 h₂).trans_eq (coe S hS)⟩
      have hT : T ∈ P := (mem T).2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) le)
      exact ⟨hT, EReal.coe_le_coe_iff.1 (le.trans_eq (coe T hT).symm)⟩
    · exact (NSBotEqZero.le_mul_sqrt h0 bot top hB' hS).trans (mul_le_mul (le_abs_self B)
        (Real.sqrt_le_sqrt (le_totalOf2 S)) (Real.sqrt_nonneg _) (abs_nonneg B))
  obtain ⟨h, le, eq, norm⟩ := real.and16 hB'
  refine ⟨h, ⟨fun S => ?_, fun a => by rw [← (eq a).2, coe _ (eq a).1]⟩, norm⟩
  rcases eq_or_ne (deg S) ⊥ with e | e
  · rw [e]; exact bot_le
  · exact (coe S ((mem S).2 e)).ge.trans (EReal.coe_le_coe_iff.2 (le S ((mem S).2 e)))
private theorem sum_mem_eReal_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = (∑ i ∈ s, f i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, EReal.coe_add]
theorem leInner (deg : L → EReal) (h0 : deg ⊥ = 0) (h1 : deg ⊤ ≠ ⊥) (hT : ∀ a, deg a ≠ ⊤)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    (field152 : @UpperSemicontinuous L _ (ModularVal.distEqSpread (L := L)).toUniformSpace.toTopologicalSpace _ deg)
    (B : ℝ) (hB : ∀ (n : ℕ) (S : Fin n → L) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : RFiltration L), Antitone S →
      (∀ z, inner_ z x = ∑ i, w i * inner_ z (indic (S i)) - c * z.average) →
      ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ ≤ (B * nrm x : ℝ)) :
    ∃ h : RFiltration L, LeInner_ deg h := by
  refine (BotDegBot.leInner ⟨h0, h1, hT, sup, field152⟩ B fun x fin hx => ?_).imp fun _ => And.left
  obtain ⟨n, β, hβ, top, chain⟩ := strictMono_and_step_zero_eq_top_and fin
  let w : Fin (n + 1) → ℝ≥0 := Fin.cons (β 0).toNNReal fun i => (β i.succ - β i.castSucc).toNNReal
  have sum : ∀ f : L → ℝ, f ⊥ = 0 →
      integralIoiZeroStepAdd f x = ∑ i, w i * f (x.step (β i)) - (-β 0).toNNReal * f ⊤ := fun f hf => by
    rw [NSBotEqZero.integralIoi_eq_zero_mul hβ top chain fin hf, Fin.sum_univ_succ, top]
    simp only [w, Fin.cons_zero, Fin.cons_succ, Real.coe_toNNReal',
      fun i : Fin n => max_eq_left (sub_nonneg.2 (hβ i.castSucc_lt_succ).le)]
    linear_combination -f ⊤ * max_zero_sub_max_neg_zero_eq_self (β 0)
  have key := hB (n + 1) (fun i => x.step (β i)) w (-β 0).toNNReal x (x.anti.comp_monotone hβ.monotone) fun z => by
    rw [inner__eq_inner_, inner__eq_integralIoi_eq_gt_inner__indic, sum _ (NSBotEqZero.inner__indic_bot_eq z), inner__indic_top_eq_average]
    simp only [inner__eq_inner_ z]
  rw [sum _ (by simp [h0]), ← EReal.coe_le_coe_iff]
  refine le_of_eq_of_le ?_ key
  rw [EReal.coe_sub, ← sum_mem_eReal_eq, EReal.coe_mul, EReal.coe_toReal (hT _) h1]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => by rw [EReal.coe_mul, EReal.coe_toReal (hT _) (hx _)])
def sub5 (deg : L → EReal) (h x : RFiltration L) : ℝ≥0∞ :=
  ∫⁻ a, (((inner_ (indic (x.step a)) h : ℝ) : EReal) - deg (x.step a)).toENNReal
variable {deg f3 : L → EReal} {h h' : RFiltration L}
theorem LeInner_.average_eq2 (H : LeInner_ deg h)
    (field152 : @UpperSemicontinuous L _ (ModularVal.distEqSpread (L := L)).toUniformSpace.toTopologicalSpace _ deg) :
    deg ⊤ = (h.average : ℝ) := by
  let _ := ModularVal.distEqSpread (L := L)
  refine le_antisymm (inner__indic_top_eq_average h ▸ H.1 ⊤) (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
  have d1 : Tendsto (fun n : ℕ => ModularVal.spread (h.step (-n)) ⊤) atTop (𝓝 0) := by
    simpa only [ModularVal.spread_eq_sub le_top, totalOf, sub_self] using (tendsto_eq_gt_step_sub_atTop_totalOf h).const_sub (totalOf L)
  have lim : Tendsto (fun n : ℕ => inner_ (indic (h.step (-n))) h) atTop (𝓝 h.average) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => inner__indic_top_eq_average h ▸ aux478 (h.step (-n)) ⊤ h) ?_)
    simpa using d1.sqrt.const_mul (nrm h)
  refine le_of_tendsto ((continuous_coe_real_ereal.tendsto _).comp lim) ?_
  filter_upwards [(tendsto_iff_dist_tendsto_zero.2 d1).eventually (field152 ⊤ c hc)] with n hn
  exact (H.2 _).ge.trans hn.le
private theorem eReal_sub_toENNReal_le {e : ℝ} {g : EReal} {r : ℝ} (hr : 0 ≤ r) :
    ((e : EReal) - g).toENNReal ≤ ENNReal.ofReal r ↔ ((e - r : ℝ) : EReal) ≤ g := by
  induction g with
  | bot => simp [-EReal.coe_sub]
  | top => simp
  | coe g => rw [← EReal.coe_sub, EReal.real_coe_toENNReal, ENNReal.ofReal_le_ofReal_iff hr, EReal.coe_le_coe_iff,
      sub_le_comm]
private theorem LeInner_.botEq_eq_gt_inner_ (hd : BotDegBot deg) (H : LeInner_ deg h) :
    NSBotEqZero.BotEqZero2 fun S => (((inner_ (indic S) h : ℝ) : EReal) - deg S).toENNReal := by
  refine ⟨by simp [NSBotEqZero.inner__indic_bot_eq, hd.bot], by simp [H.average_eq2 hd.field152, inner__indic_top_eq_average], ?_⟩
  let _ := ModularVal.distEqSpread (L := L)
  have cont : Continuous fun S : L => inner_ (indic S) h := continuous_iff_continuousAt.2 fun T => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun S => aux478 S T h) ?_)
    have lim : Tendsto (fun S => ModularVal.spread S T) (𝓝 T) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
    simpa using lim.sqrt.const_mul (nrm h)
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => ?_
  induction c with
  | top => simp
  | coe r =>
    convert (upperSemicontinuous_iff_IsClosed_hypograph.1 hd.field152).preimage
      (continuous_id.prodMk (continuous_coe_real_ereal.comp (cont.sub (continuous_const (y := (r : ℝ)))))) using 1
    ext S
    simpa using eReal_sub_toENNReal_le r.coe_nonneg
theorem LeInner_.lowerSemicontinuous_sub_deg (hd : BotDegBot deg) (H : LeInner_ deg h) : LowerSemicontinuous (sub5 deg h) :=
  (H.botEq_eq_gt_inner_ hd).lowerSemicontinuous_rFiltration_imp_ge
theorem LeInner_.range_step_finite_and2 (hd : BotDegBot deg) (H : LeInner_ deg h) (x : RFiltration L) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : RFiltration L, (Set.range y.step).Finite ∧ (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < ε ∧ sub5 deg h y ≤ sub5 deg h x := (H.botEq_eq_gt_inner_ hd).range_step_finite_and_step x hε
end RFiltration

end CoreLib
