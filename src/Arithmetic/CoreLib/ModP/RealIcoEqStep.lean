module

public import Arithmetic.CoreLib.RFiltration.StepLeStepAdd
public import Arithmetic.CoreLib.RFiltration.IntegralUnivIci
public import Arithmetic.CoreLib.RFiltration.IffConstSubRFiltration

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.ModP.NSPred6
open MetricCone RFiltration
variable {L : Type*} [ValLattice L]

def oneZero (c : ℝ) : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac c + Measure.dirac (-c))

theorem oneZero_eq_indicator_one (c : ℝ) (s : Set ℝ) : oneZero c s = (s.indicator 1 c + s.indicator 1 (-c)) / 2 := by
  simp [oneZero, ENNReal.div_eq_inv_mul, mul_add]

instance (c : ℝ) : IsProbabilityMeasure (oneZero c) :=
  ⟨by rw [oneZero_eq_indicator_one, indicator_univ, Pi.one_apply, Pi.one_apply, one_add_one_eq_two,
    ENNReal.div_self (by simp) (by simp)]⟩

theorem oneZero_real_ici_eq (c a : ℝ) :
    (oneZero c).real (Ici a) = ((if a ≤ c then 1 else 0) + if a ≤ -c then 1 else 0) / 2 := by
  rw [Measure.real, oneZero_eq_indicator_one]
  by_cases h : a ≤ c <;> by_cases h' : a ≤ -c <;> simp [h, h', one_add_one_eq_two, ENNReal.div_self]

def fn230 (S : L) : RFiltration L := (indic S).aux30 (-(1 / 2))

theorem step_eq_le_sub (S : L) (a : ℝ) : (fn230 S).step a = if a ≤ -(1 / 2) then ⊤ else if a ≤ 1 / 2 then S else ⊥ := by
  rw [fn230, aux_step_eq_step_sub, indic_step_eq_le]
  congr 1
  · exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  · congr 1
    exact propext ⟨fun h => by linarith, fun h => by linarith⟩

theorem one_div2 (S : L) : Eq5 (fn230 S) (1 / 2) where
  low a ha := by rw [step_eq_le_sub, ite_eq_left ha]
  high a ha := by rw [step_eq_le_sub, ite_eq_right (by linarith), ite_eq_right ha.not_ge]

theorem inner__eq_inner__indic (z : RFiltration L) (S : L) : inner_ z (fn230 S) = inner_ z (indic S) - z.average / 2 := by
  rw [fn230, inner__aux_eq_inner__add_mul_average]; ring

theorem pred85 {S T U : L} (hS : val (U ⊓ S) = val U / 2) (hT : val (U ⊓ T) = val U / 2) :
    Pred37 (fn230 S) (fn230 T) U := by
  rw [Pred37, inner__eq_inner__indic, inner__eq_inner__indic, inner__indic_eq, inner__indic_eq, indic_average_eq, hS, hT]; ring

variable (hm : totalOf L = 1) {S T : L} (hS : val S = 1 / 2)
include hm hS

theorem average_eq_zero4 : (fn230 S).average = 0 := by rw [fn230, aux_average_eq_average, indic_average_eq, hm, hS]; ring

theorem inner__eq_sub_one (hT : val T = 1 / 2) : inner_ (fn230 S) (fn230 T) = val (S ⊓ T) - 1 / 4 := by
  rw [inner__eq_inner__indic, average_eq_zero4 hm hS, inner__eq_inner_, inner__eq_inner__indic, inner__indic_eq, indic_average_eq, hT, inf_comm]; ring

theorem nrm_eq_one_div : nrm (fn230 S) = 1 / 2 := by
  refine (sq_eq_sq₀ (zero_le_nrm _) (by norm_num)).1 ?_
  rw [← inner__eq_nrm_pow2, inner__eq_sub_one hm hS hS, inf_idem, hS]; norm_num

theorem opposite14 (hT : val T = 1 / 2) (h : S ⊓ T = ⊥) : Opposite (fn230 S) (fn230 T) :=
  eq_zero49 (by rw [nrm_eq_one_div hm hS, nrm_eq_one_div hm hT])
    (by rw [inner__eq_sub_one hm hS hT, h, ValLattice.val_bot, nrm_eq_one_div hm hS]; norm_num)

theorem lawOn_one_div_eq : (fn230 S).lawOn = oneZero (1 / 2) :=
  lawOn_eq _ fun a => by
    rw [oneZero_real_ici_eq, step_eq_le_sub]
    by_cases h : a ≤ -(1 / 2)
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by linarith), ← totalOf, hm]; norm_num
    · by_cases h' : a ≤ 1 / 2 <;> simp only [h, h', ite_true, ite_false, hS, ValLattice.val_bot] <;> norm_num

omit hm hS

theorem smul_lawOn_eq_oneZero {x : RFiltration L} {r : ℝ} (hx : x.lawOn = oneZero r) {c : ℝ≥0} (hc : c ≠ 0) :
    (c • x).lawOn = oneZero (c * r) :=
  lawOn_eq _ fun a => by
    have pos : (0 : ℝ) < c := by positivity
    simp only [smul_step_step hc, ← real_ici_eq_step, hx, oneZero_real_ici_eq, div_le_iff₀' pos, mul_neg]

theorem Eq5.box {x y : RFiltration L} {R R' : ℝ} (hx : Eq5 x R) (hy : Eq5 y R') : Eq5 (x ⊞₂ y) (R + R') where
  low a ha := top_unique <| by
    refine le_trans ?_ ((x ⊞₂ y).anti (ha.trans_eq (neg_add R R')))
    simpa [hx.low _ le_rfl, hy.low _ le_rfl] using step_le_step_add x y (-R) (-R')
  high a ha := bot_unique <| by
    refine (step_le_step3 (z := const (R + R')) (fun b c => ?_) a).trans (const_rFiltration_step_eq ha).le
    by_cases hb : R < b
    · simp [hx.high b hb]
    by_cases hc : R' < c
    · simp [hy.high c hc]
    rw [const_rFiltration_step_eq_top (by linarith)]
    exact le_top

theorem Eq5.pushforward {L' : Type*} [ValLattice L'] (f : L →o L') (fn94) (ht) {x : RFiltration L} {R : ℝ} (hx : Eq5 x R) :
    Eq5 (pushforward f fn94 ht x) R where
  low a ha := by rw [pushforward_step_eq_step, hx.low a ha, ht]
  high a ha := by rw [pushforward_step_eq_step, hx.high a ha, bot_eq_bot4 f fn94]

theorem real_ico_eq_step (x : RFiltration L) {a b : ℝ} (h : a ≤ b) : x.lawOn.real (Ico a b) = val (x.step a) - val (x.step b) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 h) measurableSet_Ici, real_ici_eq_step, real_ici_eq_step]
end CoreLib.ModP.NSPred6
