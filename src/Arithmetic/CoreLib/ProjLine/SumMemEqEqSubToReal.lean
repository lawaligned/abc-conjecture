module

public import Arithmetic.CoreLib.ProjLine.InjInjectiveMem
public import Arithmetic.CoreLib.RFiltration.IntegralIoiPushforwardEqIntegralIoi

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity ModularVal
namespace ProjLine
namespace NSInjInjectiveMem
variable {K : Type} [Field K] [Infinite K] {Λ : Struct34 K} {M : FinSystem.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {x y : Pred36 Λ M} {ε δ : ℝ}

def sumMemEqEqSubToReal (x : Pred36 Λ M) : ℝ := ∑ v ∈ N, Pred36.eqEq3 v (z v) x - x.fn179.toReal

theorem eqEq_bot_pred_eq_zero (s : OnePoint K) (y : M.F) : Pred36.eqEq3 s y (⊥ : Pred36 Λ M) = 0 := by
  rw [← Pred36.bot_sub_unit_eq, Pred36.eqEq_eq_inner_, RFiltration.indic_bot_eq_zero, inner__zero_eq_zero4]
theorem eqEq_top_pred_eq_average (s : OnePoint K) (y : M.F) : Pred36.eqEq3 s y (⊤ : Pred36 Λ M) = y.average := by
  rw [← Pred36.top_sub_unit_eq, Pred36.eqEq_eq_inner_, RFiltration.inner__indic_top_eq_average]
theorem bot_pred_eq_zero : Pred36.fn179 (⊥ : Pred36 Λ M) = 0 := by rw [← Pred36.bot_sub_unit_eq, Pred36.eqZero2]
theorem top_pred_eq_zero : Pred36.fn179 (⊤ : Pred36 Λ M) = 0 := by rw [← Pred36.top_sub_unit_eq, Pred36.eqZero2]
theorem sumMem_bot_pred_eq : sumMemEqEqSubToReal N z (⊥ : Pred36 Λ M) = 0 := by simp [sumMemEqEqSubToReal, eqEq_bot_pred_eq_zero, bot_pred_eq_zero]
theorem sumMem_top_pred_eq : sumMemEqEqSubToReal N z (⊤ : Pred36 Λ M) = ∑ v ∈ N, (z v).average := by simp [sumMemEqEqSubToReal, eqEq_top_pred_eq_average, top_pred_eq_zero]

theorem gen_ne (f : ℕ) (𝔟 : SatIsSaturatedNamespace M) (h : 𝔟.BddAboveRangeEq) : (Pred36.gen Λ f 𝔟 h).fn179 ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Pred36.gen_le_ofReal_div f 𝔟 h)

theorem ne_and_ne2 (hx : x.fn179 ≠ ∞) (hy : y.fn179 ≠ ∞) : (x ⊔ y).fn179 ≠ ∞ ∧ (x ⊓ y).fn179 ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (Pred36.add_le_add12 x y))

theorem sumMem_le_sumMem_gen (f : ℕ) {𝔟 : SatIsSaturatedNamespace M} (h : 𝔟.BddAboveRangeEq) : sumMemSub Λ N z f 𝔟 ≤ sumMemEqEqSubToReal N z (Pred36.gen Λ f 𝔟 h) := by
  simp only [sumMemSub, sumMemEqEqSubToReal, Pred36.eqEq_gen_eq_eqEq]
  exact sub_le_sub_left (ENNReal.toReal_le_of_le_ofReal (div_nonneg 𝔟.zero_le60 (Λ.Q f).coe_nonneg)
    (Pred36.gen_le_ofReal_div f 𝔟 h)) _

theorem sum_mem_eqEq_le (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : Pred36 Λ M, spread x y ≤ δ → ∑ v ∈ N, Pred36.eqEq3 v (z v) x ≤ ∑ v ∈ N, Pred36.eqEq3 v (z v) y + ε := by
  have hC : 0 ≤ ∑ v ∈ N, nrm (z v) := Finset.sum_nonneg fun v _ => zero_le_nrm _
  refine ⟨(ε / (∑ v ∈ N, nrm (z v) + 1)) ^ 2, by positivity, fun x y h => ?_⟩
  have h₁ : ∑ v ∈ N, (Pred36.eqEq3 v (z v) x - Pred36.eqEq3 v (z v) y) ≤ ∑ v ∈ N, nrm (z v) * √(spread x y) :=
    Finset.sum_le_sum fun v _ => Pred36.eqEq_sub_eqEq_le3 v (z v) x y
  have h₂ : √(spread x y) ≤ ε / (∑ v ∈ N, nrm (z v) + 1) := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₁
  rw [le_div_iff₀ (by positivity)] at h₂
  nlinarith [Real.sqrt_nonneg (spread x y)]

theorem toReal_le_toReal_add_of_exists_gt (y : Pred36 Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : Pred36 Λ M, x.fn179 ≠ ∞ → spread x y ≤ δ → y.fn179.toReal ≤ x.fn179.toReal + ε := by
  by_contra! fn136
  choose x fin imp2 lt using fun n : ℕ => fn136 (1 / (n + 1)) Nat.one_div_pos_of_nat
  have le : y.fn179 ≤ ENNReal.ofReal (y.fn179.toReal - ε) :=
    Pred36.aux66 x y _ (squeeze_zero (fun _ => zero_le_spread2 _ _) imp2 tendsto_one_div_add_atTop_nhds_zero_nat)
      fun n => (ENNReal.le_ofReal_iff_toReal_le (fin n) (by linarith [lt n, ENNReal.toReal_nonneg (a := (x n).fn179)])).2
        (by linarith [lt n])
  have := ENNReal.toReal_le_of_le_ofReal (by linarith [lt 0, ENNReal.toReal_nonneg (a := (x 0).fn179)]) le
  linarith

theorem sumMem_le_sumMem_add (y : Pred36 Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : Pred36 Λ M, x.fn179 ≠ ∞ → spread x y ≤ δ → sumMemEqEqSubToReal N z x ≤ sumMemEqEqSubToReal N z y + ε := by
  obtain ⟨δ₁, h₁, con⟩ := sum_mem_eqEq_le (Λ := Λ) N z (half_pos hε)
  obtain ⟨δ₂, h₂, dg⟩ := toReal_le_toReal_add_of_exists_gt y (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun x hx h => ?_⟩
  have := con x y (h.trans (min_le_left _ _))
  have := dg x hx (h.trans (min_le_right _ _))
  simp only [sumMemEqEqSubToReal]
  linarith

theorem spread_gen_le_and_div_le_toReal (hx : x.fn179 ≠ ∞) (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ (𝔟 : SatIsSaturatedNamespace M) (h : 𝔟.BddAboveRangeEq),
    spread (Pred36.gen Λ f 𝔟 h) x ≤ ε ∧ 𝔟.fn179 / Λ.Q f ≤ x.fn179.toReal + ε := by
  obtain ⟨f₀, -, 𝔟, imp2, h6⟩ := x.aux85 hx hε 0
  refine eventually_atTop.2 ⟨f₀, Nat.le_induction
    ⟨𝔟, imp2.1, spread_eq_spread2 x _ ▸ (Pred36.spread_le_iff_spread _ _ ε).2 imp2.2, h6⟩ ?_⟩
  rintro f - ⟨𝔠, h, imp2, h6⟩
  refine ⟨𝔠.pull Λ, (𝔠.pull_eq3 Λ).2.1.2 h, by rwa [Pred36.gen_add_one_pull], h6.trans_eq' ?_⟩
  have hq : (Λ.q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Λ.q_pos.ne'
  rw [(𝔠.pull_eq3 Λ).2.2, add_one_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq]

theorem spread_gen_le_and (hx : x.fn179 ≠ ∞) (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ f in atTop, ∃ (𝔟 : SatIsSaturatedNamespace M) (h : 𝔟.BddAboveRangeEq),
    spread (Pred36.gen Λ f 𝔟 h) x ≤ δ ∧ sumMemEqEqSubToReal N z x ≤ sumMemSub Λ N z f 𝔟 + ε := by
  obtain ⟨δ₁, h₁, con⟩ := sum_mem_eqEq_le (Λ := Λ) N z (half_pos hε)
  filter_upwards [spread_gen_le_and_div_le_toReal hx (lt_min (lt_min hδ h₁) (half_pos hε))] with f ⟨𝔟, h, imp2, h6⟩
  refine ⟨𝔟, h, imp2.trans ((min_le_left _ _).trans (min_le_left _ _)), ?_⟩
  have := con x _ (spread_eq_spread2 x _ ▸ imp2.trans ((min_le_left _ _).trans (min_le_right _ _)))
  simp only [Pred36.eqEq_gen_eq_eqEq] at this
  simp only [sumMemEqEqSubToReal, sumMemSub]
  linarith [min_le_right (min δ δ₁) (ε / 2)]

section Bounded
variable {z} {R : ℝ} (hz : ∀ v, (z v).Eq5 R)
include hz

theorem sumMem_add_sumMem_le (hx : x.fn179 ≠ ∞) (hy : y.fn179 ≠ ∞) :
    sumMemEqEqSubToReal N z x + sumMemEqEqSubToReal N z y ≤ sumMemEqEqSubToReal N z (x ⊔ y) + sumMemEqEqSubToReal N z (x ⊓ y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨δ₁, h₁, sup⟩ := sumMem_le_sumMem_add N z (x ⊔ y) hε'
  obtain ⟨δ₂, h₂, inf⟩ := sumMem_le_sumMem_add N z (x ⊓ y) hε'
  have hδ := half_pos (lt_min h₁ h₂)
  obtain ⟨f, ⟨𝔟, h, imp2, low⟩, x2, h', distFrobIterInv, x3⟩ :=
    ((spread_gen_le_and N z hx hε' hδ).and (spread_gen_le_and N z hy hε' hδ)).exists
  have subLe := spread_add_spread_le_spread_add_spread (Pred36.gen Λ f 𝔟 h) x (Pred36.gen Λ f x2 h') y
  rw [← Pred36.gen_eq_gen, ← Pred36.gen_aux_eq_gen] at subLe
  have := sup _ (gen_ne f _ (h.fn251 h'))
    (by linarith [min_le_left δ₁ δ₂, zero_le_spread2 (Pred36.gen Λ f _ (h.aux41 h')) (x ⊓ y)])
  have := inf _ (gen_ne f _ (h.aux41 h'))
    (by linarith [min_le_right δ₁ δ₂, zero_le_spread2 (Pred36.gen Λ f _ (h.fn251 h')) (x ⊔ y)])
  linarith [sumMem_add_sumMem_le2 Λ (N := N) hz f h h', sumMem_le_sumMem_gen (Λ := Λ) N z f (h.fn251 h'),
    sumMem_le_sumMem_gen (Λ := Λ) N z f (h.aux41 h')]

theorem sumMem_le_sumMem_eq {M' : FinSystem.{0} K} (d : FinSystem.FintypeSubImp M M') (hx : x.fn179 ≠ ∞) :
    sumMemEqEqSubToReal N z x ≤ sumMemEqEqSubToReal N (fun v => d.unit2 (z v)) (Pred36.eq54 d x) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, field152⟩ := sumMem_le_sumMem_add N (fun v => d.unit2 (z v)) (Pred36.eq54 d x) (half_pos hε)
  obtain ⟨f, 𝔟, h, imp2, low⟩ := (spread_gen_le_and N z hx (half_pos hε) hδ).exists
  have subLe := spread_le_spread5 (Pred36.eq54 (Λ := Λ) d).monotone (Pred36.eq493 d) (Pred36.gen Λ f 𝔟 h) x
  rw [Pred36.gen_eq_gen_one2] at subLe
  linarith [field152 _ (gen_ne f _ _) (subLe.trans imp2), sumMem_le_sumMem_eq2 Λ (N := N) d hz f h,
    sumMem_le_sumMem_gen (Λ := Λ) N (fun v => d.unit2 (z v)) f (𝔟.bddAbove_and_eq_and d h).1]
end Bounded

theorem eqEq_indic_eq (s : OnePoint K) (y : M.F) (x : Pred36 Λ M) : DefEqEq.eqEq3 s y (RFiltration.indic x) = Pred36.eqEq3 s y x :=
  RFiltration.integralIoi_indic_eq (eqEq_bot_pred_eq_zero s y) x

theorem continuous_eqEq (s : OnePoint K) (x : Pred36 Λ M) : Continuous fun y : M.F => Pred36.eqEq3 s y x := by
  refine (LipschitzWith.of_le_add_mul' (nrm (RFiltration.indic x)) fun y y' => ?_).continuous
  have := DefEqEq.eqEq_sub_eqEq_le_dist_mul (RFiltration.indic x) s y y'
  rw [eqEq_indic_eq, eqEq_indic_eq] at this
  linarith

theorem tendsto_ge_zero_eq_gt_sumMem_eq (x : Pred36 Λ M) :
    Tendsto (fun A : ℝ≥0 => sumMemEqEqSubToReal N (fun v => (z v).aux11 A) x) atTop (𝓝 (sumMemEqEqSubToReal N z x)) :=
  (tendsto_finsetSum N fun v _ => ((continuous_eqEq v x).tendsto _).comp (z v).tendsto_eq_gt_aux_atTop).sub_const _

theorem sumMem_add_sumMem_le_sumMem_add_sumMem (hx : x.fn179 ≠ ∞) (hy : y.fn179 ≠ ∞) :
    sumMemEqEqSubToReal N z x + sumMemEqEqSubToReal N z y ≤ sumMemEqEqSubToReal N z (x ⊔ y) + sumMemEqEqSubToReal N z (x ⊓ y) :=
  le_of_tendsto_of_tendsto' ((tendsto_ge_zero_eq_gt_sumMem_eq N z x).add (tendsto_ge_zero_eq_gt_sumMem_eq N z y))
    ((tendsto_ge_zero_eq_gt_sumMem_eq N z _).add (tendsto_ge_zero_eq_gt_sumMem_eq N z _))
    fun A => sumMem_add_sumMem_le N (fun v => (z v).aux323 A) hx hy

theorem sumMem_le_sumMem_eq_gt_unit {M' : FinSystem.{0} K} (d : FinSystem.FintypeSubImp M M') (hx : x.fn179 ≠ ∞) :
    sumMemEqEqSubToReal N z x ≤ sumMemEqEqSubToReal N (fun v => d.unit2 (z v)) (Pred36.eq54 d x) := by
  refine le_of_tendsto_of_tendsto' (tendsto_ge_zero_eq_gt_sumMem_eq N z x) (tendsto_ge_zero_eq_gt_sumMem_eq N _ _) fun A => ?_
  simpa only [FinSystem.FintypeSubImp.unit2, RFiltration.pushforward_aux_eq_aux] using
    sumMem_le_sumMem_eq N (fun v => (z v).aux323 A) d hx

end NSInjInjectiveMem
end ProjLine
end CoreLib
