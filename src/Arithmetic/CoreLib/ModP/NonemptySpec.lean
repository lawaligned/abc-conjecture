module

public import Arithmetic.CoreLib.ModP.ContinuousWithinAtEqGtIci
public import Arithmetic.CoreLib.ModP.ToLpEqIntegralMul

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSEq20
open MetricCone Convexity VecImpCovec NSAnd5
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} K} {a : SysAction (GLfin p) M}

def aux29 (p : ℕ) (t x : ℝ) : ℝ := if x ≤ t then p else 1
theorem and_aux {n : Measure ℝ} [IsFiniteMeasure n] (t : ℝ) : And2 n (aux29 p t) := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  refine .and3 (Measurable.ite measurableSet_Iic measurable_const measurable_const) p (.of_forall fun x => ?_)
  unfold aux29
  split_ifs <;> constructor <;> linarith

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
structure Spec (X : VecImpCovec a) (lo : ℝ) where
  n : Measure ℝ
  [fin : IsFiniteMeasure n]
  supp : ∀ᵐ x ∂n, x ∈ Icc lo (p * lo)
  J : Integral a n
  base : ∀ {φ}, And2 n φ → ZeroAndZero (J.I φ) X
  field124 : (J.I fun _ => 1).NrmStarOne
  lower : ∀ t ≤ p * lo, Le (t.toNNReal • X) (J.I (aux29 p t))
  upper : ∀ t, lo ≤ t → Le (J.I (aux29 p t)) ((p * t).toNNReal • X)

theorem ExistsImpEq.nonempty_spec [IsAlgClosed K] (hM : M.totalOf = 1) {X P₀ : VecImpCovec a} {lo : ℝ} {D : Set ℝ}
    (R₀ : ExistsImpEq X P₀ lo D) (hD : Dense D) (hP : P₀.NrmStarOne) : Nonempty (Spec X lo) := by
  obtain ⟨R, hR⟩ := R₀.continuousWithinAt_eq_gt_ici hD
  let G : StieltjesFunction ℝ :=
    ⟨fun t => eq63 (R.E t) (R.E t), fun s t h => R.le169 trivial trivial h, hR⟩
  have hG : ∀ t, G t = eq63 (R.E t) (R.E t) := fun _ => rfl
  have htop : ∀ t, p * lo ≤ t → G t = eq63 P₀ P₀ := fun t h => eq377 (R.top t trivial h) (R.top t trivial h)
  have hb : Tendsto G atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot lo).mono fun t h => (R.bot t trivial h).symm)
  have ht : Tendsto G atTop (𝓝 (eq63 P₀ P₀)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (p * lo)).mono fun t h => (htop t h).symm)
  have := G.isFiniteMeasure hb ht
  have hsupp : ∀ᵐ x ∂G.measure, x ∈ Icc lo (p * lo) := by
    obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto lo
    have h₁ : ∀ᵐ x ∂G.measure, ∀ k, x ∉ Iic (u k) := ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1 (by
      rw [G.measure_Iic hb, hG, R.bot _ trivial (hu k)]; simp)
    have h₂ : ∀ᵐ x ∂G.measure, x ∉ Ioi (p * lo) := measure_eq_zero_iff_ae_notMem.1 (by
      rw [G.measure_Ioi ht, htop _ le_rfl]; simp)
    filter_upwards [h₁, h₂] with x h₁ h₂
    exact ⟨le_of_tendsto' hlim fun k => (not_le.1 (h₁ k)).le, not_lt.1 h₂⟩
  obtain ⟨J, tendstoAtTop, x2⟩ := of_exists_integral (n := G.measure) R.E (fun s t => R.compat s trivial t trivial)
    (fun s t => R.mono s trivial t trivial) fun s t h => by
      rw [R.neImpImp s trivial t trivial h, Measure.real, G.measure_Iic hb, sub_zero, hG,
        ENNReal.toReal_ofReal (zero_le59 _)]
  have a₁ : And2 G.measure fun _ => 1 := .const zero_le_one
  have aI : ∀ t, And2 G.measure ((Iic t).indicator 1) := fun t => a₁.indicator2 measurableSet_Iic
  have h₁ : Eqv (J.I fun _ => 1) P₀ := by
    refine eqv3 (J.eqv2 (aI (p * lo)) a₁ ?_) (eqv3 (tendstoAtTop _) (R.top _ trivial le_rfl))
    filter_upwards [hsupp] with x hx
    simp [hx.2]
  have hp : (1 : ℝ≥0) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hQ : ∀ t, Eqv (R.Q t) (J.I (aux29 p t)) := fun t => by
    have h₂ := J.aux402 a₁ ((aI t).smul ((p : ℝ≥0) - 1)) (and_aux (p := p) t) (.of_forall fun x => by
      by_cases hx : x ≤ t <;> simp [aux29, hx, NNReal.coe_sub hp])
    have h₃ := J.eqv_smul ((p : ℝ≥0) - 1) (aI t) ((aI t).smul _) (.of_forall fun _ => rfl)
    exact eqv7 (R.sum t trivial) (aux378 h₂ h₁ (eqv3 h₃ (eqv_smul (tendstoAtTop t) _)) (eqv10 _))
  exact ⟨{ n := G.measure
           supp := hsupp
           J := J
           base := fun hφ => x2 X (fun t => R.base t trivial) _ hφ
           field124 := hP.congr hM (eqv4 h₁)
           lower := fun t h => by simpa only [min_eq_left h] using (R.lower t trivial).congr (eqv10 _) (hQ t)
           upper := fun t h => (R.upper t trivial h).congr (hQ t) (eqv10 _) }⟩

end CoreLib.ModP.NSEq20
