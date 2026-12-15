module

public import Arithmetic.CoreLib.ModP.RepEqGtSum
public import Arithmetic.CoreLib.HasDerivAtBddMeasurableBdd
import all Arithmetic.CoreLib.ModP.RepEqGtSum

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open ModP MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} [W.IsDense] (D : ImpGeZeroImpOmega W)
  {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, AdmissibleWt p (γ α))
  {E : σ → Omega → ZMod p} (hE : IsUniform fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : RFiltration.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.field118 (γ α) (E α)))
include rep

private theorem integral_mul_sum_sub (j : σ) {F : ℝ → ℝ} (hF : MeasurableBddExists F) : ∫ ω, X j ω * F (∑ i, X i ω - X j ω) ∂ν = 0 := by
  have isUniform := hE.aux2 (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.dependsOnRV_eq_gt_bigSum (fun i : {i // i ≠ j} => hγ i) isUniform
  have neImpImp := D.inner__field_eq_zero3 (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix
  exact D.integral_mul_eq_zero2 (hγ j) (hE.one_one j) isUniform.1 fix fix neImpImp neImpImp (rep j) (D.rep_eq_gt_sum rep j)
    (D.rep_eq_gt_sum rep j) (hF.field91.comp measurable_fst)
    (hF.integrable_eq_gt_mul2 (D.measurableInt (hγ j) (hE.one_one j) (rep j)).integrable7 (D.measurableInt_eq_gt_sum hγ hE rep j).field91)

private theorem integral_pow_mul_sum (hp : 3 ≤ p) (j : σ) {F : ℝ → ℝ} (hF : MeasurableBddExists F) :
    ∫ ω, X j ω ^ 2 * F (∑ i, X i ω - X j ω) ∂ν =
      nrm (D.field118 (γ j) (E j)) ^ 2 * ∫ ω, F (∑ i, X i ω - X j ω) ∂ν := by
  have others := (D.measurableInt_eq_gt_sum hγ hE rep j).field91
  exact RFiltration.Flat.integral_pow_mul_eq (rep j) (D.rep_eq_gt_sum rep j) (fun a => D.noneBig_eq_bigSum_eq_gt_some_step (fun i : {i // i ≠ j} => hγ i)
    (hE.aux2 (Equiv.optionSubtypeNe j).injective) a hp (hγ j)) hF.field91
    (hF.integrable_eq_gt_mul2 ((D.measurableInt (hγ j) (hE.one_one j) (rep j)).pow 2).integrable7 others) (hF.integrable7 others)

private theorem aux262 (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : HasDerivAtBddMeasurableBdd f f' L) :
    |∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν - (∑ j, nrm (D.field118 (γ j) (E j)) ^ 2) * ∫ ω, f' (∑ i, X i ω) ∂ν| ≤
      L * ∑ j, (∫ t, |t| ^ 3 ∂(D.field118 (γ j) (E j)).lawOn +
        nrm (D.field118 (γ j) (E j)) ^ 2 * ∫ t, |t| ∂(D.field118 (γ j) (E j)).lawOn) := by
  simp only [fun j => RFiltration.Flat.integral_lawOn_eq_integral2 (rep j) (F := fun t => |t| ^ 3) (by fun_prop),
    fun j => RFiltration.Flat.integral_lawOn_eq_integral2 (rep j) (F := fun t => |t|) (by fun_prop)]
  exact h.sum_le7 (fun α => D.measurableInt (hγ α) (hE.one_one α) (rep α)) (fun _ => sq_nonneg _)
    (fun j => integral_mul_sum_sub D hγ hE rep j h.bdd) fun j => integral_pow_mul_sum D hγ hE rep hp j h.measurableBdd
end Flat

private theorem aux385 {N q : ℕ} (hq : q = p ^ (2 * N)) : ∃ (E' : (Σ _ : σ, Fin q) → Omega → ZMod p)
    (_ : IsUniform fun ω j => E' j ω) (ν : Measure ((Σ _ : σ, Fin q) → ℝ)) (_ : IsFiniteMeasure ν)
    (Φ : RFiltration.Flat (W.M.Sub Unit) ν), (∀ j, Φ.Rep (fun ω => ω j) (D.field118 (γ j.1) (E' j))) ∧
      ∀ F : ℝ → ℝ, Measurable F → ∫ s, F s ∂(D.bigSumUnivEqGtOmit γ E).lawOn = ∫ ω, F (((p : ℝ) ^ N)⁻¹ * ∑ j, ω j) ∂ν := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = ((p : ℝ) ^ N)⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (by positivity)]
  obtain ⟨E', x2⟩ := zMod_isUniform_eq_gt p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.power2 (fun _ => q) (fun _ => hq ▸ pow_pos pos _) hE x2
  obtain ⟨ν, fin, Φ, rep⟩ := D.aux349 x2 id (fun j => γ j.1) fun j => hγ j.1
  have left : FinSystem.fn101 φ hφ (bigSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩)) = D.bigSumUnivEqGtOmit γ E := by
    rw [bigSum_eq_bigSum_eq_gt2]
    exact congrArg _ (funext fun α => (hx α ⟨γ α, hγ α⟩).1)
  have right : Φ.Rep (fun ω => ∑ α, ((p : ℝ) ^ N)⁻¹ * ∑ l, ω ⟨α, l⟩)
      (FinSystem.fn101 ψ hψ (bigSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))) := by
    rw [bigSum_eq_bigSum_eq_gt2]
    refine rep_eq_gt_sum_mem_bigSum _ fun α => ?_
    simp only [(hx α ⟨γ α, hγ α⟩).2, D.field_comp_sqrt_eq (hγ α) (x2.one_one _) hq, ← root]
    exact Φ.smul _ (rep_eq_gt_sum_mem_bigSum _ fun l => rep ⟨α, l⟩)
  refine ⟨E', x2, ν, fin, Φ, rep, fun F hF => ?_⟩
  rw [← left, lawOn_eq_lawOn7, ← lawOn_eq_lawOn7 ψ hψ, RFiltration.Flat.integral_lawOn_eq_integral2 right hF]
  simp only [← Finset.mul_sum, Fintype.sum_sigma]

private theorem aux352 (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : HasDerivAtBddMeasurableBdd f f' L) (N : ℕ) :
    |∫ s, s * f s ∂(D.bigSumUnivEqGtOmit γ E).lawOn - (∑ α, nrm (D.field118 (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.bigSumUnivEqGtOmit γ E).lawOn| ≤
      ((p : ℝ) ^ N)⁻¹ * (L * ∑ α, (∫ t, |t| ^ 3 ∂(D.field118 (γ α) (E α)).lawOn +
        nrm (D.field118 (γ α) (E α)) ^ 2 * ∫ t, |t| ∂(D.field118 (γ α) (E α)).lawOn)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * N) := ⟨_, rfl⟩
  obtain ⟨E', x2, ν, _, Φ, rep, law⟩ := aux385 D hγ hE hq
  obtain ⟨u, hu⟩ : ∃ u, u = ((p : ℝ) ^ N)⁻¹ := ⟨_, rfl⟩
  have h6 : 0 < u := by rw [hu]; positivity
  have h8 : u ^ 2 * q = 1 := by
    rw [hu, hq, inv_pow, ← pow_mul, Nat.cast_pow, mul_comm N 2]
    exact inv_mul_cancel₀ (by positivity)
  have field133 : ∀ j : Σ _ : σ, Fin q, (D.field118 (γ j.1) (E' j)).lawOn = (D.field118 (γ j.1) (E j.1)).lawOn := fun j =>
    D.field_lawOn_eq_field hγ j.1 (x2.one_one j) (hE.one_one j.1)
  have aux10 : ∀ g : σ → ℝ, ∑ j : Σ _ : σ, Fin q, g j.1 = q * ∑ α, g α := fun g => by
    simp [Fintype.sum_sigma, Finset.mul_sum]
  have main := aux262 D (fun j => hγ j.1) x2 rep hp (h.rescaleBy u)
  simp only [RFiltration.nrm_pow_eq_integral, field133] at main
  rw [aux10 fun α => ∫ a, a ^ 2 ∂(D.field118 (γ α) (E α)).lawOn, aux10 fun α => ∫ t, |t| ^ 3 ∂(D.field118 (γ α) (E α)).lawOn +
    (∫ a, a ^ 2 ∂(D.field118 (γ α) (E α)).lawOn) * ∫ t, |t| ∂(D.field118 (γ α) (E α)).lawOn, integral_const_mul] at main
  rw [law (fun s => s * f s) (measurable_id'.mul h.bdd.field91), law _ h.measurableBdd.field91, ← hu]
  simp only [RFiltration.nrm_pow_eq_integral, mul_assoc u, integral_const_mul]
  have rescaleByOneDiv := mul_le_mul_of_nonneg_left main h6.le
  rw [← abs_of_pos h6, ← abs_mul, abs_of_pos h6] at rescaleByOneDiv
  convert rescaleByOneDiv using 1
  · congr 1
    linear_combination ((∑ α, ∫ a, a ^ 2 ∂(D.field118 (γ α) (E α)).lawOn) * ∫ ω, f' (u * ∑ j, ω j) ∂ν) * h8
  · linear_combination -(u * L * ∑ α, (∫ t, |t| ^ 3 ∂(D.field118 (γ α) (E α)).lawOn +
      (∫ a, a ^ 2 ∂(D.field118 (γ α) (E α)).lawOn) * ∫ t, |t| ∂(D.field118 (γ α) (E α)).lawOn)) * h8

theorem integral_mul_bigSum_lawOn (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : HasDerivAtBddMeasurableBdd f f' L) :
    ∫ s, s * f s ∂(D.bigSumUnivEqGtOmit γ E).lawOn = (∑ α, nrm (D.field118 (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.bigSumUnivEqGtOmit γ E).lawOn := by
  have small : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (by omega))).inv_tendsto_atTop
  have le := ge_of_tendsto' (small.mul_const _) (aux352 D hγ hE hp h)
  rwa [zero_mul, abs_nonpos_iff, sub_eq_zero] at le

end CoreLib.JetTheory
