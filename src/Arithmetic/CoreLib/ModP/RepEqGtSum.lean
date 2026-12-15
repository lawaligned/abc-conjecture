module

public import Arithmetic.CoreLib.ModP.NoneBigEqBigSumEqGtSomeStep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} [W.IsDense] (D : ImpGeZeroImpOmega W)
namespace ImpGeZeroImpOmega
variable {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, AdmissibleWt p (γ α))
  {E : σ → Omega → ZMod p} (hE : IsUniform fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : RFiltration.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.field118 (γ α) (E α)))
include rep

omit [W.IsDense] [IsFiniteMeasure ν] hγ hE in
private theorem rep_eq_gt_sum (j : σ) :
    Φ.Rep (fun ω => ∑ i, X i ω - X j ω) (D.bigSumUnivEqGtOmit (fun i : {i // i ≠ j} => γ i) fun i => E i) := by
  have e : ∀ ω, ∑ i, X i ω - X j ω = ∑ i : {i // i ≠ j}, X i ω := fun ω => by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j, add_sub_cancel_left]
  simpa only [e, bigSumUnivEqGtOmit] using rep_eq_gt_sum_mem_bigSum (Φ := Φ) Finset.univ fun i : {i // i ≠ j} => rep i

private theorem measurableInt_eq_gt_sum (j : σ) : MeasurableIntIntegrable ν fun ω => ∑ i, X i ω - X j ω :=
  have sumFinMulTheoremZero := fun α => D.measurableInt (hγ α) (hE.one_one α) (rep α)
  (MeasurableIntIntegrable.aux16 _ fun α _ => sumFinMulTheoremZero α).aux36 (sumFinMulTheoremZero j)

private theorem eq51 (j : σ) (n : ℕ) : ∫ ω, X j ω * (∑ i, X i ω - X j ω) ^ n ∂ν = 0 := by
  have isUniform := hE.aux2 (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.dependsOnRV_eq_gt_bigSum (fun i : {i // i ≠ j} => hγ i) isUniform
  have neImpImp := D.inner__field_eq_zero3 (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix
  exact D.integral_mul_eq_zero2 (hγ j) (hE.one_one j) isUniform.1 fix fix neImpImp neImpImp (rep j) (D.rep_eq_gt_sum rep j)
    (D.rep_eq_gt_sum rep j) (F := fun q => q.1 ^ n) (by fun_prop)
    ((D.measurableInt (hγ j) (hE.one_one j) (rep j)).mul ((D.measurableInt_eq_gt_sum hγ hE rep j).pow n)).integrable7

private theorem sum_pow_sum_mul_pow (hp : 3 ≤ p) (j : σ) (n : ℕ) : ∫ ω, X j ω ^ 2 * (∑ i, X i ω - X j ω) ^ n ∂ν =
    nrm (D.field118 (γ j) (E j)) ^ 2 * ∫ ω, (∑ i, X i ω - X j ω) ^ n ∂ν := by
  have others := (D.measurableInt_eq_gt_sum hγ hE rep j).pow n
  exact RFiltration.Flat.integral_pow_mul_eq (rep j) (D.rep_eq_gt_sum rep j) (fun a => D.noneBig_eq_bigSum_eq_gt_some_step (fun i : {i // i ≠ j} => hγ i)
    (hE.aux2 (Equiv.optionSubtypeNe j).injective) a hp (hγ j)) (F := fun t => t ^ n) (by fun_prop)
    (((D.measurableInt (hγ j) (hE.one_one j) (rep j)).pow 2).mul others).integrable7 others.integrable7

private theorem integral_sum_pow_mul_add_le_mul (hp : 3 ≤ p) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν ≤ (2 * m + 1) * ((1 + δ) ^ (2 * m) *
      ((∑ j, nrm (D.field118 (γ j) (E j)) ^ 2) * ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂ν) +
        (1 + δ⁻¹) ^ (2 * m) * ∑ j, ∫ t, t ^ (2 * m + 2) ∂(D.field118 (γ j) (E j)).lawOn) := by
  simp only [fun j => RFiltration.Flat.integral_lawOn_eq_integral2 (rep j) (F := fun t => t ^ (2 * m + 2)) (by fun_prop)]
  exact integral_sum_pow_mul (fun α => D.measurableInt (hγ α) (hE.one_one α) (rep α)) (fun _ => sq_nonneg _) hδ m
    (D.eq51 hγ hE rep) fun j => D.sum_pow_sum_mul_pow hγ hE rep hp j _
end Flat

theorem integrable_eq_gt_pow_bigSum_lawOn (n : ℕ) : Integrable (fun t : ℝ => t ^ n) (D.bigSumUnivEqGtOmit γ E).lawOn := by
  obtain ⟨ν, _, Φ, rep⟩ := D.aux349 hE id γ hγ
  exact (RFiltration.Flat.integrable_eq_gt_lawOn (rep_eq_gt_sum_mem_bigSum _ rep) (by fun_prop)).2
    ((MeasurableIntIntegrable.aux16 _ fun α _ => D.measurableInt (hγ α) (hE.one_one α) (rep α)).pow n).integrable7

theorem sum_nrm_field_pow : ∑ α, nrm (D.field118 (γ α) (E α)) ^ 2 ≤ nrm (D.bigSumUnivEqGtOmit γ E) ^ 2 := by
  rw [← inner__eq_nrm_pow2 (D.bigSumUnivEqGtOmit γ E)]
  refine (Finset.sum_le_sum fun α _ => ?_).trans (sum_mem_inner__inner__bigSum _ _ _)
  rw [inner__eq_inner_, ← inner__eq_nrm_pow2]
  refine le_trans ?_ (sum_mem_inner__inner__bigSum _ _ _)
  exact Finset.single_le_sum (f := fun β => inner_ (D.field118 (γ α) (E α)) (D.field118 (γ β) (E β))) (fun β _ =>
    zero_le_inner_9 (D.eqvIsEqvIsEqvIs (hγ α)) (D.le (hγ α) (hγ α) fun _ _ => le_rfl) (hE.one_one α) ((D.dependsOnRV_field (hγ β) hE β).existsDepends hE.1))
    (Finset.mem_univ α)

omit [W.IsDense] [Fintype σ] [DecidableEq σ] hE in
private theorem field_lawOn_eq_field (α : σ) {e e' : Omega → ZMod p} (he : IsUniform e) (i1 : IsUniform e') :
    (D.field118 (γ α) e).lawOn = (D.field118 (γ α) e').lawOn := by
  obtain ⟨g, rfl⟩ := conj' he.1 i1.1 fun c => (he.2 c).trans (i1.2 c).symm
  rw [← D.eqv _ (hγ α) g e he, (smul_lawOn_eq_lawOn g _).1]

theorem integral_pow_mul_add (hp : 3 ≤ p) (m N : ℕ) {t : ℝ} (ht : t = ((p : ℝ) ^ N)⁻¹) :
    ∫ s, s ^ (2 * m + 2) ∂(D.bigSumUnivEqGtOmit γ E).lawOn ≤ (2 * m + 1) * ((1 + t) ^ (2 * m) *
      ((∑ α, nrm (D.field118 (γ α) (E α)) ^ 2) * ∫ s, s ^ (2 * m) ∂(D.bigSumUnivEqGtOmit γ E).lawOn) +
        (t ^ 2 + t) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.field118 (γ α) (E α)).lawOn) := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  have tpos : 0 < t := by rw [ht]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * (2 * N)) := ⟨_, rfl⟩
  have h6 : (t ^ 2) ^ 2 * q = 1 := by
    rw [ht, hq, ← pow_mul, inv_pow, ← pow_mul, Nat.cast_pow, show N * (2 * 2) = 2 * (2 * N) by ring]
    exact inv_mul_cancel₀ (by positivity)
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = t ^ 2 := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, eq_inv_of_mul_eq_one_right h6, Real.sqrt_inv,
      Real.sqrt_sq (sq_nonneg t), inv_inv]
  obtain ⟨E', x2⟩ := zMod_isUniform_eq_gt p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.power2 (fun _ => q) (fun _ => hq ▸ pow_pos pos _) hE x2
  obtain ⟨ν, _, Φ, rep⟩ := D.aux349 x2 id (fun j => γ j.1) fun j => hγ j.1
  have left : FinSystem.fn101 φ hφ (bigSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩)) = D.bigSumUnivEqGtOmit γ E := by
    rw [bigSum_eq_bigSum_eq_gt2]
    exact congrArg _ (funext fun α => (hx α ⟨γ α, hγ α⟩).1)
  have right : Φ.Rep (fun ω => ∑ α, t ^ 2 * ∑ l, ω ⟨α, l⟩)
      (FinSystem.fn101 ψ hψ (bigSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))) := by
    rw [bigSum_eq_bigSum_eq_gt2]
    refine rep_eq_gt_sum_mem_bigSum _ fun α => ?_
    simp only [(hx α ⟨γ α, hγ α⟩).2, D.field_comp_sqrt_eq (hγ α) (x2.one_one _) hq, ← root]
    exact Φ.smul _ (rep_eq_gt_sum_mem_bigSum _ fun l => rep ⟨α, l⟩)
  have moment : ∀ n : ℕ, ∫ s, s ^ n ∂(D.bigSumUnivEqGtOmit γ E).lawOn = (t ^ 2) ^ n * ∫ ω, (∑ j, ω j) ^ n ∂ν := fun n => by
    rw [← left, lawOn_eq_lawOn7, ← lawOn_eq_lawOn7 ψ hψ, RFiltration.Flat.integral_lawOn_eq_integral2 right (by fun_prop), ← integral_const_mul]
    simp only [← Finset.mul_sum, mul_pow, Fintype.sum_sigma]
  have field133 : ∀ j : Σ _ : σ, Fin q, (D.field118 (γ j.1) (E' j)).lawOn = (D.field118 (γ j.1) (E j.1)).lawOn := fun j =>
    D.field_lawOn_eq_field hγ j.1 (x2.one_one j) (hE.one_one j.1)
  have main := D.integral_sum_pow_mul_add_le_mul (fun j => hγ j.1) x2 rep hp tpos m
  simp only [RFiltration.nrm_pow_eq_integral, field133, Fintype.sum_sigma (fun j : Σ _ : σ, Fin q => ∫ s, _ ∂(D.field118 (γ j.1) (E j.1)).lawOn),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at main
  rw [moment, moment]
  refine (mul_le_mul_of_nonneg_left main (by positivity)).trans_eq ?_
  have split : t ^ 2 + t = t ^ 2 * (1 + t⁻¹) := by field_simp
  simp only [RFiltration.nrm_pow_eq_integral, split, mul_pow (t ^ 2), pow_add (t ^ 2)]
  linear_combination (2 * m + 1) * (t ^ 2) ^ (2 * m) * ((1 + t) ^ (2 * m) *
    ((∑ α, ∫ s, s ^ 2 ∂(D.field118 (γ α) (E α)).lawOn) * ∫ ω, (∑ j, ω j) ^ (2 * m) ∂ν) +
      (1 + t⁻¹) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.field118 (γ α) (E α)).lawOn) * h6

theorem integral_pow_mul_add_bigSum_lawOn_le (hp : 3 ≤ p) {m : ℕ} (hm : m ≠ 0) : ∫ s, s ^ (2 * m + 2) ∂(D.bigSumUnivEqGtOmit γ E).lawOn ≤
    (2 * m + 1) * (nrm (D.bigSumUnivEqGtOmit γ E) ^ 2 * ∫ s, s ^ (2 * m) ∂(D.bigSumUnivEqGtOmit γ E).lawOn) := by
  set c := ∑ α, nrm (D.field118 (γ α) (E α)) ^ 2
  set M := ∫ s, s ^ (2 * m) ∂(D.bigSumUnivEqGtOmit γ E).lawOn
  set R := ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.field118 (γ α) (E α)).lawOn
  have small : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (by omega))).inv_tendsto_atTop
  have cont : Continuous fun t : ℝ => (2 * m + 1) * ((1 + t) ^ (2 * m) * (c * M) + (t ^ 2 + t) ^ (2 * m) * R) := by
    fun_prop
  have le := ge_of_tendsto' ((cont.tendsto 0).comp small) fun N => D.integral_pow_mul_add hγ hE hp m N rfl
  have hM : 0 ≤ M := integral_nonneg fun s => (even_two_mul m).pow_nonneg s
  simp only [add_zero, one_pow, one_mul, zero_pow two_ne_zero, zero_pow (mul_ne_zero two_ne_zero hm), zero_mul] at le
  exact le.trans (by gcongr; exact D.sum_nrm_field_pow hγ hE)

theorem pred_bigSum (hp : 3 ≤ p) : Pred42 (D.bigSumUnivEqGtOmit γ E) := fun k => by
  refine ⟨D.integrable_eq_gt_pow_bigSum_lawOn hγ hE _, ?_⟩
  induction k with
  | zero => simpa using ((RFiltration.real_univ_eq_totalOf (D.bigSumUnivEqGtOmit γ E)).trans W.mass).le
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [RFiltration.nrm_pow_eq_integral]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    refine (D.integral_pow_mul_add_bigSum_lawOn_le hγ hE hp hm).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) (by positivity)).trans_eq ?_)
    rw [show 2 * (n + 1 + 1) - 1 = 2 * n + 1 + 2 by omega, show 2 * n.succ - 1 = 2 * n + 1 by omega,
      Nat.doubleFactorial_add_two]
    push_cast
    ring
end ImpGeZeroImpOmega

end CoreLib.ModP
