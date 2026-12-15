import Arithmetic.ExplicitBounds.ExistsFinImpMvPolynomialFin.EqGtDefClassicalValuationField

section

noncomputable section
namespace ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
open NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

private theorem zero_lt_subLog2 {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hw : NSEq.LiesOver2 w q)
    :
    0 < NSEq.subLogValuation w (q : L) := by
  have h1 : w.valuation L (q : L) < 1 := by
    have := (w.valuation_lt_one_iff_mem (K := L) (q : 𝓞 L)).2 hw.2
    simpa using this
  have h0 : w.valuation L (q : L) ≠ 0 := by simp [hw.1.ne_zero]
  have h2 : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [WithZero.log_lt_iff_lt_exp h0]; simpa using h1
  simp only [NSEq.subLogValuation]
  omega

private theorem subLog_le_subLog {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0)
    (hz : z ≠ 0) (h : w.valuation L y ≤ w.valuation L z) : NSEq.subLogValuation w z ≤
        NSEq.subLogValuation w y := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [NSEq.subLogValuation, neg_le_neg_iff]
  exact (WithZero.log_le_log hy' hz').2 h

private theorem mul_eq_add3 {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    NSEq.subLogValuation w (y * z) = NSEq.subLogValuation w y + NSEq.subLogValuation w z := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [NSEq.subLogValuation, map_mul, WithZero.log_mul hy' hz']
  ring

private theorem subLog_prod_mem_eq {w : HeightOneSpectrum (𝓞 L)} {ι : Type} (t : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ t, f i ≠ 0) : NSEq.subLogValuation w (∏ i ∈ t, f i) = ∑ i ∈ t, NSEq.subLogValuation
        w (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [NSEq.subLogValuation]
  | insert a t ha ih =>
    have h6 : ∀ i ∈ t, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      mul_eq_add3 (hf a (Finset.mem_insert_self a t)) (Finset.prod_ne_zero_iff.2 h6), ih h6]

private theorem subLog_smul_eq_subLog {w : HeightOneSpectrum (𝓞 L)} (u : ℤˣ) (y : L) :
    NSEq.subLogValuation w (u • y) = NSEq.subLogValuation w y := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h, NSEq.subLogValuation, Units.smul_def]

theorem fieldNumber43 : FieldNumberFieldHeightOneSpectrum := by
  intro L _ _ w q s N β ℓ hw hℓ hN h6
  classical
  have hc : (0 : ℝ) < (NSEq.subLogValuation w (q : L) : ℝ) := by exact_mod_cast zero_lt_subLog2 hw
  set t : Equiv.Perm (Fin s) → L := fun σ => Equiv.Perm.sign σ • ∏ i, N (σ i) i with h8
  obtain ⟨σ, -, hσ⟩ := Finset.exists_max_image Finset.univ (fun σ => w.valuation L (t σ))
    Finset.univ_nonempty
  have hle : w.valuation L N.det ≤ w.valuation L (t σ) := by
    rw [Matrix.det_apply]
    exact Valuation.map_sum_le _ fun τ _ => hσ τ (Finset.mem_univ τ)
  have ht : t σ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hle
    exact h6 ((Valuation.zero_iff _).1 (le_antisymm hle zero_le))
  have hentry : ∀ i, N (σ i) i ≠ 0 := by
    have x2 : ∏ i, N (σ i) i ≠ 0 := fun h => ht (by simp [h8, h])
    exact fun i => Finset.prod_ne_zero_iff.1 x2 i (Finset.mem_univ i)
  have h9 : NSEq.subLogValuation w (t σ) = ∑ i, NSEq.subLogValuation w (N (σ i) i) := by
    rw [h8, subLog_smul_eq_subLog, subLog_prod_mem_eq _ _ fun i _ => hentry i]
  have h1 : NSEq.divDefValuationLe w q (t σ) ≤ NSEq.divDefValuationLe w q N.det := by
    have := subLog_le_subLog h6 ht hle
    unfold NSEq.divDefValuationLe
    gcongr
  have h2 : NSEq.divDefValuationLe w q (t σ) = ∑ i, NSEq.divDefValuationLe w q (N (σ i) i) :=
      by
    simp only [NSEq.divDefValuationLe, h9, Int.cast_sum, Finset.sum_div]
  have h3 : ∑ i, (β i - ℓ (σ i) i) ≤ ∑ i, NSEq.divDefValuationLe w q (N (σ i) i) :=
    Finset.sum_le_sum fun i _ => hN _ _ (hentry i)
  have h4 : ∑ i, ℓ (σ i) i ≤ ∑ a, ∑ a', ℓ a a' := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun a => ℓ a i) (fun a _ => hℓ a i) (Finset.mem_univ _)
  rw [Finset.sum_sub_distrib] at h3
  linarith

end ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
