import Arithmetic.ExplicitBounds.SubspaceTheorem.SubLogDiv
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem subLog_mul_log_absNorm (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hyi : IsIntegral ℤ y) :
    (subLogDiv v y : ℝ) * Real.log (absNormAsIdealDef v) = -Real.log (v y) := by
  have hx : (⟨y, hyi⟩ : 𝓞 K) ≠ 0 := fun h => hy (by
    have h1 : y = ((0 : 𝓞 K) : K) := congrArg (fun z : 𝓞 K => (z : K)) h
    simpa using h1)
  obtain ⟨m, he⟩ : ∃ m : ℕ, v y * absNormAsIdealDef v ^ m = 1 := ⟨_, by
    have h := FinitePlace.apply_mul_absNorm_pow_eq_one v hx
    push_cast at h
    exact h⟩
  have hN : 0 < Real.log (absNormAsIdealDef v) := Real.log_pos (by linarith [le_absNorm v])
  have h6 : 0 < absNormAsIdealDef v := by linarith [le_absNorm v]
  have h8 : 0 < v y := FinitePlace.pos_iff.mpr hy
  have fn94 : Real.log (v y) = -((m : ℝ) * Real.log (absNormAsIdealDef v)) := by
    have h1 := congrArg Real.log he
    rw [Real.log_mul h8.ne' (pow_pos h6 m).ne', Real.log_pow, Real.log_one] at h1
    linarith
  have hk : subLogDiv v y = m := by
    unfold subLogDiv
    rw [fn94, neg_neg, mul_div_cancel_right₀ _ hN.ne']
    exact Nat.floor_natCast m
  rw [hk, fn94, neg_neg]

theorem sumInfinite_eqInf_eq_gt {R : ℕ} (L L' : Fin R → Fin n → K) (m : Fin R → ℕ)
    (hL' : ∀ r j, L' r j = (m r : K) * L r j) (h6 : ∀ r j, IsIntegral ℤ (L' r j))
    (T : Finset (FinitePlace K))
    (f3 : InfinitePlace K → Fin n → Fin R) (f4 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hxi : ∀ j, IsIntegral ℤ (x j)) (hm : ∀ r, 0 < m r) {c : ℝ}
    (hc : ∀ r, Real.log (m r) ≤ c) (hI : ∀ w i, L (f3 w i) ⬝ᵥ x ≠ 0)
    (hT : ∀ v ∈ T, ∀ i, L (f4 v i) ⬝ᵥ x ≠ 0) :
    sumInfinitePlaceMultMulSum (ImpImp4.eqInfEq L' T f3 f4) (fun v i => subLogDiv v (L' (f4 v i) ⬝ᵥ x))
        (fun (w : InfinitePlace K) i => Real.log (w (L' (f3 w i) ⬝ᵥ x))) ≤
      Real.log (lhs L T f3 f4 x) + n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x) +
        n * Module.finrank ℚ K * c := by
  have h8 : ∀ v : FinitePlace K, 0 < finiteNorm2 v x := fun v => zero_lt_finiteNorm2_2 v hx
  have h9 : ∀ v : FinitePlace K, finiteNorm2 v x ≤ 1 := fun v =>
    Real.iSup_le (fun j => le_one4 v (hxi j)) zero_le_one
  have h10 : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have h11 : ∀ r, L' r ⬝ᵥ x = (m r : K) * (L r ⬝ᵥ x) := by
    intro r
    simp only [dotProduct, hL', Finset.mul_sum, mul_assoc]
  have powerOf : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L' (f3 w i) ⬝ᵥ x)) ≤
      (w.mult : ℝ) * ∑ i, (Real.log (w (L (f3 w i) ⬝ᵥ x)) - Real.log (infiniteNorm2 w x)) +
        (w.mult : ℝ) * (n * (Real.log (infiniteNorm2 w x) + c)) := by
    intro w
    have h1 : ∑ i, Real.log (w (L' (f3 w i) ⬝ᵥ x)) ≤
        ∑ i, ((Real.log (w (L (f3 w i) ⬝ᵥ x)) - Real.log (infiniteNorm2 w x)) +
          (Real.log (infiniteNorm2 w x) + c)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hm0 : (0 : ℝ) < m (f3 w i) := by exact_mod_cast hm _
      rw [h11, map_mul, eq118,
        Real.log_mul hm0.ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
      linarith [hc (f3 w i)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have fn219 : ∀ v ∈ T, -∑ i, (subLogDiv v (L' (f4 v i) ⬝ᵥ x) : ℝ) * Real.log (absNormAsIdealDef v) ≤
      ∑ i, (Real.log (v (L (f4 v i) ⬝ᵥ x)) - Real.log (finiteNorm2 v x)) := by
    intro v fn94
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hy : 0 < v (L (f4 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr (hT v fn94 i)
    have hy0 : L' (f4 v i) ⬝ᵥ x ≠ 0 := by
      rw [h11]
      exact mul_ne_zero (h10 _) (hT v fn94 i)
    have hy' : 0 < v (L' (f4 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr hy0
    have hle : v (L' (f4 v i) ⬝ᵥ x) ≤ v (L (f4 v i) ⬝ᵥ x) := by
      rw [h11, map_mul]
      exact mul_le_of_le_one_left (apply_nonneg v _)
        (le_one4 v (isIntegral7 _))
    have h2 := subLog_mul_log_absNorm v hy0 (isIntegral8 (fun j => h6 _ j) hxi)
    have h3 := Real.log_le_log hy' hle
    have h4 := Real.log_nonpos (h8 v).le (h9 v)
    linarith
  have absTrueInl := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => powerOf w
  have cardMulCard := Finset.sum_le_sum fn219
  rw [Finset.sum_add_distrib] at absTrueInl
  rw [Finset.sum_neg_distrib] at cardMulCard
  have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm2 w x) + c)) =
      n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x) +
        n * Module.finrank ℚ K * c := by
    have e2 : ∀ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm2 w x) + c)) =
        n * ((w.mult : ℝ) * Real.log (infiniteNorm2 w x)) + n * c * (w.mult : ℝ) := fun w => by ring
    rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  have x2 := log_lhs_eq_sum L T f3 f4 hx hI hT
  simp only [sumInfinitePlaceMultMulSum, ImpImp4.eqInfEq]
  rw [e1] at absTrueInl
  linarith

end ExplicitBounds2.SubspaceTheorem2
