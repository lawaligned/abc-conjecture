import Arithmetic.ExplicitBounds.SubspaceTheorem.OneAddLogAbsDiscr
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem le_absNorm (v : FinitePlace K) : (2 : ℝ) ≤ absNormAsIdealDef v := by
  have h0 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  have h1 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.maximalIdeal.isPrime.ne_top
  have h2 : 2 ≤ Ideal.absNorm v.maximalIdeal.asIdeal := by omega
  unfold absNormAsIdealDef
  exact_mod_cast h2

theorem le_one4 (v : FinitePlace K) {y : K} (hy : IsIntegral ℤ y) :
    v y ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (⟨y, hy⟩ : 𝓞 K)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

omit [NumberField K] in
theorem isIntegral8 {l z : Fin n → K} (hl : ∀ j, IsIntegral ℤ (l j))
    (hz : ∀ j, IsIntegral ℤ (z j)) : IsIntegral ℤ (l ⬝ᵥ z) := by
  unfold dotProduct
  exact IsIntegral.sum _ fun j _ => (hl j).mul (hz j)

theorem le_mul14 (w : InfinitePlace K) {l : Fin n → K} {h₁ : ℝ}
    (hl : ∀ j, house (l j) ≤ Real.exp h₁) (z : Fin n → K) :
    w (l ⬝ᵥ z) ≤ n * Real.exp h₁ * infiniteNorm2 w z := by
  have key : ∀ j, ‖w.embedding (l j * z j)‖ ≤ Real.exp h₁ * infiniteNorm2 w z := by
    intro j
    rw [map_mul, norm_mul, InfinitePlace.norm_embedding_eq w (z j)]
    exact mul_le_mul ((norm_embedding_le_house _ _).trans (hl j))
      (le_ciSup (Finite.bddAbove_range fun i => w (z i)) j) (apply_nonneg w _)
      (Real.exp_pos _).le
  rw [← InfinitePlace.norm_embedding_eq]
  unfold dotProduct
  rw [map_sum]
  calc ‖∑ j, w.embedding (l j * z j)‖ ≤ ∑ j, ‖w.embedding (l j * z j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, Real.exp h₁ * infiniteNorm2 w z := Finset.sum_le_sum fun j _ => key j
    _ = n * Real.exp h₁ * infiniteNorm2 w z := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

def subLogDiv (v : FinitePlace K) (y : K) : ℕ := ⌊-Real.log (v y) / Real.log (absNormAsIdealDef v)⌋₊

theorem subLog_mul_log_absNorm_le_sub_log (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hy1 : v y ≤ 1) :
    (subLogDiv v y : ℝ) * Real.log (absNormAsIdealDef v) ≤ -Real.log (v y) := by
  have hN : 0 < Real.log (absNormAsIdealDef v) := Real.log_pos (by linarith [le_absNorm v])
  have hr : 0 ≤ -Real.log (v y) / Real.log (absNormAsIdealDef v) :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (apply_nonneg v y) hy1)) hN.le
  have h := Nat.floor_le hr
  unfold subLogDiv
  calc (⌊-Real.log (v y) / Real.log (absNormAsIdealDef v)⌋₊ : ℝ) * Real.log (absNormAsIdealDef v)
      ≤ -Real.log (v y) / Real.log (absNormAsIdealDef v) * Real.log (absNormAsIdealDef v) :=
        mul_le_mul_of_nonneg_right h hN.le
    _ = -Real.log (v y) := div_mul_cancel₀ _ hN.ne'

theorem sub_log_sub_log (v : FinitePlace K) (y : K) :
    -Real.log (v y) - Real.log (absNormAsIdealDef v) ≤ (subLogDiv v y : ℝ) * Real.log (absNormAsIdealDef v) := by
  have hN : 0 < Real.log (absNormAsIdealDef v) := Real.log_pos (by linarith [le_absNorm v])
  have h := Nat.lt_floor_add_one (-Real.log (v y) / Real.log (absNormAsIdealDef v))
  unfold subLogDiv
  have h2 : (-Real.log (v y) / Real.log (absNormAsIdealDef v) - 1) * Real.log (absNormAsIdealDef v) ≤
      (⌊-Real.log (v y) / Real.log (absNormAsIdealDef v)⌋₊ : ℝ) * Real.log (absNormAsIdealDef v) :=
    mul_le_mul_of_nonneg_right (by linarith) hN.le
  rw [sub_mul, div_mul_cancel₀ _ hN.ne', one_mul] at h2
  exact h2

theorem le_absNorm_pow_sub (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hy1 : v y ≤ 1) :
    v y ≤ absNormAsIdealDef v ^ (-(subLogDiv v y : ℤ)) := by
  have h9 : 0 < absNormAsIdealDef v := by linarith [le_absNorm v]
  have fn94 : 0 < v y := FinitePlace.pos_iff.mpr hy
  rw [← Real.log_le_log_iff fn94 (zpow_pos h9 _), Real.log_zpow]
  have := subLog_mul_log_absNorm_le_sub_log v hy hy1
  push_cast
  linarith

theorem eqInf_inf_mul_eq {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (f3 : InfinitePlace K → Fin n → Fin R) (f4 : FinitePlace K → Fin n → Fin R)
    (w : InfinitePlace K) (z : Fin n → K) (i : Fin n) :
    ((ImpImp4.eqInfEq L T f3 f4).inf w *ᵥ z) i = L (f3 w i) ⬝ᵥ z := by
  simp [ImpImp4.eqInfEq, Matrix.mulVec, dotProduct]

theorem eqInf_fin_mul_eq {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (f3 : InfinitePlace K → Fin n → Fin R) (f4 : FinitePlace K → Fin n → Fin R)
    (v : FinitePlace K) (z : Fin n → K) (i : Fin n) :
    ((ImpImp4.eqInfEq L T f3 f4).fin v *ᵥ z) i = L (f4 v i) ⬝ᵥ z := by
  simp [ImpImp4.eqInfEq, Matrix.mulVec, dotProduct]

theorem mem_eqInf_eq_gt {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (f3 : InfinitePlace K → Fin n → Fin R) (f4 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (h6 : ∀ r j, IsIntegral ℤ (L r j)) (hxi : ∀ j, IsIntegral ℤ (x j))
    (hT : ∀ v ∈ T, ∀ i, L (f4 v i) ⬝ᵥ x ≠ 0) :
    x ∈ fn226 (ImpImp4.eqInfEq L T f3 f4) (fun v i => subLogDiv v (L (f4 v i) ⬝ᵥ x)) := by
  refine ⟨hxi, fun v fn94 i => ?_⟩
  rw [eqInf_fin_mul_eq]
  exact le_absNorm_pow_sub v (hT v fn94 i)
    (le_one4 v (isIntegral8 (h6 _) hxi))

theorem iSup_eqInf_infinitePlace_eq {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (f3 : InfinitePlace K → Fin n → Fin R) (f4 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hn : 0 < n) (hI : ∀ w i, L (f3 w i) ⬝ᵥ x ≠ 0) :
    iSupInfinitePlaceISup (ImpImp4.eqInfEq L T f3 f4)
      (fun (w : InfinitePlace K) i => Real.log (w (L (f3 w i) ⬝ᵥ x))) x = 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have key : ∀ (w : InfinitePlace K) i, Real.exp (-Real.log (w (L (f3 w i) ⬝ᵥ x))) *
      w (((ImpImp4.eqInfEq L T f3 f4).inf w *ᵥ x) i) = 1 := by
    intro w i
    have hp : 0 < w (L (f3 w i) ⬝ᵥ x) := InfinitePlace.pos_iff.mpr (hI w i)
    rw [eqInf_inf_mul_eq, Real.exp_neg, Real.exp_log hp]
    exact inv_mul_cancel₀ hp.ne'
  unfold iSupInfinitePlaceISup
  simp only [key, ciSup_const]

theorem sum_eq_sum_exists {R : ℕ} (f : Fin n → Fin R) (hf : Function.Injective f)
    (g : Fin R → ℝ) : ∑ i, g (f i) = ∑ r, if ∃ i, f i = r then g r else 0 := by
  classical
  rw [← Finset.sum_filter]
  have e : Finset.univ.filter (fun r => ∃ i, f i = r) = Finset.univ.image f := by
    ext r
    simp
  rw [e, Finset.sum_image fun i _ j _ h => hf h]

theorem sum_infinitePlace_mult_mul_sub_log_zero {y : K} (hy : y ≠ 0) (hyi : IsIntegral ℤ y) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ w : InfinitePlace K, Real.log (w y) ≤ B) (P : InfinitePlace K → Prop)
    [DecidablePred P] (Q : Finset (FinitePlace K)) :
    (∑ w : InfinitePlace K, if P w then (w.mult : ℝ) * -Real.log (w y) else 0) +
      ∑ v ∈ Q, -Real.log (v y) ≤
      (Module.finrank ℚ K : ℝ) * B := by
  classical
  have hwp : ∀ w : InfinitePlace K, 0 < w y := fun w => InfinitePlace.pos_iff.mpr hy
  have hvp : ∀ v : FinitePlace K, 0 < v y := fun v => FinitePlace.pos_iff.mpr hy
  have hsupp : (Function.mulSupport fun v : FinitePlace K => v y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hfin : ∏ᶠ v : FinitePlace K, v y ≤ ∏ v ∈ Q, v y := by
    have hsub : Function.mulSupport (fun v : FinitePlace K => v y) ⊆ ↑(hsupp.toFinset ∪ Q) :=
      fun v fn94 => Finset.mem_coe.mpr (Finset.mem_union_left _ (hsupp.mem_toFinset.mpr fn94))
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub,
      ← Finset.prod_sdiff (Finset.subset_union_right (s₁ := hsupp.toFinset))]
    have hle : ∏ v ∈ (hsupp.toFinset ∪ Q) \ Q, v y ≤ 1 :=
      Finset.prod_le_one₀ (fun v _ => (hvp v).le) fun v _ => le_one4 v hyi
    calc (∏ v ∈ (hsupp.toFinset ∪ Q) \ Q, v y) * ∏ v ∈ Q, v y ≤ 1 * ∏ v ∈ Q, v y :=
          mul_le_mul_of_nonneg_right hle (Finset.prod_nonneg fun v _ => (hvp v).le)
      _ = ∏ v ∈ Q, v y := one_mul _
  have hI0 : 0 < ∏ w : InfinitePlace K, w y ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (hwp w) _
  have h9 : 0 < ∏ v ∈ Q, v y := Finset.prod_pos fun v _ => hvp v
  have h1 : 1 ≤ (∏ w : InfinitePlace K, w y ^ w.mult) * ∏ v ∈ Q, v y := by
    rw [← prod_abs_eq_one hy]
    exact mul_le_mul_of_nonneg_left hfin hI0.le
  have h2 : 0 ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w y)) +
      ∑ v ∈ Q, Real.log (v y) := by
    have h3 := Real.log_nonneg h1
    rw [Real.log_mul hI0.ne' h9.ne', Real.log_prod (fun w _ => (pow_pos (hwp w) _).ne'),
      Real.log_prod (fun v _ => (hvp v).ne')] at h3
    simpa only [Real.log_pow] using h3
  have h4 : ∀ w : InfinitePlace K, (if P w then (w.mult : ℝ) * -Real.log (w y) else 0) +
      (w.mult : ℝ) * Real.log (w y) ≤ (w.mult : ℝ) * B := by
    intro w
    have hm : (0 : ℝ) ≤ w.mult := Nat.cast_nonneg _
    split_ifs
    · nlinarith
    · simpa using mul_le_mul_of_nonneg_left (hB w) hm
  have h5 : ∑ w : InfinitePlace K, (w.mult : ℝ) * B = (Module.finrank ℚ K : ℝ) * B := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have h10 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => h4 w
  rw [Finset.sum_add_distrib, h5] at h10
  have h7 : ∑ v ∈ Q, -Real.log (v y) = -∑ v ∈ Q, Real.log (v y) :=
    Finset.sum_neg_distrib _
  linarith

theorem sub_sumInfinite_eqInf_eq {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (f3 : InfinitePlace K → Fin n → Fin R) (f4 : FinitePlace K → Fin n → Fin R)
    (hF : Frames2 L T f3 f4) {x : Fin n → K} (h6 : ∀ r j, IsIntegral ℤ (L r j))
    (hxi : ∀ j, IsIntegral ℤ (x j)) (hT : ∀ v ∈ T, ∀ i, L (f4 v i) ⬝ᵥ x ≠ 0) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ r (w : InfinitePlace K), Real.log (w (L r ⬝ᵥ x)) ≤ B) :
    -sumInfinitePlaceMultMulSum (ImpImp4.eqInfEq L T f3 f4) (fun v i => subLogDiv v (L (f4 v i) ⬝ᵥ x))
      (fun (w : InfinitePlace K) i => Real.log (w (L (f3 w i) ⬝ᵥ x))) ≤
        R * (Module.finrank ℚ K) * B := by
  classical
  have h9 : ∀ w, Function.Injective (f3 w) := fun w =>
    Function.Injective.of_comp (f := L) (g := f3 w) (hF.1 w).injective
  have h10 : ∀ v ∈ T, Function.Injective (f4 v) := fun v fn94 =>
    Function.Injective.of_comp (f := L) (g := f4 v) (hF.2 v fn94).injective
  have ha : ∀ v ∈ T, ∀ i, (subLogDiv v (L (f4 v i) ⬝ᵥ x) : ℝ) * Real.log (absNormAsIdealDef v) ≤
      -Real.log (v (L (f4 v i) ⬝ᵥ x)) := fun v fn94 i =>
    subLog_mul_log_absNorm_le_sub_log v (hT v fn94 i)
      (le_one4 v (isIntegral8 (h6 _) hxi))
  have zeroZeroEq : -sumInfinitePlaceMultMulSum (ImpImp4.eqInfEq L T f3 f4) (fun v i => subLogDiv v (L (f4 v i) ⬝ᵥ x))
      (fun (w : InfinitePlace K) i => Real.log (w (L (f3 w i) ⬝ᵥ x))) ≤
      (∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (f3 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, -Real.log (v (L (f4 v i) ⬝ᵥ x)) := by
    have h1 : ∑ v ∈ T, ∑ i, (subLogDiv v (L (f4 v i) ⬝ᵥ x) : ℝ) * Real.log (absNormAsIdealDef v) ≤
        ∑ v ∈ T, ∑ i, -Real.log (v (L (f4 v i) ⬝ᵥ x)) :=
      Finset.sum_le_sum fun v fn94 => Finset.sum_le_sum fun i _ => ha v fn94 i
    have h2 : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L (f3 w i) ⬝ᵥ x)) =
        -∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (f3 w i) ⬝ᵥ x)) := by
      simp only [Finset.mul_sum, mul_neg, Finset.sum_neg_distrib, neg_neg]
    simp only [sumInfinitePlaceMultMulSum, ImpImp4.eqInfEq]
    linarith
  have h11 : ∀ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (f3 w i) ⬝ᵥ x)) =
      ∑ r, if ∃ i, f3 w i = r then (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x)) else 0 := fun w =>
    sum_eq_sum_exists (f3 w) (h9 w) fun r => (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x))
  have h14 : ∀ v ∈ T, ∑ i, -Real.log (v (L (f4 v i) ⬝ᵥ x)) =
      ∑ r, if ∃ i, f4 v i = r then -Real.log (v (L r ⬝ᵥ x)) else 0 := fun v fn94 =>
    sum_eq_sum_exists (f4 v) (h10 v fn94) fun r => -Real.log (v (L r ⬝ᵥ x))
  rw [Finset.sum_congr rfl fun w _ => h11 w, Finset.sum_congr rfl h14, Finset.sum_comm,
    Finset.sum_comm (s := T), ← Finset.sum_add_distrib] at zeroZeroEq
  have almostAll_add_eq_gt : ∀ r, (∑ w : InfinitePlace K,
      if ∃ i, f3 w i = r then (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x)) else 0) +
      ∑ v ∈ T, (if ∃ i, f4 v i = r then -Real.log (v (L r ⬝ᵥ x)) else 0) ≤
      (Module.finrank ℚ K : ℝ) * B := by
    intro r
    by_cases h0 : L r ⬝ᵥ x = 0
    · simp only [h0, map_zero, Real.log_zero, neg_zero, mul_zero, ite_self,
        Finset.sum_const_zero, add_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hB0
    · rw [← Finset.sum_filter (s := T)]
      exact sum_infinitePlace_mult_mul_sub_log_zero h0 (isIntegral8 (h6 r) hxi) hB0
        (fun w => hB r w) (fun w => ∃ i, f3 w i = r) _
  have h3 := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => almostAll_add_eq_gt r
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  linarith

omit [NumberField K] in
theorem zero_lt_infiniteNorm2_3 (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < infiniteNorm2 w x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hj)
    (le_ciSup (f := fun i => w (x i)) (Finite.bddAbove_range _) j)

theorem zero_lt_finiteNorm2_2 (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < finiteNorm2 v x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hj)
    (le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) j)

theorem zero_lt_lhs {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (f3 : InfinitePlace K → Fin n → Fin R) (f4 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (f3 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (f4 v i) ⬝ᵥ x ≠ 0) :
    0 < lhs L T f3 f4 x := by
  have h8 : ∀ v : FinitePlace K, 0 < finiteNorm2 v x := fun v => zero_lt_finiteNorm2_2 v hx
  unfold lhs
  exact mul_pos (Finset.prod_pos fun w _ => Finset.prod_pos fun i _ =>
      pow_pos (div_pos (InfinitePlace.pos_iff.mpr (hI w i)) (zero_lt_infiniteNorm2_3 w hx)) _)
    (Finset.prod_pos fun v fn94 => Finset.prod_pos fun i _ =>
      div_pos (FinitePlace.pos_iff.mpr (hT v fn94 i)) (h8 v))

theorem log_lhs_eq_sum {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (f3 : InfinitePlace K → Fin n → Fin R) (f4 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (f3 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (f4 v i) ⬝ᵥ x ≠ 0) :
    Real.log (lhs L T f3 f4 x) =
      (∑ w : InfinitePlace K,
        (w.mult : ℝ) * ∑ i, (Real.log (w (L (f3 w i) ⬝ᵥ x)) - Real.log (infiniteNorm2 w x))) +
        ∑ v ∈ T, ∑ i, (Real.log (v (L (f4 v i) ⬝ᵥ x)) - Real.log (finiteNorm2 v x)) := by
  have hnI : ∀ w : InfinitePlace K, 0 < infiniteNorm2 w x := fun w => zero_lt_infiniteNorm2_3 w hx
  have h8 : ∀ v : FinitePlace K, 0 < finiteNorm2 v x := fun v => zero_lt_finiteNorm2_2 v hx
  have h9 : ∀ w i, 0 < (w (L (f3 w i) ⬝ᵥ x) / infiniteNorm2 w x) ^ w.mult := fun w i =>
    pow_pos (div_pos (InfinitePlace.pos_iff.mpr (hI w i)) (hnI w)) _
  have h10 : ∀ v ∈ T, ∀ i, 0 < v (L (f4 v i) ⬝ᵥ x) / finiteNorm2 v x := fun v fn94 i =>
    div_pos (FinitePlace.pos_iff.mpr (hT v fn94 i)) (h8 v)
  unfold lhs
  rw [Real.log_mul (Finset.prod_pos fun w _ => Finset.prod_pos fun i _ => h9 w i).ne'
      (Finset.prod_pos fun v fn94 => Finset.prod_pos fun i _ => h10 v fn94 i).ne',
    Real.log_prod (fun w _ => (Finset.prod_pos fun i _ => h9 w i).ne'),
    Real.log_prod (fun v fn94 => (Finset.prod_pos fun i _ => h10 v fn94 i).ne')]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.log_prod (fun i _ => (h9 w i).ne'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_pow, Real.log_div (InfinitePlace.pos_iff.mpr (hI w i)).ne' (hnI w).ne']
  · refine Finset.sum_congr rfl fun v fn94 => ?_
    rw [Real.log_prod (fun i _ => (h10 v fn94 i).ne')]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (FinitePlace.pos_iff.mpr (hT v fn94 i)).ne' (h8 v).ne']

omit [NumberField K] in
theorem eq118 (w : InfinitePlace K) (m : ℕ) : w (m : K) = m := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

omit [NumberField K] in
theorem isIntegral7 (m : ℕ) : IsIntegral ℤ (m : K) := by
  simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ K (m : ℤ)))

theorem sumInfinite_eqInf_eq_gt_subLog_infinitePlace_eq {R : ℕ} (L L' : Fin R → Fin n → K) (m : Fin R → ℕ)
    (hL' : ∀ r j, L' r j = (m r : K) * L r j) (T : Finset (FinitePlace K))
    (f3 : InfinitePlace K → Fin n → Fin R) (f4 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hxi : ∀ j, IsIntegral ℤ (x j)) (hm : ∀ r, 0 < m r) {c : ℝ}
    (hc : ∀ r, Real.log (m r) ≤ c) (hI : ∀ w i, L (f3 w i) ⬝ᵥ x ≠ 0)
    (hT : ∀ v ∈ T, ∀ i, L (f4 v i) ⬝ᵥ x ≠ 0) :
    sumInfinitePlaceMultMulSum (ImpImp4.eqInfEq L' T f3 f4) (fun v i => subLogDiv v (L' (f4 v i) ⬝ᵥ x))
        (fun (w : InfinitePlace K) i => Real.log (w (L' (f3 w i) ⬝ᵥ x))) ≤
      Real.log (lhs L T f3 f4 x) + n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x) +
        n * Real.log (prodMemAbsNorm T) + n * Module.finrank ℚ K * c := by
  have hnI : ∀ w : InfinitePlace K, 0 < infiniteNorm2 w x := fun w => zero_lt_infiniteNorm2_3 w hx
  have h8 : ∀ v : FinitePlace K, 0 < finiteNorm2 v x := fun v => zero_lt_finiteNorm2_2 v hx
  have h9 : ∀ v : FinitePlace K, finiteNorm2 v x ≤ 1 := fun v =>
    Real.iSup_le (fun j => le_one4 v (hxi j)) zero_le_one
  have h10 : ∀ r, L' r ⬝ᵥ x = (m r : K) * (L r ⬝ᵥ x) := by
    intro r
    simp only [dotProduct, hL', Finset.mul_sum, mul_assoc]
  have h11 : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have powerOf : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L' (f3 w i) ⬝ᵥ x)) ≤
      (w.mult : ℝ) * ∑ i, (Real.log (w (L (f3 w i) ⬝ᵥ x)) - Real.log (infiniteNorm2 w x)) +
        (w.mult : ℝ) * (n * (Real.log (infiniteNorm2 w x) + c)) := by
    intro w
    have h1 : ∑ i, Real.log (w (L' (f3 w i) ⬝ᵥ x)) ≤
        ∑ i, ((Real.log (w (L (f3 w i) ⬝ᵥ x)) - Real.log (infiniteNorm2 w x)) +
          (Real.log (infiniteNorm2 w x) + c)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hm0 : (0 : ℝ) < m (f3 w i) := by exact_mod_cast hm _
      rw [h10, map_mul, eq118,
        Real.log_mul hm0.ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
      linarith [hc (f3 w i)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have fn219 : ∀ v ∈ T, -∑ i, (subLogDiv v (L' (f4 v i) ⬝ᵥ x) : ℝ) * Real.log (absNormAsIdealDef v) ≤
      ∑ i, (Real.log (v (L (f4 v i) ⬝ᵥ x)) - Real.log (finiteNorm2 v x)) + n * Real.log (absNormAsIdealDef v) := by
    intro v fn94
    have h1 : ∀ i, -((subLogDiv v (L' (f4 v i) ⬝ᵥ x) : ℝ) * Real.log (absNormAsIdealDef v)) ≤
        (Real.log (v (L (f4 v i) ⬝ᵥ x)) - Real.log (finiteNorm2 v x)) + Real.log (absNormAsIdealDef v) := by
      intro i
      have hy : 0 < v (L (f4 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr (hT v fn94 i)
      have hy' : 0 < v (L' (f4 v i) ⬝ᵥ x) := by
        rw [h10]
        exact FinitePlace.pos_iff.mpr (mul_ne_zero (h11 _) (hT v fn94 i))
      have hle : v (L' (f4 v i) ⬝ᵥ x) ≤ v (L (f4 v i) ⬝ᵥ x) := by
        rw [h10, map_mul]
        exact mul_le_of_le_one_left (apply_nonneg v _)
          (le_one4 v (isIntegral7 _))
      have h2 := sub_log_sub_log v (L' (f4 v i) ⬝ᵥ x)
      have h3 := Real.log_le_log hy' hle
      have h4 := Real.log_nonpos (h8 v).le (h9 v)
      linarith
    calc -∑ i, (subLogDiv v (L' (f4 v i) ⬝ᵥ x) : ℝ) * Real.log (absNormAsIdealDef v)
        = ∑ i, -((subLogDiv v (L' (f4 v i) ⬝ᵥ x) : ℝ) * Real.log (absNormAsIdealDef v)) :=
          (Finset.sum_neg_distrib _).symm
      _ ≤ ∑ i, ((Real.log (v (L (f4 v i) ⬝ᵥ x)) - Real.log (finiteNorm2 v x)) + Real.log (absNormAsIdealDef v)) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = ∑ i, (Real.log (v (L (f4 v i) ⬝ᵥ x)) - Real.log (finiteNorm2 v x)) + n * Real.log (absNormAsIdealDef v) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have absTrueInl := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => powerOf w
  have cardMulCard := Finset.sum_le_sum fn219
  rw [Finset.sum_add_distrib] at absTrueInl cardMulCard
  rw [Finset.sum_neg_distrib] at cardMulCard
  have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm2 w x) + c)) =
      n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x) +
        n * Module.finrank ℚ K * c := by
    have e2 : ∀ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm2 w x) + c)) =
        n * ((w.mult : ℝ) * Real.log (infiniteNorm2 w x)) + n * c * (w.mult : ℝ) := fun w => by ring
    rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  have h14 : ∑ v ∈ T, (n : ℝ) * Real.log (absNormAsIdealDef v) = n * Real.log (prodMemAbsNorm T) := by
    have h15 : prodMemAbsNorm T = ∏ v ∈ T, absNormAsIdealDef v := rfl
    rw [← Finset.mul_sum, h15,
      Real.log_prod fun v _ => (lt_of_lt_of_le two_pos (le_absNorm v)).ne']
  have x2 := log_lhs_eq_sum L T f3 f4 hx hI hT
  simp only [sumInfinitePlaceMultMulSum, ImpImp4.eqInfEq]
  rw [e1] at absTrueInl
  rw [h14] at cardMulCard
  linarith

end ExplicitBounds2.SubspaceTheorem2
