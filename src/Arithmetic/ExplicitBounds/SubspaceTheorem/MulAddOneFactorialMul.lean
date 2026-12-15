import Arithmetic.ExplicitBounds.SubspaceTheorem.FiniteNorm2EqOne
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber9
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField

def mulAddOneFactorialMul (n q : ℕ) : ℕ := 2 * (n + 1).factorial * q ^ (n + 2)

private theorem add_sub_mul_add {n q : ℕ} (hn : 1 ≤ n) (hnq : n ≤ q) {h : ℝ} (hh : 0 ≤ h) :
    ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * h) +
      ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) +
      ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * (Real.log n.factorial + n * (q * h))) ≤
    (mulAddOneFactorialMul n q : ℝ) * (1 + h) := by
  have hm : ((q - n : ℕ) : ℝ) = q - n := Nat.cast_sub hnq
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h6 : (1 : ℝ) ≤ q := by exact_mod_cast hn.trans hnq
  have h8 : (n : ℝ) ≤ q := by exact_mod_cast hnq
  have h9 : (1 : ℝ) ≤ (q : ℝ) ^ n := one_le_pow₀ h6
  have h10 : (1 : ℝ) ≤ n.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hF : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * n.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  set F : ℝ := ((n + 1).factorial : ℝ) with h11
  set Q : ℝ := (q : ℝ) ^ n with h14
  have hC : (mulAddOneFactorialMul n q : ℝ) = 2 * F * (Q * (q : ℝ) ^ 2) := by
    simp only [mulAddOneFactorialMul, h11, h14]
    push_cast
    ring
  have h15 : (n : ℝ) + 1 ≤ F := by rw [hF]; nlinarith
  have h16 : (n : ℝ) ≤ F := by linarith
  have h17 : (n.factorial : ℝ) ≤ F := by rw [hF]; nlinarith
  have h18 : (n : ℝ) * n.factorial ≤ F := by rw [hF]; nlinarith
  have hF0 : 0 ≤ F := by linarith
  have h19 : Real.log ((n : ℝ) * n.factorial) ≤ F := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) * n.factorial)
    linarith
  have h20 : 0 ≤ Real.log ((n : ℝ) * n.factorial) := Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le hn1 h10)
  have h22 : Real.log n.factorial ≤ F := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n.factorial)
    linarith
  have h24 : 0 ≤ Real.log n.factorial := Real.log_nonneg h10
  have hm0 : 0 ≤ ((q - n : ℕ) : ℝ) := Nat.cast_nonneg _
  have h25 : ((q - n : ℕ) : ℝ) ≤ q := by rw [hm]; linarith
  have h26 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have h27 : 0 ≤ (q : ℝ) * h := mul_nonneg (by linarith) hh
  have hQq : (q : ℝ) ≤ Q * (q : ℝ) ^ 2 := by nlinarith
  have h28 : ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * h) ≤ F * (Q * (q : ℝ) ^
      2) * h := by
    have ha : (n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1) ≤ q * ((n : ℝ) + 1) := by
        rw [hm]; nlinarith
    have h29 : (n : ℝ) + 1 ≤ F * Q := by nlinarith
    calc _ ≤ (q * ((n : ℝ) + 1)) * (q * h) := mul_le_mul_of_nonneg_right ha h27
      _ = ((n : ℝ) + 1) * ((q : ℝ) ^ 2 * h) := by ring
      _ ≤ (F * Q) * ((q : ℝ) ^ 2 * h) := mul_le_mul_of_nonneg_right h29 (mul_nonneg (sq_nonneg _)
          hh)
      _ = F * (Q * (q : ℝ) ^ 2) * h := by ring
  have h30 : ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) ≤ F * (Q * (q : ℝ) ^ 2) := by
    calc _ ≤ (q : ℝ) * F := mul_le_mul h25 h19 h20 (by linarith)
      _ = F * q := by ring
      _ ≤ F * (Q * (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hQq hF0
  have h33 : ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * (Real.log n.factorial + n * (q * h))) ≤
      F * (Q * (q : ℝ) ^ 2) + F * (Q * (q : ℝ) ^ 2) * h := by
    have h34 : Real.log n.factorial + n * (q * h) ≤ F + F * (q * h) :=
      add_le_add h22 (mul_le_mul_of_nonneg_right h16 h27)
    have h35 : 0 ≤ Real.log n.factorial + n * (q * h) := add_nonneg h24 (mul_nonneg (by
        linarith) h27)
    calc _ ≤ (q : ℝ) * (Q * (F + F * (q * h))) :=
          mul_le_mul h25 (mul_le_mul_of_nonneg_left h34 (by linarith)) (mul_nonneg (by linarith)
              h35) (by linarith)
      _ = F * (Q * q) + F * (Q * q ^ 2) * h := by ring
      _ ≤ F * (Q * (q : ℝ) ^ 2) + F * (Q * (q : ℝ) ^ 2) * h := by
          have : Q * q ≤ Q * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h26 (by linarith)
          nlinarith
  rw [hC]
  nlinarith

theorem fieldNumber_mulAdd : FieldNumberFieldFin5 mulAddOneFactorialMul := by
  classical
  intro K _ _ n q L hn hnq hgen x hx x2
  have h6 : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have h8 : n ≤ q := le_of_lt hnq
  have h9 : ∀ j, L j ≠ 0 := fun j h => x2 j (by rw [h, zero_dotProduct])
  have x3 : ∑ w : InfinitePlace K, (w.mult : ℝ) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h10 : ∀ s : Fin n → Fin q, Function.Injective s → (Matrix.of fun i j => L (s i)
      j).det ≠ 0 := by
    intro s hs
    have h : IsUnit (Matrix.of fun i j => L (s i) j) :=
      Matrix.linearIndependent_rows_iff_isUnit.mp (hgen s hs)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero
  set E : Finset K := Finset.univ.image x ∪ Finset.univ.image (fun p : Fin q × Fin n => L p.1 p.2) ∪
    Finset.univ.image (fun j => L j ⬝ᵥ x) ∪
    Finset.univ.image (fun (s : Fin n → Fin q) => (Matrix.of fun i j => L (s i) j).det) with hE
  have h11 : (⋃ z ∈ ((E.filter (· ≠ 0) : Finset K) : Set K),
      Function.mulSupport fun v : FinitePlace K => v z).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun z hz =>
      FinitePlace.hasFiniteMulSupport (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
  set U : Finset (FinitePlace K) := h11.toFinset with hU
  have h14 : ∀ z ∈ E, z ≠ 0 → ∀ v, v ∉ U → v z = 1 := by
    intro z hz x4 v fn94
    by_contra h
    exact fn94 (h11.mem_toFinset.mpr
      (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hz, x4⟩)) h))
  have hUx : ∀ i, x i ≠ 0 → ∀ v, v ∉ U → v (x i) = 1 := fun i =>
    h14 _ (by
            rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem x (Finset.mem_univ i)))))
  have h15 : ∀ j i, L j i ≠ 0 → ∀ v, v ∉ U → v (L j i) = 1 := fun j i =>
    h14 _ (by
            rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun p : Fin q × Fin n => L p.1 p.2) (Finset.mem_univ (j, i))))))
  have h16 : ∀ j, ∀ v, v ∉ U → v (L j ⬝ᵥ x) = 1 := fun j =>
    h14 _ (by rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun j => L j ⬝ᵥ x) (Finset.mem_univ j)))) (x2 j)
  have h17 : ∀ s : Fin n → Fin q, (Matrix.of fun i j => L (s i) j).det ≠ 0 → ∀ v, v ∉ U →
      v (Matrix.of fun i j => L (s i) j).det = 1 := fun s =>
    h14 _ (by
      rw [hE]
      exact Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun (s : Fin n → Fin q) => (Matrix.of fun i j => L (s i) j).det)
          (Finset.mem_univ s)))
  have h18 : ∀ {m : ℕ} (y : Fin m → K), y ≠ 0 → ∀ w : InfinitePlace K, 0 < infiniteNorm2 w y := by
    intro m y hy w
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact (InfinitePlace.pos_iff.mpr hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => w (y
        i))) i)
  have h19 : ∀ {m : ℕ} (y : Fin m → K), y ≠ 0 → ∀ v : FinitePlace K, 0 < finiteNorm2 v y := by
    intro m y hy v
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact (FinitePlace.pos_iff.mpr hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => v (y
        i))) i)
  have hxU : ∀ v, v ∉ U → finiteNorm2 v x = 1 := fun v fn94 =>
    finiteNorm2_eq_one hx v fun i h => hUx i h v fn94
  have hLU : ∀ v, v ∉ U → ∀ j, finiteNorm2 v (L j) = 1 := fun v fn94 j =>
    finiteNorm2_eq_one (h9 j) v fun i h => h15 j i h v fn94
  have h20 : ∀ v : FinitePlace K,
      0 ≤ (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := fun v =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
          v.maximalIdeal.ne_bot)))
  have h22 : ∀ v, v ∉ U →
      ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)) = 0 := by
    intro v fn94
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hxU v fn94, hLU v fn94 j, h16 j v fn94]
    norm_num
  set T : Finset (FinitePlace K) := U.filter fun v =>
    (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
      ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)) with hT
  have h24 : sumFinitePlaceMin L x * (Module.finrank ℚ K : ℝ) =
      ∑ v ∈ U, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x))) := by
    unfold sumFinitePlaceMin
    rw [div_mul_cancel₀ _ h6.ne']
    refine finsum_eq_sum_of_support_subset _ fun v fn94 => ?_
    by_contra h
    apply fn94
    show min _ _ = 0
    rw [h22 v fun h' => h (Finset.mem_coe.mpr h'), min_eq_right (h20 v)]
  have h25 : Real.log (prodMemAbsNorm T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal :
      ℝ) := by
    unfold prodMemAbsNorm
    exact Real.log_prod fun v _ => Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
        v.maximalIdeal.ne_bot)
  have h26 : ∑ v ∈ U, ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)) =
      ∑ v ∈ T, ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)) +
        (sumFinitePlaceMin L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (prodMemAbsNorm T)) := by
    rw [h24, h25, Finset.mul_sum]
    have h1 := Finset.sum_filter_add_sum_filter_not U (fun v =>
      (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)))
      (fun v => ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)))
    have h2 := Finset.sum_filter_add_sum_filter_not U (fun v =>
      (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)))
      (fun v => min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x))))
    rw [← hT] at h1 h2
    have h3 : ∑ v ∈ T, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x))) =
        ∑ v ∈ T, (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Finset.sum_congr rfl fun v fn94 => by
        rw [hT] at fn94
        exact min_eq_left (le_of_lt (Finset.mem_filter.mp fn94).2)
    have h4 : ∑ v ∈ U.filter (fun v => ¬ ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm
        v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)))),
        min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
          (∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x))) =
        ∑ v ∈ U.filter (fun v => ¬ ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm
            v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)))),
          ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)) :=
      Finset.sum_congr rfl fun v fn94 => min_eq_right (not_lt.mp (Finset.mem_filter.mp fn94).2)
    linarith
  have h27 : ∀ w : InfinitePlace K, ∃ fr : Fin n → Fin q, Function.Injective fr ∧
      ∀ j, j ∉ Set.range fr → ∀ i, w (L (fr i) ⬝ᵥ x) ≤ w (L j ⬝ᵥ x) := fun w =>
    le_of_exists_fin h8 (fun j => w (L j ⬝ᵥ x))
  have h28 : ∀ v : FinitePlace K, ∃ fr : Fin n → Fin q, Function.Injective fr ∧
      ∀ j, j ∉ Set.range fr → ∀ i, v (L (fr i) ⬝ᵥ x) ≤ v (L j ⬝ᵥ x) := fun v =>
    le_of_exists_fin h8 (fun j => v (L j ⬝ᵥ x))
  choose x5 x6 x7 using h27
  choose x8 x9 x10 using h28
  refine ⟨T, x5, x8, ⟨fun w => hgen _ (x6 w), fun v _ => hgen _ (x9 v)⟩, ?_⟩
  have h29 : ∀ w : InfinitePlace K,
      ∑ j, Real.log (infiniteNorm2 w x * infiniteNorm2 w (L j) / w (L j ⬝ᵥ x)) ≤
        ∑ i, Real.log (infiniteNorm2 w x / w (L (x5 w i) ⬝ᵥ x)) +
          ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
            Real.log (w (Matrix.of fun i j => L (x5 w i) j).det)) := fun w =>
    sum_log_iSup_mul w.1 (fun m => (m : ℝ)) (fun m => Nat.cast_nonneg m)
      (fun t f B hB h => one_sum_mem_le w t f B hB h) hn L x hx x2 (x5 w) (x6 w) (x7 w)
      (InfinitePlace.pos_iff.mpr (h10 _ (x6 w)))
      (mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr (Nat.factorial_pos n)))
  have h30 : ∀ v : FinitePlace K,
      ∑ j, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)) ≤
        ∑ i, Real.log (finiteNorm2 v x / v (L (x8 v i) ⬝ᵥ x)) +
          ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finiteNorm2 v (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) -
            Real.log (v (Matrix.of fun i j => L (x8 v i) j).det)) := fun v =>
    sum_log_iSup_mul v.1 (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (fun t f B hB h => sum_mem_le4 v t f B hB h) hn L x hx x2 (x8 v) (x9 v) (x10 v)
      (FinitePlace.pos_iff.mpr (h10 _ (x9 v))) (mul_pos one_pos one_pos)
  have h33 : Real.log (relativeLogHeight2 x) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x) +
      ∑ v ∈ U, Real.log (finiteNorm2 v x) := log_relativeLogHeight2_eq_sum x U (h18 x hx) (h19 x hx) hxU
  have hG : ∀ j, Real.log (relativeLogHeight2 x) ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x * infiniteNorm2 w (L j) / w (L j ⬝ᵥ x)) +
        ∑ v ∈ U, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)) := by
    intro j
    have hpf := sum_infinitePlace_mult_mul_log_add_sum (x2 j) U (h16 j)
    have hnn := zero_le_sum_infinitePlace (h9 j) U (fun i h v fn94 => h15 j i h v fn94)
    have reflProdCongrDef : ∀ w : InfinitePlace K, Real.log (infiniteNorm2 w x * infiniteNorm2 w (L j) / w (L j ⬝ᵥ x)) =
        Real.log (infiniteNorm2 w x) + Real.log (infiniteNorm2 w (L j)) - Real.log (w (L j ⬝ᵥ x)) := fun w => by
      rw [Real.log_div (mul_pos (h18 x hx w) (h18 (L j) (h9 j) w)).ne'
        (InfinitePlace.pos_iff.mpr (x2 j)).ne', Real.log_mul (h18 x hx w).ne' (h18 (L j) (h9
            j) w).ne']
    have h34 : ∀ v : FinitePlace K, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)) =
        Real.log (finiteNorm2 v x) + Real.log (finiteNorm2 v (L j)) - Real.log (v (L j ⬝ᵥ x)) := fun v => by
      rw [Real.log_div (mul_pos (h19 x hx v) (h19 (L j) (h9 j) v)).ne'
        (FinitePlace.pos_iff.mpr (x2 j)).ne', Real.log_mul (h19 x hx v).ne' (h19 (L j) (h9
            j) v).ne']
    rw [h33]
    simp only [reflProdCongrDef, h34, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  have hA : (q : ℝ) * Real.log (relativeLogHeight2 x) ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, Real.log (infiniteNorm2 w x * infiniteNorm2 w (L j) / w (L j ⬝ᵥ x)) +
        ∑ v ∈ U, ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)) := by
    calc (q : ℝ) * Real.log (relativeLogHeight2 x) = ∑ _j : Fin q, Real.log (relativeLogHeight2 x) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin q, (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x * infiniteNorm2 w (L j) /
          w (L j ⬝ᵥ x)) +
          ∑ v ∈ U, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x))) := Finset.sum_le_sum fun j _
              => hG j
      _ = _ := by
          rw [Finset.sum_add_distrib]
          simp only [Finset.mul_sum]
          congr 1 <;> exact Finset.sum_comm
  have hI2 : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, Real.log (infiniteNorm2 w x * infiniteNorm2 w (L j) / w (L j
      ⬝ᵥ x)) ≤
      ∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm2 w x / w (L (x5 w i) ⬝ᵥ x)) +
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
              Real.log (w (Matrix.of fun i j => L (x5 w i) j).det))) := by
    calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (∑ i, Real.log (infiniteNorm2 w x / w (L (x5 w i) ⬝ᵥ x)) +
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
              Real.log (w (Matrix.of fun i j => L (x5 w i) j).det)))) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [h29 w])
              (Nat.cast_nonneg _)
      _ = _ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [mul_add, Finset.mul_sum]
  have h35 : ∑ v ∈ T, ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)) ≤
      ∑ v ∈ T, ∑ i, Real.log (finiteNorm2 v x / v (L (x8 v i) ⬝ᵥ x)) +
        ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finiteNorm2 v (L
            j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) - Real.log (v (Matrix.of fun i j => L (x8 v
              i) j).det))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => by linarith [h30 v]
  have ha0 : 0 ≤ (n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1) := by positivity
  have h36 : 0 ≤ ((q - n : ℕ) : ℝ) := Nat.cast_nonneg _
  have h37 : ∀ w : InfinitePlace K, -Real.log (w (Matrix.of fun i j => L (x5 w i) j).det) ≤
      ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    intro w
    have h0 := Real.posLog_sub_posLog_inv (x := w (Matrix.of fun i j => L (x5 w i) j).det)
    have h1 := Real.posLog_nonneg (x := w (Matrix.of fun i j => L (x5 w i) j).det)
    have h2 : Real.posLog (w (Matrix.of fun i j => L (x5 w i) j).det)⁻¹ ≤
        ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ :=
      Finset.single_le_sum (f := fun (s : Fin n → Fin q) => Real.posLog (w (Matrix.of fun i j => L
          (s i) j).det)⁻¹)
        (fun s _ => Real.posLog_nonneg) (Finset.mem_univ (x5 w))
    linarith
  have hDF : ∀ v : FinitePlace K, -Real.log (v (Matrix.of fun i j => L (x8 v i) j).det) ≤
      ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    intro v
    have h0 := Real.posLog_sub_posLog_inv (x := v (Matrix.of fun i j => L (x8 v i) j).det)
    have h1 := Real.posLog_nonneg (x := v (Matrix.of fun i j => L (x8 v i) j).det)
    have h2 : Real.posLog (v (Matrix.of fun i j => L (x8 v i) j).det)⁻¹ ≤
        ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ :=
      Finset.single_le_sum (f := fun (s : Fin n → Fin q) => Real.posLog (v (Matrix.of fun i j => L
          (s i) j).det)⁻¹)
        (fun s _ => Real.posLog_nonneg) (Finset.mem_univ (x8 v))
    linarith
  have x11 : ∑ w : InfinitePlace K, (w.mult : ℝ) *
        (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
            Real.log (w (Matrix.of fun i j => L (x5 w i) j).det))) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) *
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j))) +
        ((q - n : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) * Real.log ((n : ℝ) * n.factorial)) +
        ((q - n : ℕ) : ℝ) * ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) *
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) +
              ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹)) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (by linarith [mul_le_mul_of_nonneg_left (h37 w) h36]) (Nat.cast_nonneg _)
      _ = _ := by
          have e : ∀ w : InfinitePlace K, (w.mult : ℝ) *
              (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L
                  j))) +
                ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) +
                  ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹)) =
              ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * ((w.mult : ℝ) * Real.log (max 1 (⨆
                  j, infiniteNorm2 w (L j)))) +
                ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) * (w.mult : ℝ) +
                ((q - n : ℕ) : ℝ) * ((w.mult : ℝ) *
                  ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i)
                      j).det)⁻¹) := fun w => by ring
          rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, x3]
          ring
  have h38 : ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j,
      finiteNorm2 v (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) - Real.log (v (Matrix.of fun i j => L (x8 v
              i) j).det))) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm2 v (L
          j))) +
        ((q - n : ℕ) : ℝ) * ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L
            (s i) j).det)⁻¹ := by
    have h39 : Real.log ((1 : ℝ) * 1) = 0 := by norm_num
    calc _ ≤ ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finiteNorm2
           v (L j))) +
          ((q - n : ℕ) : ℝ) * ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i)
              j).det)⁻¹) :=
          Finset.sum_le_sum fun v _ => by
            rw [h39]; linarith [mul_le_mul_of_nonneg_left (hDF v) h36]
      _ ≤ ∑ v ∈ U, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finiteNorm2 v
          (L j))) +
          ((q - n : ℕ) : ℝ) * ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i)
              j).det)⁻¹) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (by
              rw [hT]; exact Finset.filter_subset _ _) fun v _ _ => ?_
          exact add_nonneg (mul_nonneg ha0 (Real.log_nonneg (le_max_left _ _)))
            (mul_nonneg h36 (Finset.sum_nonneg fun s _ => Real.posLog_nonneg))
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hSM := sum_infinitePlace_mult_mul_log_max_one hn L U h15
  have hP : ∑ w : InfinitePlace K, (w.mult : ℝ) *
        ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
      ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ ≤
      (q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
        n * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j))) +
          ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm2 v (L j))))) := by
    have x12 : ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
        ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ =
        ∑ s : Fin n → Fin q, (∑ w : InfinitePlace K, (w.mult : ℝ) *
          Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
          ∑ v ∈ U, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹) := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.mul_sum]
      congr 1 <;> exact Finset.sum_comm
    rw [x12]
    calc _ ≤ ∑ _s : Fin n → Fin q, ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
          n * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j))) +
            ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm2 v (L j))))) :=
          Finset.sum_le_sum fun s _ => sum_infinitePlace_mult_mul_posLog_eq_gt L s U (h17 s)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]
  obtain ⟨x13, hD0, -, -⟩ := fieldNumber37 K n q L ∅
  have h40 := add_sub_mul_add hn h8 x13
  have h41 : 1 + listHeight2 L ≤ oneAddListHeight2_2 L := by unfold oneAddListHeight2_2; linarith
  have h42 : (0 : ℝ) ≤ mulAddOneFactorialMul n q := Nat.cast_nonneg _
  set x14 := ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j))) with hSI
  set x15 := ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm2 v (L j))) with h43
  have h44 : 0 ≤ x14 + x15 := by
    rw [hSI, h43]
    exact add_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
        (le_max_left _ _)))
      (Finset.sum_nonneg fun v _ => Real.log_nonneg (le_max_left _ _))
  have h45 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h46 : (0 : ℝ) ≤ (q : ℝ) ^ n := by positivity
  have h1 : ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (x14 + x15) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * ((Module.finrank ℚ K : ℝ) * listHeight2 L)) :=
    mul_le_mul_of_nonneg_left hSM ha0
  have h3 : ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
      n * (x14 + x15))) ≤
      ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
        n * (q * ((Module.finrank ℚ K : ℝ) * listHeight2 L)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left hSM h45)) h46) h36
  have h2 := mul_le_mul_of_nonneg_left hP h36
  have h4 := mul_le_mul_of_nonneg_left (h40.trans (mul_le_mul_of_nonneg_left h41 h42)) h6.le
  have h47 : (q : ℝ) * Real.log (relativeLogHeight2 x) ≤
      ((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm2 w x / w (L (x5 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (finiteNorm2 v x / v (L (x8 v i) ⬝ᵥ x))) +
      sumFinitePlaceMin L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (prodMemAbsNorm T) +
      (mulAddOneFactorialMul n q : ℝ) * oneAddListHeight2_2 L * (Module.finrank ℚ K : ℝ) := by
    linarith [hA, h26, hI2, h35, x11, h38, h1, h2, h3, h4]
  have h48 : (Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹ = 1 := mul_inv_cancel₀ h6.ne'
  show (q : ℝ) * (Real.log (relativeLogHeight2 x) / (Module.finrank ℚ K : ℝ)) ≤
    ((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm2 w x / w (L (x5 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (finiteNorm2 v x / v (L (x8 v i) ⬝ᵥ x))) / (Module.finrank ℚ K : ℝ) +
      sumFinitePlaceMin L x - (n.choose 2 : ℝ) * (Real.log (prodMemAbsNorm T) / (Module.finrank ℚ K : ℝ)) +
      (mulAddOneFactorialMul n q : ℝ) * oneAddListHeight2_2 L
  calc (q : ℝ) * (Real.log (relativeLogHeight2 x) / (Module.finrank ℚ K : ℝ)) =
        (q : ℝ) * Real.log (relativeLogHeight2 x) * (Module.finrank ℚ K : ℝ)⁻¹ := by ring
    _ ≤ (((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm2 w x / w (L (x5 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (finiteNorm2 v x / v (L (x8 v i) ⬝ᵥ x))) +
      sumFinitePlaceMin L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (prodMemAbsNorm T) +
      (mulAddOneFactorialMul n q : ℝ) * oneAddListHeight2_2 L * (Module.finrank ℚ K : ℝ)) * (Module.finrank ℚ K : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right h47 (inv_nonneg.mpr h6.le)
    _ = _ := by
        rw [show ∀ a b c e : ℝ, (a + b * (Module.finrank ℚ K : ℝ) - c + e * (Module.finrank ℚ K :
            ℝ)) *
            (Module.finrank ℚ K : ℝ)⁻¹ = a * (Module.finrank ℚ K : ℝ)⁻¹ +
              b * ((Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹) - c * (Module.finrank ℚ
                  K : ℝ)⁻¹ +
              e * ((Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹) from fun a b c e => by
                  ring, h48]
        ring

end ExplicitBounds2.SubspaceTheorem2
