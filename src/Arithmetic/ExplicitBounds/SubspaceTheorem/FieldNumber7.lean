import Arithmetic.Roth.Subspace.Kappa3
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem add_one_mul_log {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ r, 0 < f r)
    (k : Fin (n + 1)) {a c : ℝ} (hc : 0 < c) (ha : f k ≤ c * a) :
    ((n : ℝ) + 1) * Real.log (f k) - ∑ r, Real.log (f r) - n * Real.log c ≤
      ∑ i : Fin n, Real.log (a / f (k.succAbove i)) := by
  have ha0 : 0 < a := pos_of_mul_pos_right ((hf k).trans_le ha) hc.le
  have h6 : Real.log (f k) ≤ Real.log c + Real.log a := by
    rw [← Real.log_mul hc.ne' ha0.ne']
    exact Real.log_le_log (hf k) ha
  have hsplit : ∑ r, Real.log (f r) = Real.log (f k) + ∑ i : Fin n, Real.log (f (k.succAbove i)) :=
    Fin.sum_univ_succAbove _ k
  have x2 : ∑ i : Fin n, Real.log (a / f (k.succAbove i)) =
      n * Real.log a - ∑ i : Fin n, Real.log (f (k.succAbove i)) := by
    rw [Finset.sum_congr rfl fun i _ => Real.log_div ha0.ne' (hf (k.succAbove i)).ne',
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [x2, hsplit]
  nlinarith [mul_le_mul_of_nonneg_left h6 hn]

omit [NumberField K] in
private theorem linearIndependent_eq_gt_eqZero (n : ℕ) (k : Fin (n + 1)) :
    LinearIndependent K fun i => eqZeroOrEqSucc (K := K) n (k.succAbove i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨G, h6, h8⟩ : ∃ G : Fin (n + 1) → K, G k = 0 ∧ ∀ i, G (k.succAbove i) = g i :=
    ⟨Fin.insertNth k 0 g, Fin.insertNth_apply_same _ _ _, Fin.insertNth_apply_succAbove _ _ _⟩
  have hsum : ∑ r, G r • eqZeroOrEqSucc (K := K) n r = 0 := by
    rw [Fin.sum_univ_succAbove _ k, h6, zero_smul, zero_add]
    simpa only [h8] using hg
  have h9 : ∀ j : Fin n, G 0 + G j.succ = 0 := by
    intro j
    have h := congrFun hsum j
    simpa [Finset.sum_apply, eqZeroOrEqSucc, Fin.sum_univ_succ, Fin.succ_ne_zero, Fin.succ_inj] using h
  have h0 : G 0 = 0 := by
    by_cases hk : k = 0
    · exact hk ▸ h6
    · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hk
      have := h9 s
      rw [h6, add_zero] at this
      exact this
  have hG : ∀ r, G r = 0 := by
    intro r
    refine Fin.cases h0 (fun j => ?_) r
    have := h9 j
    rw [h0, zero_add] at this
    exact this
  intro i
  rw [← h8 i]
  exact hG _

omit [NumberField K] in
private theorem eqZero_fin_eq_gt_succ_eq_zero {n : ℕ} (x : Fin (n + 1) → K) (hx : ∑ i, x i = 0)
    (r : Fin (n + 1)) :
    eqZeroOrEqSucc n r ⬝ᵥ (fun j : Fin n => x j.succ) = if r = 0 then -x 0 else x r := by
  rw [Fin.sum_univ_succ] at hx
  refine Fin.cases ?_ (fun s => ?_) r
  · simp [dotProduct, eqZeroOrEqSucc]
    linear_combination hx
  · simp [dotProduct, eqZeroOrEqSucc, Fin.succ_ne_zero, Fin.succ_inj]

theorem fieldNumber25 : FieldNumberFieldLeImpFin := by
  classical
  intro K _ _ n hn x hsum x2
  have hx0 : ∀ r, x r ≠ 0 := by
    intro r
    have h := x2 {r} (Finset.singleton_nonempty r) (by
      intro h
      have := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
      omega)
    simpa using h
  have h6 := eqZero_fin_eq_gt_succ_eq_zero x hsum
  have h8 : ∀ (w : InfinitePlace K) r,
      w (eqZeroOrEqSucc n r ⬝ᵥ (fun j : Fin n => x j.succ)) = w (x r) := by
    intro w r
    rw [h6 r]
    split_ifs with h
    · rw [h, InfinitePlace.coe_apply, InfinitePlace.coe_apply, AbsoluteValue.map_neg]
    · rfl
  have h9 : ∀ (v : FinitePlace K) r,
      v (eqZeroOrEqSucc n r ⬝ᵥ (fun j : Fin n => x j.succ)) = v (x r) := by
    intro v r
    rw [h6 r]
    split_ifs with h
    · rw [h, FinitePlace.coe_apply, FinitePlace.coe_apply, AbsoluteValue.map_neg]
    · rfl
  have h10 : x 0 = -∑ j : Fin n, x j.succ := by
    rw [Fin.sum_univ_succ] at hsum
    linear_combination hsum
  have h11 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h14 : ∀ w : InfinitePlace K, ∃ k, w (x k) = infiniteNorm2 w x := fun w => exists_eq_ciSup_of_finite
  have h15 : ∀ v : FinitePlace K, ∃ k, v (x k) = finiteNorm2 v x := fun v => exists_eq_ciSup_of_finite
  choose x3 h14 using h14
  choose x4 h15 using h15
  have h16 : ∀ w : InfinitePlace K, 0 < infiniteNorm2 w x := fun w => by
    rw [← h14 w]; exact InfinitePlace.pos_iff.mpr (hx0 _)
  have h17 : ∀ v : FinitePlace K, 0 < finiteNorm2 v x := fun v => by
    rw [← h15 v]; exact FinitePlace.pos_iff.mpr (hx0 _)
  have frobLimit : ∀ w : InfinitePlace K, infiniteNorm2 w x ≤ n * infiniteNorm2 w (fun j : Fin n => x j.succ) := by
    intro w
    have hy : ∀ j : Fin n, w (x j.succ) ≤ infiniteNorm2 w (fun j : Fin n => x j.succ) := fun j =>
      le_ciSup (Finite.bddAbove_range (fun j : Fin n => w (x j.succ))) j
    have hy0 : 0 ≤ infiniteNorm2 w (fun j : Fin n => x j.succ) :=
      (apply_nonneg w _).trans (hy ⟨0, by omega⟩)
    change (⨆ i, w (x i)) ≤ _
    refine ciSup_le fun r => ?_
    refine Fin.cases ?_ (fun s => ?_) r
    · change w (x 0) ≤ _
      rw [h10, InfinitePlace.coe_apply, AbsoluteValue.map_neg]
      refine (AbsoluteValue.sum_le _ _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => hy j).trans ?_
      simp
    · exact (hy s).trans (le_mul_of_one_le_left hy0 hn1)
  have eqPtPointOfDef : ∀ v : FinitePlace K, finiteNorm2 v x ≤ 1 * finiteNorm2 v (fun j : Fin n => x j.succ) := by
    intro v
    rw [one_mul]
    have hy : ∀ j : Fin n, v (x j.succ) ≤ finiteNorm2 v (fun j : Fin n => x j.succ) := fun j =>
      le_ciSup (Finite.bddAbove_range (fun j : Fin n => v (x j.succ))) j
    have hy0 : 0 ≤ finiteNorm2 v (fun j : Fin n => x j.succ) :=
      (apply_nonneg v _).trans (hy ⟨0, by omega⟩)
    change (⨆ i, v (x i)) ≤ _
    refine ciSup_le fun r => ?_
    refine Fin.cases ?_ (fun s => hy s) r
    change v (x 0) ≤ _
    rw [h10, FinitePlace.coe_apply, AbsoluteValue.map_neg, ← FinitePlace.coe_apply]
    exact Finset.sum_induction _ (fun z => v z ≤ finiteNorm2 v (fun j : Fin n => x j.succ))
      (fun a b ha hb => (FinitePlace.add_le v a b).trans (max_le ha hb)) (by simpa using hy0)
      (fun j _ => hy j)
  have hU : (⋃ r, Function.mulSupport fun v : FinitePlace K => v (x r)).Finite :=
    Set.finite_iUnion fun r => FinitePlace.hasFiniteMulSupport (hx0 r)
  set U := hU.toFinset
  have h18 : ∀ r, Function.mulSupport (fun v : FinitePlace K => v (x r)) ⊆ (U : Set (FinitePlace
      K)) :=
    fun r v fn94 => Finset.mem_coe.mpr (hU.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨r, fn94⟩))
  have h19 : ∀ v, v ∉ U → ∀ r, v (x r) = 1 := by
    intro v fn94 r
    by_contra h
    exact fn94 (Finset.mem_coe.mp (h18 r (Function.mem_mulSupport.mpr h)))
  set P : FinitePlace K → Prop := fun v => ∃ i j, v (x i) ≠ v (x j) with h20
  have h22 : ∀ v, ¬ P v → ∀ r, finiteNorm2 v x = v (x r) := by
    intro v fn94 r
    simp only [h20, not_exists, not_not] at fn94
    unfold finiteNorm2
    rw [show (fun i => v (x i)) = fun _ => v (x r) from funext fun i => fn94 i r]
    exact ciSup_const
  have h24 : ∀ v, P v → v ∈ U := by
    intro v fn94
    by_contra h
    obtain ⟨i, j, hij⟩ := fn94
    exact hij (by rw [h19 v h i, h19 v h j])
  set T := U.filter P with h25
  refine ⟨T, fun w => (x3 w).succAbove, fun v => (x4 v).succAbove,
    And.intro (fun w => linearIndependent_eq_gt_eqZero n _)
      (fun v _ => linearIndependent_eq_gt_eqZero n _), ?_, ?_⟩
  ·
    unfold prodMemAbsNorm sumFinitePlaceExists
    congr 1
    rw [Real.log_prod fun v _ => Nat.cast_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)]
    rw [finsum_eq_sum_of_support_subset (s := U), h25, Finset.sum_filter]
    intro v fn94
    rw [Function.mem_support] at fn94
    refine Finset.mem_coe.mpr (h24 v ?_)
    by_contra h
    exact fn94 (if_neg h)
  ·
    set d : ℝ := (Module.finrank ℚ K : ℝ) with hd
    have h26 : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
    have x5 : ∑ w : InfinitePlace K, (w.mult : ℝ) = d := by
      rw [hd]; exact_mod_cast InfinitePlace.sum_mult_eq
    have h27 : Function.mulSupport (fun v : FinitePlace K => finiteNorm2 v x) ⊆ (U : Set (FinitePlace
        K)) := by
      intro v fn94
      by_contra h
      apply Function.mem_mulSupport.mp fn94
      have hP : ¬ P v := fun hp => h (Finset.mem_coe.mpr (h24 v hp))
      rw [h22 v hP 0, h19 v (fun h' => h (Finset.mem_coe.mpr h')) 0]
    have h28 : Real.log (relativeLogHeight2 x) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x) +
        ∑ v ∈ U, Real.log (finiteNorm2 v x) := by
      unfold relativeLogHeight2
      rw [finprod_eq_prod_of_mulSupport_subset _ h27]
      rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => (pow_pos (h16 w) _).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ => (h17 v).ne'),
        Real.log_prod fun w _ => (pow_pos (h16 w) _).ne', Real.log_prod fun v _ => (h17
            v).ne']
      simp only [Real.log_pow]
    have hpf : ∀ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
        ∑ v ∈ U, Real.log (v (x r)) = 0 := by
      intro r
      have h := prod_abs_eq_one (hx0 r)
      rw [finprod_eq_prod_of_mulSupport_subset _ (h18 r)] at h
      have h' := congrArg Real.log h
      rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ =>
          (pow_pos (InfinitePlace.pos_iff.mpr (hx0 r)) _).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ => (FinitePlace.pos_iff.mpr (hx0 r)).ne'),
        Real.log_prod fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr (hx0 r)) _).ne',
        Real.log_prod fun v _ => (FinitePlace.pos_iff.mpr (hx0 r)).ne'] at h'
      simpa only [Real.log_pow] using h'
    set e : ℝ := ∑ v ∈ U.filter (fun v => ¬ P v), Real.log (finiteNorm2 v x) with he
    have h29 : ∑ v ∈ U, Real.log (finiteNorm2 v x) = ∑ v ∈ T, Real.log (finiteNorm2 v x) + e := by
      rw [he, h25, Finset.sum_filter_add_sum_filter_not]
    have h30 : ∀ r, ∑ v ∈ U, Real.log (v (x r)) = ∑ v ∈ T, Real.log (v (x r)) + e := by
      intro r
      rw [← Finset.sum_filter_add_sum_filter_not U P, he, ← h25]
      congr 1
      exact Finset.sum_congr rfl fun v fn94 => by rw [h22 v (Finset.mem_filter.mp fn94).2 r]
    have hA : ∀ w : InfinitePlace K, ((n : ℝ) + 1) * Real.log (infiniteNorm2 w x) -
        ∑ r, Real.log (w (x r)) - n * Real.log n ≤
        ∑ i : Fin n, Real.log (infiniteNorm2 w (fun j : Fin n => x j.succ) /
          w (eqZeroOrEqSucc n ((x3 w).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      intro w
      simp only [h8]
      rw [← h14 w]
      exact add_one_mul_log (fun r => w (x r)) (fun r => InfinitePlace.pos_iff.mpr (hx0 r))
        (x3 w) h11 (by show w (x (x3 w)) ≤ _; rw [h14 w]; exact frobLimit w)
    have hB : ∀ v : FinitePlace K, ((n : ℝ) + 1) * Real.log (finiteNorm2 v x) - ∑ r, Real.log (v (x r)) ≤
        ∑ i : Fin n, Real.log (finiteNorm2 v (fun j : Fin n => x j.succ) /
          v (eqZeroOrEqSucc n ((x4 v).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      intro v
      simp only [h9]
      rw [← h15 v]
      have := add_one_mul_log (fun r => v (x r)) (fun r => FinitePlace.pos_iff.mpr (hx0 r))
        (x4 v) one_pos (by show v (x (x4 v)) ≤ _; rw [h15 v]; exact eqPtPointOfDef v)
      simpa only [Real.log_one, mul_zero, sub_zero] using this
    have x6 : ((n : ℝ) + 1) * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x) -
        ∑ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) - d * (n * Real.log n) ≤
        ∑ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) *
          Real.log (infiniteNorm2 w (fun j : Fin n => x j.succ) /
            w (eqZeroOrEqSucc n ((x3 w).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      have hle := Finset.sum_le_sum fun (w : InfinitePlace K) (_ : w ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hA w) (Nat.cast_nonneg (w.mult))
      refine le_of_eq_of_le ?_ (hle.trans_eq (Finset.sum_congr rfl fun w _ => by
          rw [Finset.mul_sum]))
      rw [← x5, Finset.mul_sum, Finset.sum_comm, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.mul_sum]
      ring
    have h33 : ((n : ℝ) + 1) * ∑ v ∈ T, Real.log (finiteNorm2 v x) - ∑ r, ∑ v ∈ T, Real.log (v (x r)) ≤
        ∑ v ∈ T, ∑ i : Fin n, Real.log (finiteNorm2 v (fun j : Fin n => x j.succ) /
          v (eqZeroOrEqSucc n ((x4 v).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      refine le_of_eq_of_le ?_ (Finset.sum_le_sum fun v (_ : v ∈ T) => hB v)
      rw [Finset.mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
    have x7 : ∑ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
        ∑ r, ∑ v ∈ T, Real.log (v (x r)) = -(((n : ℝ) + 1) * e) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
          ∑ v ∈ T, Real.log (v (x r)) = -e := fun r => by linarith [hpf r, h30 r]
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    unfold sumInfinitePlaceSum affineHeight2
    beta_reduce
    rw [← hd, le_div_iff₀ h26]
    have hgoal : (((n : ℝ) + 1) * (Real.log (relativeLogHeight2 x) / d) - n * Real.log n) * d =
        ((n : ℝ) + 1) * Real.log (relativeLogHeight2 x) - d * (n * Real.log n) := by
      first | (field_simp; ring) | field_simp
    rw [hgoal, h28, h29]
    linarith [x6, h33, x7]

end ExplicitBounds2.SubspaceTheorem2
