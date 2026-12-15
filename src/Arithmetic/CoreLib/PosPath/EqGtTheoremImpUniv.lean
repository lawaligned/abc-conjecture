module

public import Arithmetic.CoreLib.LeSumTensorProdAllEqEq

@[expose] public section

open Finset

namespace CoreLib.PosPath

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  {M : Type} [Fintype M] [DecidableEq M] {P : Type} (F : ImpZeroImp P)

theorem le30 {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra hab
  have hpos : 0 < a - b := by linarith [not_le.1 hab]
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  have h1 := (div_lt_iff₀ hpos).1 hn
  have h2 := h n
  nlinarith

noncomputable def eqGtTheoremImpUniv (y : V → P) (S : Finset V) : ℝ := F.g fun v : S => y v

theorem eqGt_univ_eq (y : V → P) : eqGtTheoremImpUniv F y univ = F.g y := by
  refine F.eq265 (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨⟨v, mem_univ v⟩, rfl⟩

def sumMemEqGtOne (S : Finset V) (T : M → (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  ∑ m, if ∀ u ∈ S, (z u).2 = m then T m fun v => (z v).1 else 0

theorem sumMem_eq_gt_one {S : Finset V} (hS : S.Nonempty) (T : M → (∀ v, X v) → ℚ) {z : ∀ v, X v × M} {m : M}
    (h : ∀ u ∈ S, (z u).2 = m) : sumMemEqGtOne S T z = T m fun v => (z v).1 := by
  obtain ⟨u, hu⟩ := hS
  rw [sumMemEqGtOne, sum_eq_single m, ite_eq_left h]
  · exact fun m' _ hm' => ite_eq_right fun h' => hm' ((h' u hu).symm.trans (h u hu))
  · exact fun hm => absurd (mem_univ m) hm

theorem sumMem_eq_zero {S : Finset V} (T : M → (∀ v, X v) → ℚ) {z : ∀ v, X v × M} {u v : V} (hu : u ∈ S)
    (fn94 : v ∈ S) (h : (z u).2 ≠ (z v).2) : sumMemEqGtOne S T z = 0 :=
  sum_eq_zero fun _ _ => ite_eq_right fun h' => h ((h' u hu).trans (h' v fn94).symm)

theorem defSum_sumMem_insert_le (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) (q : V) :
    F.val (defSumLogStruct (sumMemEqGtOne (insert q S) T) y) ≤
      F.val (defSumLogStruct (sumMemEqGtOne S T) y) + (eqGtTheoremImpUniv F y (insert q S) - eqGtTheoremImpUniv F y S) * Real.log (Fintype.card M) := by
  have hc : ∀ z : ∀ v, X v × M, sumMemEqGtOne S T z ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 :=
    fun z hz u hu v fn94 => by_contra fun h => hz (sumMem_eq_zero T hu fn94 h)
  refine le_trans (F.eq52 (ExistsImpEq.sub' (fun _ a => (a, a.2)) fun z => ?_) y)
    (F.defSum_eq_gt_mem (sumMemEqGtOne S T) y S hS (fun _ a => a.2) hc q)
  by_cases h : ∀ u ∈ S, (z u).2 = (z q).2
  · rw [ite_eq_left h, sumMem_eq_gt_one hS T h, sumMem_eq_gt_one (insert_nonempty q S) T (m := (z q).2)]
    exact forall_mem_insert .. |>.2 ⟨rfl, h⟩
  · rw [ite_eq_right h]
    obtain ⟨u, hu, x2⟩ : ∃ u ∈ S, (z u).2 ≠ (z q).2 := by simpa using h
    exact sumMem_eq_zero T (mem_insert_of_mem hu) (mem_insert_self q S) x2

theorem defSum_sumMem_union_le (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) (B : Finset V) :
    F.val (defSumLogStruct (sumMemEqGtOne (B ∪ S) T) y) ≤
      F.val (defSumLogStruct (sumMemEqGtOne S T) y) + (eqGtTheoremImpUniv F y (B ∪ S) - eqGtTheoremImpUniv F y S) * Real.log (Fintype.card M) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert q B _ ih =>
    have := defSum_sumMem_insert_le F T y (hS.mono (subset_union_right (s₁ := B))) q
    rw [insert_union]
    linarith

theorem existsImp_tensorProd_allEq_eq_perm_univ_aux [Nonempty V] (T : M → (∀ v, X v) → ℚ) :
    ExistsImpEq (tensorProd (allEq (A := Equiv.Perm M) univ) (aux3 (X := fun _ : M => X) T))
      (aux3 (X := fun (_ : M) v => X v × M) fun _ => sumMemEqGtOne univ T) := by
  refine ExistsImpEq.sub' (fun _ a i => (a.2 (a.1 i), a.1 i)) fun z => ?_
  obtain ⟨o⟩ := ‹Nonempty V›
  simp only [tensorProd, aux3, allEq]
  by_cases h : ∀ u ∈ (univ : Finset V), ∀ v ∈ (univ : Finset V), (z u).1 = (z v).1
  · have hσ : ∀ v, (z v).1 = (z o).1 := fun v => h v (mem_univ v) o (mem_univ o)
    rw [ite_eq_left h, one_mul, ← Equiv.prod_comp (z o).1]
    refine prod_congr rfl fun i _ => ?_
    rw [sumMem_eq_gt_one univ_nonempty T (m := (z o).1 i) fun u _ => by rw [hσ u]]
    simp only [hσ]
  · rw [ite_eq_right h, zero_mul]
    obtain ⟨u, v, i, x2⟩ : ∃ u v i, (z u).1 i ≠ (z v).1 i := by simpa [Equiv.ext_iff] using h
    exact (prod_eq_zero (mem_univ i) (sumMem_eq_zero T (mem_univ u) (mem_univ v) x2)).symm

theorem mul_log_sub_le_log (N : ℕ) : N * Real.log N - N ≤ Real.log N.factorial := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have h := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp (N : ℝ) hpos.le N)
  rw [Real.log_div (by positivity) hfac.ne', Real.log_pow, Real.log_exp] at h
  linarith

theorem add_mul_log_card [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (defSumLogStruct (T m) y)) :
    s + F.g y * (Real.log (Fintype.card M) - 1) ≤ F.val (defSumLogStruct (sumMemEqGtOne univ T) y) := by
  have hT : ∀ m, T m ≠ 0 := fun m => (h m).1
  have hD : sumMemEqGtOne univ T ≠ 0 := by
    obtain ⟨m⟩ := ‹Nonempty M›
    exact (ExistsImpEq.sub' (S := T m) (fun _ a => (a, m)) fun z =>
      (sumMem_eq_gt_one univ_nonempty T (z := fun v => (z v, m)) fun _ _ => rfl).symm).ne_zero14 (hT m)
  have h1 := F.eq52 (existsImp_tensorProd_allEq_eq_perm_univ_aux T) y
  rw [F.mul _ _ y (allEq_eq_ne_zero _) (aux_ne_zero hT), F.twistBy, F.aux3 _ hT, F.aux3 _ fun _ => hD,
    Fintype.card_perm, sum_const, card_univ, nsmul_eq_mul] at h1
  have h2 : Fintype.card M * s ≤ ∑ m, F.val (defSumLogStruct (T m) y) := by
    simpa using card_nsmul_le_sum univ (fun m => F.val (defSumLogStruct (T m) y)) s fun m _ => (h m).2
  have h3 := mul_le_mul_of_nonneg_left (mul_log_sub_le_log (Fintype.card M)) (F.zero_le8 y)
  have hN : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hN
  linarith

theorem existsImp_sumMem_univ_fin [Nonempty V] (T : M → (∀ v, X v) → ℚ) (n : ℕ) :
    ExistsImpEq (sumMemEqGtOne univ fun w : Fin n → M => aux3 (X := fun _ : Fin n => X) fun i => T (w i))
      (powerOf n (sumMemEqGtOne univ T)) := by
  refine ExistsImpEq.sub' (fun _ a i => (a.1 i, a.2 i)) fun z => ?_
  obtain ⟨o⟩ := ‹Nonempty V›
  by_cases h : ∀ u, (z u).2 = (z o).2
  · rw [sumMem_eq_gt_one univ_nonempty _ fun u _ => h u]
    exact prod_congr rfl fun i _ =>
      (sumMem_eq_gt_one univ_nonempty T (z := fun v => ((z v).1 i, (z v).2 i)) fun u _ => congrFun (h u) i).symm
  · obtain ⟨u, hu⟩ := not_forall.1 h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    rw [sumMem_eq_zero _ (mem_univ u) (mem_univ o) hu]
    exact (prod_eq_zero (mem_univ i) (sumMem_eq_zero T (mem_univ u) (mem_univ o) hi)).symm

theorem add_mul_log_card_le_defSum_sumMem [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (defSumLogStruct (T m) y)) :
    s + F.g y * Real.log (Fintype.card M) ≤ F.val (defSumLogStruct (sumMemEqGtOne univ T) y) := by
  refine le30 (c := F.g y) fun n => ?_
  have hT : ∀ m, T m ≠ 0 := fun m => (h m).1
  have h1 := add_mul_log_card F (fun w : Fin n → M => aux3 (X := fun _ : Fin n => X) fun i => T (w i)) y
    (s := n * s) fun w => ⟨aux_ne_zero fun i => hT (w i), by
      rw [F.aux3 _ fun i => hT (w i)]
      simpa using card_nsmul_le_sum univ (fun i => F.val (defSumLogStruct (T (w i)) y)) s fun i _ => (h (w i)).2⟩
  have h2 := F.eq52 (existsImp_sumMem_univ_fin T n) y
  rw [F.pow] at h2
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith

theorem add_eqGt_mul_log [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (defSumLogStruct (T m) y)) :
    s + eqGtTheoremImpUniv F y S * Real.log (Fintype.card M) ≤ F.val (defSumLogStruct (sumMemEqGtOne S T) y) := by
  have : Nonempty V := ⟨hS.choose⟩
  have h1 := add_mul_log_card_le_defSum_sumMem F T y h
  have h2 := defSum_sumMem_union_le F T y hS univ
  rw [union_eq_left.2 (subset_univ S), eqGt_univ_eq] at h2
  linarith

end CoreLib.PosPath
