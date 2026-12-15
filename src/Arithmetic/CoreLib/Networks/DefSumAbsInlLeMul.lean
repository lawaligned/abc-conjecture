module

public import Arithmetic.CoreLib.Networks.LogAbsEq

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace CoreLib.Networks.NSFn3
open Flat (halfPerimeter)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

private def fn131 (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (s : ℝ) : ℝ := ⨆ e, if s ≤ ξ e then logAbsExists T (.inr e) else 0

theorem zero_le_logAbs (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ logAbsExists T v := Real.log_natCast_nonneg _

private theorem zero_le27 (s : ℝ) : 0 ≤ fn131 T ξ s :=
  Real.iSup_nonneg fun e => by split_ifs; exacts [zero_le_logAbs T _, le_rfl]

private theorem antitone2 : Antitone (fn131 T ξ) := fun s s' h =>
  ciSup_mono (Finite.bddAbove_range _) fun e => by
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h.trans h1) h2, zero_le_logAbs T _, le_rfl]

private theorem logAbs_inr_le {s : ℝ} {e : E} (h : s ≤ ξ e) : logAbsExists T (.inr e) ≤ fn131 T ξ s :=
  le_trans (ite_eq_left h).ge (le_ciSup (f := fun e => if s ≤ ξ e then logAbsExists T (.inr e) else 0)
    (Finite.bddAbove_range _) e)

private theorem integral_zero_add_sub {m : ℝ} {e : E} (h : m ≤ ξ e) :
    (∫ s in (0 : ℝ)..m, fn131 T ξ s) + (ξ e - m) * logAbsExists T (.inr e) ≤ ∫ s in (0 : ℝ)..ξ e, fn131 T ξ s := by
  have h1 := intervalIntegral.integral_mono_on h (intervalIntegrable_const (μ := MeasureTheory.volume))
    (antitone2 (T := T) (ξ := ξ)).intervalIntegrable fun s hs => logAbs_inr_le hs.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) (c := ξ e) antitone2.intervalIntegrable
    antitone2.intervalIntegrable]
  linarith

private theorem integral_zero_div_le (hξ : ∀ e, ξ e ≤ Y) {m : ℝ} (h0 : 0 ≤ m) (hm : m ≤ Y) :
    (∫ s in (0 : ℝ)..m, fn131 T ξ s) / 2 ≤ integralIoiZero T ξ := by
  have h1 : ∫ s in Set.Ioi (0 : ℝ), fn131 T ξ s = ∫ s in (0 : ℝ)..Y, fn131 T ξ s := by
    rw [intervalIntegral.integral_of_le (h0.trans hm)]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun s hs => ?_
    have hs' : Y < s := lt_of_not_ge fun h => hs.2 ⟨hs.1, h⟩
    simp [fn131, fun e => ((hξ e).trans_lt hs').not_ge]
  have h2 : 0 ≤ ∫ s in m..Y, fn131 T ξ s := intervalIntegral.integral_nonneg hm fun s _ => zero_le27 s
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) antitone2.intervalIntegrable
    antitone2.intervalIntegrable] at h1
  have h3 : integralIoiZero T ξ = (∫ s in Set.Ioi (0 : ℝ), fn131 T ξ s) / 2 := rfl
  linarith

theorem halfPerimeter_zero_eq_add {L : ℝ} (hL : 0 ≤ L) (m : ℝ) :
    halfPerimeter ![0, !₂[0, L], !₂[m, 0]] = (L + |m| + √(L ^ 2 + m ^ 2)) / 2 := by
  rw [halfPerimeter_eq_dist_add]
  simp [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_of_nonneg hL, add_comm, add_left_comm,
    add_assoc]

private theorem zero_plane_mem_convexHull {L m m' : ℝ} (h0 : 0 ≤ m) (h : m ≤ m') :
    (!₂[m, 0] : Plane) ∈ convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : Plane)]) := by
  have e : (!₂[m, 0] : Plane) = (m / m') • !₂[m', 0] := by
    have : m / m' * m' = m := div_mul_cancel_of_imp fun h' => le_antisymm (h' ▸ h) h0
    ext i
    fin_cases i <;> simp [this]
  rw [e]
  exact (convex_convexHull ℝ _).smul_mem_of_zero_mem (subset_convexHull ℝ _ (Set.mem_range_self (0 : Fin 3)))
    (subset_convexHull ℝ _ (Set.mem_range_self (2 : Fin 3)))
    ⟨div_nonneg h0 (h0.trans h), div_le_one_of_le₀ h (h0.trans h)⟩

private def absInlFalse2 (T : (∀ v, X v) → ℚ) (D : Finset E) : Bool ⊕ E → Setoid (NeZeroImp T)
  | .inl false => fn203 T (.inl false)
  | .inl true => ⊥
  | .inr e => if e ∈ D then fn203 T (.inr e) else ⊤

private theorem eqGt_absInl_empty_le (G : Flat) {L : ℝ} (hL : 0 ≤ L) :
    eqGtDefImpSetoid G (fn22 T) (absInlFalse ξ L) (absInlFalse2 T ∅) ≤ logAbsExists T (.inl false) * L := by
  let κ : Bool ⊕ E → Setoid (NeZeroImp T) := fun v => if v = .inl true then ⊥ else ⊤
  have h0 := eqGt_le_zero G (fn22 T) (absInlFalse ξ L) (κ := κ) (.inl true) fun p hp => ite_eq_right hp
  have tell := eqGt_le_eqGt_add_union_sub_mul G (fn22 T) (absInlFalse ξ L) (κ := κ) (σ := fn203 T (.inl false))
    (singleton_nonempty (.inl true)) (by simp [κ]) {.inl false}
  have aux15 := eqGt_le_eqGt5 G (fn22 T) (absInlFalse ξ L) (κ := fn137 κ {.inl false} (fn203 T (.inl false)))
    (κ' := absInlFalse2 T ∅) (by rintro ((_ | _) | e) <;> simp [fn137, κ, absInlFalse2])
  have h1 : fn269 (absInlFalse ξ L) ({.inl false} ∪ {.inl true}) ≤ halfPerimeter ![0, !₂[0, L], !₂[0, 0]] :=
    le_halfPerimeter2 fun p hp => subset_convexHull ℝ _ <| by
      rcases mem_union.1 hp with hp | hp <;> rw [mem_singleton.1 hp]
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have h2 : 0 ≤ fn269 (absInlFalse ξ L) {.inl true} := halfPerimeter_eq_gt_eq _ _ ▸ zero_le_halfPerimeter _
  rw [halfPerimeter_zero_eq_add hL, abs_zero, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq hL] at h1
  rw [← logAbs_eq] at tell
  nlinarith [zero_le_logAbs T (.inl false)]

private theorem eqGt_absInl_insert_le (h : NeZeroLe T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L) (D : Finset E) (e : E)
    {u : Bool ⊕ E} {m : ℝ} (hu : absInlFalse ξ L u = !₂[m, 0]) (h0 : 0 ≤ m) (hm : m ≤ ξ e)
    (h6 : absInlFalse2 T D u ≤ fn203 T (.inr e)) :
    eqGtDefImpSetoid G (fn22 T) (absInlFalse ξ L) (absInlFalse2 T (insert e D)) ≤ eqGtDefImpSetoid G (fn22 T) (absInlFalse ξ L) (absInlFalse2 T D) +
      ((ξ e - m) + (√(L ^ 2 + ξ e ^ 2) - √(L ^ 2 + m ^ 2))) / 2 * logAbsExists T (.inr e) := by
  have tell := eqGt_le_eqGt_add_union_sub_mul G (fn22 T) (absInlFalse ξ L) (κ := absInlFalse2 T D) (σ := fn203 T (.inr e))
    (S := {.inl false, .inl true, u}) (insert_nonempty ..) (fun p hp => by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      exacts [inl_false_le_inr h e, bot_le, h6]) {.inr e}
  have aux15 := eqGt_le_eqGt5 G (fn22 T) (absInlFalse ξ L) (κ := fn137 (absInlFalse2 T D) {.inr e} (fn203 T (.inr e)))
    (κ' := absInlFalse2 T (insert e D)) <| by
      rintro ((_ | _) | e')
      · simp [fn137, absInlFalse2]
      · simp [fn137, absInlFalse2]
      · by_cases he : e' = e <;> simp [fn137, absInlFalse2, he]
  have h1 : fn269 (absInlFalse ξ L) ({.inr e} ∪ {.inl false, .inl true, u}) ≤ halfPerimeter ![0, !₂[0, L], !₂[ξ e, 0]] :=
    le_halfPerimeter2 fun p hp => by
      simp only [mem_union, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [subset_convexHull ℝ _ ⟨2, rfl⟩, subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩,
        hu ▸ zero_plane_mem_convexHull h0 hm]
  have h2 : halfPerimeter ![0, !₂[0, L], !₂[m, 0]] ≤ fn269 (absInlFalse ξ L) {.inl false, .inl true, u} :=
    halfPerimeter_le fun i => by
      fin_cases i
      exacts [⟨.inl false, by simp, rfl⟩, ⟨.inl true, by simp, rfl⟩, ⟨u, by simp, hu⟩]
  rw [halfPerimeter_zero_eq_add hL, abs_of_nonneg (h0.trans hm)] at h1
  rw [halfPerimeter_zero_eq_add hL, abs_of_nonneg h0] at h2
  rw [← logAbs_eq] at tell
  nlinarith [zero_le_logAbs T (.inr e)]

theorem logAbs_inr_le_logAbs (h : NeZeroLe T ξ Y Γ ρ) (e : E) : logAbsExists T (.inr e) ≤ logAbsExists T (.inl false) := by
  rw [logAbs_eq, logAbs_eq]
  exact le87 (inl_false_le_inr h e)

private theorem absInl_eq_zero_and (h : NeZeroLe T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L) (D : Finset E) :
    ∃ (u : Bool ⊕ E) (m : ℝ), absInlFalse ξ L u = !₂[m, 0] ∧ 0 ≤ m ∧ m ≤ Y ∧
      (∀ e, (∀ e' ∈ D, ξ e' ≤ ξ e) → m ≤ ξ e ∧ absInlFalse2 T D u ≤ fn203 T (.inr e)) ∧
      eqGtDefImpSetoid G (fn22 T) (absInlFalse ξ L) (absInlFalse2 T D) ≤
        logAbsExists T (.inl false) * (L + √(L ^ 2 + m ^ 2)) / 2 + (∫ s in (0 : ℝ)..m, fn131 T ξ s) / 2 := by
  induction D using Finset.induction_on_max_value ξ with
  | empty =>
    refine ⟨.inl false, 0, by ext i; fin_cases i <;> rfl, le_rfl, h.zeroLe4,
      fun e _ => ⟨(h.range e).1, inl_false_le_inr h e⟩, ?_⟩
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hL, intervalIntegral.integral_same]
    linarith [eqGt_absInl_empty_le (T := T) (ξ := ξ) G hL]
  | insert e D _ hmax ih =>
    obtain ⟨u, m, hu, h0, -, hnext, ih⟩ := ih
    obtain ⟨hm, h6⟩ := hnext e hmax
    refine ⟨.inr e, ξ e, rfl, (h.range e).1, (h.range e).2, fun e' x2 => ?_, ?_⟩
    · have hee' := x2 e (mem_insert_self ..)
      exact ⟨hee', by simpa [absInlFalse2] using inr_le_inr h hee'⟩
    · have hs : √(L ^ 2 + m ^ 2) ≤ √(L ^ 2 + ξ e ^ 2) := by gcongr
      nlinarith [eqGt_absInl_insert_le h G hL D e hu h0 hm h6, integral_zero_add_sub (T := T) hm,
        mul_le_mul_of_nonneg_left (logAbs_inr_le_logAbs h e) (sub_nonneg.2 hs)]

theorem defSum_absInl_le_mul (h : NeZeroLe T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 < L) :
    G.val (defSumLogStruct T (absInlFalse ξ L)) ≤
      L * logAbsExists T (.inl false) + integralIoiZero T ξ + logAbsExists T (.inl false) * Y ^ 2 / (4 * L) := by
  obtain ⟨u, m, -, h0, hY, -, hle⟩ := absInl_eq_zero_and h G hL.le univ
  have aux15 := eqGt_le_eqGt5 G (fn22 T) (absInlFalse ξ L) (κ := absInlFalse2 T univ) (κ' := fn203 T)
    (by rintro ((_ | _) | e) <;> simp [absInlFalse2])
  have hs : √(L ^ 2 + m ^ 2) ≤ L + Y ^ 2 / (2 * L) := (add_pow_div_mul hL).2.trans (by gcongr)
  have hmul := mul_le_mul_of_nonneg_left hs (zero_le_logAbs T (.inl false))
  have e : logAbsExists T (.inl false) * Y ^ 2 / (4 * L) = logAbsExists T (.inl false) * (Y ^ 2 / (2 * L)) / 2 := by ring
  rw [defSum_eq_eqGt, e]
  linarith [integral_zero_div_le (T := T) (fun e => (h.range e).2) h0 hY]

end CoreLib.Networks.NSFn3
