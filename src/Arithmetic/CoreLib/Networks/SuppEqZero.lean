module

public import Arithmetic.CoreLib.Networks.ImpImpFintypeZero
public import Arithmetic.CoreLib.Networks.SumNegMulLogSum

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSNonnegZeroLe
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset BitIdx} {E : Finset ℝ}

theorem le_one_and_le : ∀ᶠ p in fn242, (2 : ℝ) ≤ p.1 ∧ #I ≤ p.2 := by
  rw [fn242, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 2] with L hL
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  exact ⟨by exact_mod_cast hL, hj⟩

theorem tendsto_eq_gt_one_atTop : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) fn242 atTop := by
  refine tendsto_atTop.2 fun a => ?_
  rw [fn242, eventually_curry_iff]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop a] with L hL
  exact Eventually.of_forall fun _ => hL

theorem structureImp_filter_le : (structureImpImpFlat : Filter (ℕ × ℕ)) ≤ fn242 := Ultrafilter.of_le _

theorem tendsto_eq_gt_div_one_structureImp_zero (K : ℝ) : Tendsto (fun p : ℕ × ℕ => K / (p.1 : ℝ)) structureImpImpFlat (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_eq_gt_one_atTop.mono_left structureImp_filter_le)

omit [Fintype ρ] [Fintype κ] in
theorem defRescale_andAnd {s : ImpImp4 BitIdx ρ κ} {Q : VarPath BitIdx → Prop} (hs : s.AndAnd Q) (β : κ → ℝ) :
    (s.defRescaleByImpImp β).AndAnd Q := hs

theorem integral5 {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (c : ∀ v, X v → Λ v) {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ) (τ : ∀ v, Λ v → ℕ) :
    Integral (eq7 c T n τ) := by
  intro z
  unfold eq7
  split_ifs
  · exact hT.powerOf n z
  · exact ⟨0, by simp⟩

omit [DecidableEq ρ] in
theorem cardMul_eq_zero [IsEmpty ρ] (φ : ImpFintypeImp (BoolAbbrevFinset E)) (s : ImpImp4 BitIdx ρ κ) (j : ℕ) (L : ℝ) :
    cardMulSSup φ s I j L = 0 := by simp [cardMulSSup]

theorem cardMul_le_cardMul {φ ψ : ImpFintypeImp (BoolAbbrevFinset E)} {s : ImpImp4 BitIdx ρ κ} {Q : VarPath BitIdx → Prop} (hs : s.AndAnd Q) {j : ℕ}
    (hj : #I ≤ j) (L : ℝ) (h : ∀ {X : BoolAbbrevFinset E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T →
      T ≠ 0 → φ.val T ≤ ψ.val T) : cardMulSSup φ s I j L ≤ cardMulSSup ψ s I j L := by
  classical
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [cardMul_eq_zero]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (Nat.cast_nonneg _)
  exact φ.sSup_le_sSup3 ψ (ne_zero33 hs hj) _ fun n τ hτ =>
    h _ (integral5 _ (integral6 s j) n τ) hτ

omit [DecidableEq ρ] in
theorem sumMul_eq_gt_absInl_eq_sum_inlFalse (s : ImpImp4 BitIdx ρ κ) (j : ℕ) (τ : BoolAbbrevFinset E → κ ⊕ ρ → ℕ) :
    sumMulNamespace (Λ := fun _ => κ ⊕ ρ) (absInlFalse3 s I E j) τ =
      ∑ i, inlFalseInl τ i * s.β i - ∑ i, inlFalseInl τ i * logRatioDivMul (s.x i) I j := by
  simp [sumMulNamespace, Fintype.sum_sum_type, absInlFalse3, ← sum_sub_distrib, mul_sub, mul_comm]

def subSumMul (φ : ImpFintypeImp (BoolAbbrevFinset E)) (s : ImpImp4 BitIdx ρ κ) (I : Finset BitIdx) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : BoolAbbrevFinset E → κ ⊕ ρ → ℕ) : ℝ :=
  (φ.val (eqGtEq7 s I E j n τ) - ∑ i, inlFalseInl τ i * logRatioDivMul (s.x i) I j) / n -
    L * (Real.log (Fintype.card ρ) + fn83 I j)

theorem card_mul_subSum_add (φ : ImpFintypeImp (BoolAbbrevFinset E)) (s : ImpImp4 BitIdx ρ κ) {j n : ℕ} (L : ℝ) {τ : BoolAbbrevFinset E → κ ⊕ ρ → ℕ} (hn : 0 < n)
    (h : eqGtEq7 s I E j n τ ≠ 0) (β : κ → ℝ) :
    Fintype.card ρ * (subSumMul φ s I j L n τ + ∑ i, inlFalseInl τ i / n * β i) ≤ cardMulSSup φ (s.defRescaleByImpImp β) I j L := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := φ.add_sumMul_le_mul (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (absInlFalse3 (s.defRescaleByImpImp β) I E j) (eq21 s I E j) n τ h
  rw [sumMul_eq_gt_absInl_eq_sum_inlFalse, ← absInl_eq_gt_absInl, ← div_le_iff₀' hn'] at h1
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [subSumMul, div_mul_eq_mul_div, ← sum_div]
  change (_ + (∑ i, inlFalseInl τ i * β i - ∑ i, inlFalseInl τ i * logRatioDivMul (s.x i) I j)) / _ ≤
    φ.sSupAbsExistsImpZero (eq21 (s.defRescaleByImpImp β) I E j) _ at h1
  rw [add_div, sub_div] at h1
  rw [sub_div]
  linarith

theorem zero_lt_and_mul_log_add_one (C : ℝ) {η : ℝ} (hη : 0 < η) : ∃ n : ℕ, 0 < n ∧ C * Real.log (n + 1) ≤ η * n := by
  have h1 : Tendsto (fun n : ℕ => C * (Real.log ((n : ℝ) + 1) / n)) atTop (𝓝 (C * 0)) := by
    refine Tendsto.const_mul C ?_
    have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) ^ 1 / (1 * ((n : ℝ) + 1) + -1)) atTop (𝓝 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using h2
  obtain ⟨n, hn, h6⟩ := ((h1.eventually (gt_mem_nhds (by simpa using hη))).and (eventually_gt_atTop 0)).exists
  refine ⟨n, h6, ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast h6)] at hn
  exact hn.le

structure PosZeroLt (φ : ImpFintypeImp (BoolAbbrevFinset E)) (s : ImpImp4 BitIdx ρ κ) (I : Finset BitIdx) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : BoolAbbrevFinset E → κ ⊕ ρ → ℕ) : Prop where
  pos : 0 < n
  ne : eqGtEq7 s I E j n τ ≠ 0
  top : cardMulSSup φ s I j L ≤ Fintype.card ρ * (subSumMul φ s I j L n τ + ∑ i, inlFalseInl τ i / n * s.β i + 1 / L)

theorem posZero_and_mul_log [Nonempty ρ] (φ : ImpFintypeImp (BoolAbbrevFinset E)) {s : ImpImp4 BitIdx ρ κ} {Q : VarPath BitIdx → Prop} (hs : s.AndAnd Q)
    {j : ℕ} (hj : #I ≤ j) {L : ℝ} (hL : 0 < L) (C : ℝ) :
    ∃ n τ, PosZeroLt φ s I j L n τ ∧ C * Real.log (n + 1) ≤ n / L := by
  classical
  set G := φ.G * ∑ _v : BoolAbbrevFinset E, (Fintype.card (κ ⊕ ρ) : ℝ)
  obtain ⟨n, hn, x2⟩ := zero_lt_and_mul_log_add_one (max C G) (one_div_pos.2 hL)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  obtain ⟨τ, hτ, htop⟩ := φ.zero_and_eq (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (absInlFalse3 s I E j) (ne_zero33 hs hj) n
  refine ⟨n, τ, ⟨hn, hτ, mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)⟩, ?_⟩
  · rw [sumMul_eq_gt_absInl_eq_sum_inlFalse, ← absInl_eq_gt_absInl, ← mul_assoc] at htop
    have h1 := htop.trans (add_le_add_right ((mul_le_mul_of_nonneg_right (le_max_right C G) hl).trans x2) _)
    rw [← le_div_iff₀' hn', add_div, mul_div_cancel_right₀ _ hn'.ne', add_div, sub_div] at h1
    simp only [subSumMul, div_mul_eq_mul_div, ← sum_div, sub_div]
    linarith
  · rw [div_eq_mul_one_div, mul_comm (n : ℝ)]
    exact (mul_le_mul_of_nonneg_right (le_max_left C G) hl).trans x2

structure SuppEqZero (v : Matrix ρ κ ℤ) (τ : BoolAbbrevFinset E → κ ⊕ ρ → ℕ) (π : ρ → κ → ℕ) : Prop where
  supp : ∀ r i, v r i = 0 → π r i = 0
  row : ∀ r, ∑ i, π r i = fn27 τ r
  col : ∀ i, ∑ r, π r i = inlFalseInl τ i

theorem suppEq {s : ImpImp4 BitIdx ρ κ} {j n : ℕ} {τ : BoolAbbrevFinset E → κ ⊕ ρ → ℕ} (h : eqGtEq7 s I E j n τ ≠ 0) :
    ∃ π, SuppEqZero s.v τ π := by
  classical
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  simp only [eq7, Pi.zero_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
  obtain ⟨hτ, hz⟩ := hz
  have hm (m : Fin n) : ∃ r i ω, (fun v => z v m) = absInlFalse4 s I E j r i ω ∧ s.v r i ≠ 0 := by
    obtain ⟨r, -, h1⟩ := exists_ne_zero_of_sum_ne_zero (prod_ne_zero_iff.1 hz m (mem_univ m))
    obtain ⟨i, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨ω, -, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
    exact ⟨r, i, ω, by simpa using h3⟩
  choose r i ω x2 fn94 using hm
  have hr (m : Fin n) : (z (.inl true) m).1 = .inr (r m) := congrArg Prod.fst (congrFun (x2 m) _)
  have hi (m : Fin n) : (z (.inl false) m).1 = .inl (i m) := congrArg Prod.fst (congrFun (x2 m) _)
  refine ⟨fun a c => #{m | r m = a ∧ i m = c}, fun a c h0 => ?_, fun a => ?_, fun c => ?_⟩
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun m _ hm => fn94 m ?_)
    rw [hm.1, hm.2, h0]
  · rw [fn27, ← hτ, card_eq_sum_card_fiberwise (f := i) (t := univ) fun _ _ => mem_univ _]
    exact sum_congr rfl fun c _ => congrArg card (by ext m; simp [hr])
  · rw [inlFalseInl, ← hτ, card_eq_sum_card_fiberwise (f := r) (t := univ) fun _ _ => mem_univ _]
    exact sum_congr rfl fun a _ => congrArg card (by ext m; simp [hi, and_comm])

def fn195 (π : ρ → κ → ℕ) (n : ℕ) : ρ → κ → ℝ := fun r i => π r i / n

section fn195
variable {s : ImpImp4 BitIdx ρ κ} {j n : ℕ} {τ : BoolAbbrevFinset E → κ ⊕ ρ → ℕ} {π : ρ → κ → ℕ}

omit [DecidableEq ρ] in
theorem SuppEqZero.sum_eq_div (h : SuppEqZero s.v τ π) (r : ρ) : ∑ i, fn195 π n r i = fn27 τ r / n := by
  simp only [fn195, ← sum_div, ← h.row, Nat.cast_sum]

omit [DecidableEq ρ] in
theorem SuppEqZero.sum_eq_inlFalse_div (h : SuppEqZero s.v τ π) (i : κ) : ∑ r, fn195 π n r i = inlFalseInl τ i / n := by
  simp only [fn195, ← sum_div, ← h.col, Nat.cast_sum]

omit [DecidableEq ρ] in
theorem SuppEqZero.sumNeg_eq_sum_negMulLog (h : SuppEqZero s.v τ π) :
    sumNegMulLogSum (fn195 π n) = ∑ r, Real.negMulLog (fn27 τ r / n) := by
  simp only [sumNegMulLogSum, h.sum_eq_div]

theorem SuppEqZero.nonnegZero2 (h : SuppEqZero s.v τ π) (hn : 0 < n) (h0 : eqGtEq7 s I E j n τ ≠ 0) :
    NonnegZeroLeSuppEq s.v (fn195 π n) := by
  classical
  refine ⟨fun r i => by unfold fn195; positivity, fun r i fn94 => by simp [fn195, h.supp r i fn94], ?_⟩
  simp only [h.sum_eq_div, ← sum_div]
  rw [← Nat.cast_sum, (sum_inlFalse_eq_and h0).2, div_self (by exact_mod_cast hn.ne')]
end fn195

end CoreLib.Networks.NSNonnegZeroLe
