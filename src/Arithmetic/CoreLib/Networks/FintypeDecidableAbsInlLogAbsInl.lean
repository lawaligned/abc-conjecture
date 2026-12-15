module

public import Arithmetic.CoreLib.Networks.BoxSubLe

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace CoreLib.Networks.NSFn3
open Flat (halfPerimeter)

theorem fintypeDecidable34 {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Nonempty V] [∀ v, Fintype (X v)]
    {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → Plane} {c C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → Plane),
      G.val (defSumLogStruct T y) + c * halfPerimeter k - C * halfPerimeter k ^ 2 ≤ G.val (defSumLogStruct (sumEqOne T A) fun p => y p.1 + k p.2)) :
    FintypeDecidableEqNonempty G T y c := by
  intro A _ _ _ k
  have start : G.val (defSumLogStruct (sumEqOne T A) fun p => y p.1) ≤ G.val (defSumLogStruct T y) := by
    rw [defSum_sumEq_eq_eqGt, defSum_eq_eqGt]
    exact eqGt_le_eqGt G _ fun p => .inr ⟨p.1, rfl, le_rfl⟩
  have key : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → G.val (defSumLogStruct T y) + c * halfPerimeter k ≤
      G.val (defSumLogStruct (sumEqOne T A) fun p => y p.1 + k p.2) + τ * (C * halfPerimeter k ^ 2) := fun τ h0 h1 => by
    have conv := (G.plane_eq_gt_defSum (sumEqOne T A)).2 (Set.mem_univ fun p => y p.1) (Set.mem_univ fun p => y p.1 + k p.2)
      (sub_nonneg.2 h1) h0.le (sub_add_cancel 1 τ)
    have e : ((1 - τ) • fun p : V × A => y p.1) + (τ • fun p : V × A => y p.1 + k p.2) =
        fun p => y p.1 + τ • k p.2 := by
      funext p
      simp only [Pi.add_apply, Pi.smul_apply]
      module
    have small := h A fun a => τ • k a
    rw [halfPerimeter_eq_gt_smul k h0.le] at small
    simp only [e, smul_eq_mul] at conv
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith [mul_le_mul_of_nonneg_left start (sub_nonneg.2 h1)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos : 0 < C * halfPerimeter k ^ 2 + 1 := by positivity
  refine (key (min 1 (ε / (C * halfPerimeter k ^ 2 + 1))) (lt_min one_pos (div_pos hε hpos)) (min_le_left ..)).trans ?_
  have h1 := (le_div_iff₀ hpos).1 (min_le_right 1 (ε / (C * halfPerimeter k ^ 2 + 1)))
  linarith [lt_min one_pos (div_pos hε hpos)]

variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem defSum_absInl_le_sub (h : NeZeroLe T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (defSumLogStruct T (absInlFalse ξ L)) ≤ (L - 1) * logAbsExists T (.inl true) + logAbsExists T (.inl false) + integralIoiZero T ξ +
      logAbsExists T (.inl false) * Y ^ 2 / 4 := by
  classical
  have move := G.move T (absInlFalse ξ 1) (.inl true) !₂[0, L] {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    fun x hx => mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩
  have e : Function.update (absInlFalse ξ 1) (.inl true) !₂[0, L] = absInlFalse ξ L := by
    funext v
    rcases v with (_ | _) | e <;> simp [absInlFalse]
  have hd : dist (absInlFalse ξ 1 (.inl true)) !₂[0, L] = L - 1 := by
    simp [absInlFalse, EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 hL)]
  rw [e, G.eqDist, hd] at move
  have h10 := defSum_absInl_le_mul h G one_pos
  unfold logAbsExists at h10 ⊢
  linarith

private theorem div_add_mul_defSum (G : Flat) {L η : ℝ} (hL : 0 < L) (hη : 0 ≤ η) :
    (L / 2 + η) * G.val (defSumLogStruct T (absInlFalse ξ L)) ≤
      η * G.val (defSumLogStruct T (absInlFalse ξ (L / 2))) + L / 2 * G.val (defSumLogStruct T (absInlFalse ξ (L + η))) := by
  have hs : 0 < L / 2 + η := by positivity
  have conv := (G.plane_eq_gt_defSum T).2 (Set.mem_univ (absInlFalse ξ (L / 2))) (Set.mem_univ (absInlFalse ξ (L + η)))
    (div_nonneg hη hs.le) (div_nonneg (half_pos hL).le hs.le) (by field_simp; ring)
  have e : (η / (L / 2 + η)) • absInlFalse ξ (L / 2) + (L / 2 / (L / 2 + η)) • absInlFalse ξ (L + η) =
      absInlFalse ξ L := by
    ext ((_ | _) | e) i <;> fin_cases i <;> simp [absInlFalse] <;> field_simp <;> ring
  simp only [e, smul_eq_mul] at conv
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hs] at conv
  linarith

section sum
variable (h : NeZeroLe T ξ Y Γ ρ) (G : Flat) {L D δ Q : ℝ} (hL : 2 ≤ L)
  (h6 : logAbsExists T (.inl false) ≤ logAbsExists T (.inl true) + δ) (hQ : ∀ s, logAbsExists T (.inl s) * Y ^ 2 ≤ Q)
  (hf : L * logAbsExists T (.inl true) + integralIoiZero T ξ - D ≤ G.val (defSumLogStruct T (absInlFalse ξ L)))
include h hL hQ hf

include h6 in
private theorem defSum_absInl_add_logAbs_inl_true_sub {η : ℝ} (hη : 0 ≤ η) :
    G.val (defSumLogStruct T (absInlFalse ξ L)) + (logAbsExists T (.inl true) - 2 * ((D + δ + Q / 4) / L)) * η ≤
      G.val (defSumLogStruct T (absInlFalse ξ (L + η))) := by
  have h8 : 0 < L := by linarith
  have fn230 : G.val (defSumLogStruct T (absInlFalse ξ (L / 2))) ≤
      G.val (defSumLogStruct T (absInlFalse ξ L)) - L / 2 * logAbsExists T (.inl true) + L * ((D + δ + Q / 4) / L) := by
    rw [mul_div_cancel₀ _ h8.ne']
    linarith [defSum_absInl_le_sub h G (L := L / 2) (by linarith), hQ false]
  refine le_of_mul_le_mul_left ?_ (half_pos h8)
  linarith [div_add_mul_defSum (T := T) (ξ := ξ) G h8 hη, mul_le_mul_of_nonneg_left fn230 hη]

private theorem logAbs_inl_true_sub (h9 : 0 ≤ Q) : logAbsExists T (.inl true) - (D + Q / 8) / L ≤ logAbsExists T (.inl false) := by
  have h8 : 0 < L := by linarith
  have h1 : logAbsExists T (.inl false) * Y ^ 2 / (4 * L) ≤ Q / 8 :=
    div_le_div₀ h9 (hQ false) (by norm_num) (by linarith)
  rw [sub_le_comm, le_div_iff₀ h8]
  linarith [defSum_absInl_le_mul h G h8]

include h6 in
private theorem defSum_absInl_add_logAbs (hD : 0 ≤ D) (hδ : 0 ≤ δ) {A : Type} [Fintype A] [DecidableEq A] {k : A → Plane} {q : A}
    {ϖ : ℝ} (hk : BoxSubLe k q ϖ) (h10 : ∃ a, k a 1 = 0) :
    G.val (defSumLogStruct T (absInlFalse ξ L)) + (logAbsExists T (.inl true) - 4 * (D + δ + Q) / L) * halfPerimeter k -
        logAbsExists T (.inl true) / L * halfPerimeter k ^ 2 ≤ G.val (defSumLogStruct (sumEqOne T A) fun p => absInlFalse ξ L p.1 + k p.2) := by
  have h8 : 0 < L := by linarith
  have hout := zero_le_logAbs T (.inl true)
  have h9 : 0 ≤ Q := (mul_nonneg hout (sq_nonneg Y)).trans (hQ true)
  have hη := (hk.box q).2.2
  have hsplit := integralZero_add_integralMul_eq k
  have x2 := one_le_integralZero k q
  have h10 : 0 ≤ integralMulRange k := by simpa [h10.choose_spec] using sub_one_le_integralMul k h10.choose
  have hV := zero_le_halfPerimeter k
  have hϖ : ϖ ≤ halfPerimeter k := by
    obtain ⟨a, ha⟩ := hk.left
    have h1 := PiLp.dist_apply_le (k q) (k a) 0
    rw [hk.right, ha, Real.dist_eq, zero_sub, neg_neg, abs_of_nonneg hk.zero_le29] at h1
    exact h1.trans (halfPerimeter_eq_mul_range2 k ▸ dist_le_mul3 (Set.finite_range k).isBounded ⟨q, rfl⟩ ⟨a, rfl⟩)
  have e1 : (D + δ + Q / 4) / L * k q 1 ≤ (D + δ + Q / 4) / L * halfPerimeter k := by gcongr; linarith
  have e2 : (D + Q / 8) / L * integralMulRange k ≤ (D + Q / 8) / L * halfPerimeter k := by gcongr; linarith
  have h11 : halfPerimeter k * (Y / L) ^ 2 * logAbsExists T (.inl true) ≤ Q / 2 / L * halfPerimeter k := by
    have : logAbsExists T (.inl true) * Y ^ 2 / L / L ≤ Q / 2 / L := by gcongr; exact hQ true
    calc _ = logAbsExists T (.inl true) * Y ^ 2 / L / L * halfPerimeter k := by ring
      _ ≤ _ := by gcongr
  have h14 : halfPerimeter k * (ϖ / L) * logAbsExists T (.inl true) ≤ logAbsExists T (.inl true) / L * halfPerimeter k ^ 2 :=
    calc _ ≤ halfPerimeter k * (halfPerimeter k / L) * logAbsExists T (.inl true) := by gcongr
      _ = _ := by ring
  have total : (2 * ((D + δ + Q / 4) / L) + (D + Q / 8) / L + Q / 2 / L) * halfPerimeter k ≤ 4 * (D + δ + Q) / L * halfPerimeter k := by
    have : 2 * ((D + δ + Q / 4) / L) + (D + Q / 8) / L + Q / 2 / L = (3 * D + 2 * δ + 9 * Q / 8) / L := by ring
    rw [this]
    gcongr
    linarith
  have h15 : halfPerimeter k * logAbsExists T (.inl true) = (integralZeroRange k + integralMulRange k) * logAbsExists T (.inl true) := by rw [hsplit]
  linarith [defSum_absInl_add_one h G hk h8, defSum_absInl_add_logAbs_inl_true_sub h G hL h6 hQ hf hη,
    mul_le_mul_of_nonneg_left (logAbs_inl_true_sub h G hL hQ hf h9) h10]

include h6 in
theorem fintypeDecidable_absInl_logAbs_inl (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    FintypeDecidableEqNonempty G T (absInlFalse ξ L) (logAbsExists T (.inl true) - 4 * (D + δ + Q) / L) := by
  refine fintypeDecidable34 (C := logAbsExists T (.inl true) / L) (div_nonneg (zero_le_logAbs ..) (by linarith))
    fun A _ _ _ k => ?_
  obtain ⟨q, hq⟩ := Finite.exists_max fun a => k a 0
  obtain ⟨l, hl⟩ := Finite.exists_min fun a => k a 0
  obtain ⟨b, hb⟩ := Finite.exists_min fun a => k a 1
  let c : Plane := !₂[-k q 0, -k b 1]
  have hk : BoxSubLe (fun a => k a + c) q (k q 0 - k l 0) :=
    ⟨fun a => by simp [c, hq a, hl a, hb a], ⟨l, by simp [c]; ring⟩, by simp [c]⟩
  have h1 := defSum_absInl_add_logAbs h G hL h6 hQ hf hD hδ hk ⟨b, by simp [c]⟩
  have h2 := G.eq_gt_add_eq2 (defSumLogStruct (sumEqOne T A) fun p => absInlFalse ξ L p.1 + k p.2) c
  simp only [halfPerimeter_eq_gt_add_eq_halfPerimeter, ← add_assoc] at h1
  exact h1.trans h2.le

end sum

end CoreLib.Networks.NSFn3
