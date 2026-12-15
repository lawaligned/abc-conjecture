module

public import Arithmetic.CoreLib.ModP.AlmostAllLamInvPrimeWindowEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.Lift
open MetricCone Convexity

def fn172 {Γ : Type} (Z : Omega → Γ) (I : Finset CoordIdx) : Subgroup Ren where
  carrier := {g | permute g Z = Z ∧ Renaming g.1 I}
  mul_mem' hg hh := ⟨permute_eq_iff_mem.2 (mul_mem (permute_eq_iff_mem.1 hg.1) (permute_eq_iff_mem.1 hh.1)), hg.2.mul hh.2⟩
  one_mem' := ⟨rfl, Renaming.one_one I⟩
  inv_mem' hg := ⟨permute_eq_iff_mem.2 (inv_mem (permute_eq_iff_mem.1 hg.1)), hg.2.inv2⟩

theorem finite4 {Γ : Type} (Z : Omega → Γ) (I : Finset CoordIdx) : Finite (fn172 Z I) :=
  haveI := finite_carrierEq I
  Finite.of_injective (fun g : fn172 Z I => (⟨g.1.1, g.2.2⟩ : carrierEqAbsRenamingMul_mem' I)) fun _ _ h =>
    Subtype.ext (Subtype.ext (Subtype.mk.inj h))

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Convexity X] [MulAction Ren X] [IsIsometricSMul Ren X]
  [SMulCommClass Ren ℝ≥0 X]

abbrev projAbsMem (S : Subgroup Ren) (u : X) : X := proj {y | ∀ g ∈ S, g • y = y} u

theorem isClosedConvex4 (S : Subgroup Ren) : IsClosedConvex {y : X | ∀ g ∈ S, g • y = y} :=
  (zeroZero_abs_mem_smul (S : Set Ren)).1.isClosedConvex (zeroZero_abs_mem_smul (S : Set Ren)).2
theorem dist_projAbs_le_dist (S : Subgroup Ren) (u u' : X) : dist (projAbsMem S u) (projAbsMem S u') ≤ dist u u' := by
  simpa only [NNReal.coe_one, one_mul] using (lipschitzWith_one_proj (isClosedConvex4 S)).dist_le_mul u u'

theorem dist_projAbs_condProj_le {Γ : Type} {Z : Omega → Γ} (eqGt5 : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ I in atTop, dist (projAbsMem (fn172 Z I) u) (condProj Z u) ≤ ε := by
  obtain ⟨I, -, hI⟩ := dist_proj_abs_ren eqGt5 u hε ∅
  filter_upwards [eventually_ge_atTop I] with I' hI'
  have e : {y : X | ∀ g ∈ fn172 Z I', g • y = y} = {y | ∀ g : Ren, permute g Z = Z → Renaming g.1 I' → g • y = y} :=
    Set.ext fun _ => ⟨fun h g h₁ h₂ => h g ⟨h₁, h₂⟩, fun h g hg => h g hg.1 hg.2⟩
  rw [projAbsMem, e]
  exact hI I' hI'

def ltOneSmul {S : Subgroup Ren} {N : ℕ} (θ : Fin N → S) (u : X) (i : ℕ) : X :=
  if h : i < N then (θ ⟨i, h⟩).1 • u else u

theorem fin_imp_dist_geZero (S : Subgroup Ren) [Fintype S] {u : X} {R : ℝ} (hu : nrm u ≤ R) {N : ℕ} (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (geZeroInv (ltOneSmul θ u) N) (projAbsMem S u) ^ 2) ≤ R ^ 2 / N := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine (sum_fin_imp_dist S u hN).trans ?_
  gcongr
  exact zero_le_nrm u
end Cone

variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {C₀ : ℕ}

theorem pushforwardEq_ltOne_eq_ltOne (P) {S : Subgroup Ren} {N : ℕ} (θ : Fin N → S) (v : A.M.F) (i : ℕ) :
    A.pushforwardEqRes P (ltOneSmul θ v i) = ltOneSmul θ (A.pushforwardEqRes P v) i := by
  unfold ltOneSmul
  split_ifs
  exacts [pushforwardEq_smul_eq_smul_pushforwardEq P _ v, rfl]

private theorem mul_pow_div_inv_pow_le_inv {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have h6 : 0 < l := by linarith
  have h8 : 0 < N := lt_of_lt_of_le (by positivity) hN
  calc 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ l * ((l ^ c) ^ 2 / l ^ (5 * c + 1)) / l⁻¹ ^ c := by gcongr
    _ = (l⁻¹ ^ c) ^ 2 := by
      simp only [inv_pow]
      field_simp
      ring

theorem add_add_abs (hA : Struct65 d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in abs5, ∀ (S : Subgroup Ren) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (projAbsMem S v) ≤ 2 * s.lamInvPow c ∧
      AlmostAll (2 * s.lamInvPow c) fun p : PrimeWindow C₀ s.J => dist (A.pushforwardEqRes p.1 w) (projAbsMem S (A.pushforwardEqRes p.1 v)) ≤ 2 * s.lamInvPow c := by
  obtain ⟨C', hC'⟩ := add_add_abs2 hA h₀ (5 * c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [hC', le_lam 3, zero_lt_invPow_and_antitone_invPow_and] with s mean hl ⟨_, _, pos, anti⟩ S _ v R B fn94 hR hB
  have := Fintype.ofFinite S
  have h1 : 1 ≤ s.lam := by linarith
  set N := ⌈s.lam ^ (5 * c + 1)⌉₊
  have low : s.lam ^ (5 * c + 1) ≤ N := Nat.le_ceil _
  have hN : 0 < N := Nat.ceil_pos.2 (by positivity)
  have up : (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have : (N : ℝ) < s.lam ^ (5 * c + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    have : 1 ≤ s.lam ^ (5 * c + 1) := one_le_pow₀ h1
    rw [pow_succ s.lam (5 * c + 1)]
    nlinarith
  have h6 : nrm v ≤ R := (fn94.range.nrm_le2 A.mass).1
  have small := mul_pow_div_inv_pow_le_inv hl ((zero_le_nrm v).trans h6) hR low
  have h8 : s.lamInvPow c ≤ 1 := by simpa [Sc.lamInvPow] using anti (Nat.zero_le c)
  have h9 : s.lamInvPow (5 * c + 2) ≤ s.lamInvPow c := anti (by omega)
  obtain ⟨θ, hθ, x2⟩ := AlmostAll.choice (C₀ := C₀) (J := s.J) (ε' := 0)
    (fun θ : Fin N → S => dist (geZeroInv (ltOneSmul θ v) N) (projAbsMem S v) ^ 2)
    (fun θ p => dist (geZeroInv (ltOneSmul θ (A.pushforwardEqRes p.1 v)) N) (projAbsMem S (A.pushforwardEqRes p.1 v)) ^ 2)
    (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (fin_imp_dist_geZero S h6 hN) (pos c)
    (AlmostAll.aux255 le_rfl fun p => fin_imp_dist_geZero S ((pushforwardEq_average_eq_average p.1 v).2.trans_le h6) hN)
  have rat : ∀ i < N, IsRat d (ltOneSmul θ v i) R B := fun i hi => by
    rw [ltOneSmul, dite_eq_left hi]
    exact fn94.g hA _
  obtain ⟨w, hw, imp2, x3⟩ := mean _ N R B hN rat up (hR.trans (pow_le_pow_right₀ h1 (by omega))) hB
  refine ⟨w, hw, ?_, (x3.eq_gt_and x2).mono (by linarith) fun p ⟨h₁, h₂⟩ => ?_⟩
  · have : dist (geZeroInv (ltOneSmul θ v) N) (projAbsMem S v) ≤ s.lamInvPow c :=
      (sq_le_sq₀ dist_nonneg (pos c).le).1 (hθ.trans ((le_div_self (by positivity) (pos c) h8).trans small))
    linarith [dist_triangle w (geZeroInv (ltOneSmul θ v) N) (projAbsMem S v)]
  · simp only [pushforwardEq_ltOne_eq_ltOne] at h₁
    have := (sq_le_sq₀ dist_nonneg (pos c).le).1 (h₂.trans small)
    linarith [dist_triangle (A.pushforwardEqRes p.1 w) (geZeroInv (ltOneSmul θ (A.pushforwardEqRes p.1 v)) N) (projAbsMem S (A.pushforwardEqRes p.1 v))]

end CoreLib.ModP.Lift
