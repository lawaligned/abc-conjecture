import Arithmetic.CoreLib.ModP.AlmostAllLamInvPrimeWindowEq
import Arithmetic.NSDef.PowLeLam
import Arithmetic.CoreLib.ModP.IsRatAddAddAbs
import Arithmetic.CoreLib.ModP.ProjAbsMem

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.Lift
variable [Arithmetic2.NSDef.Def2]
open MetricCone Convexity
section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Convexity X] [MulAction Ren X] [IsIsometricSMul Ren X]
  [SMulCommClass Ren ℝ≥0 X]
end Cone
variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {C₀ : ℕ}
private theorem mul_pow_div_inv_pow_le_inv {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have h6 : 0 < l := by linarith
  have h8 : 0 < N := lt_of_lt_of_le (by positivity) hN
  calc 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ l * ((l ^ c) ^ 2 / l ^ (5 * c + 1)) / l⁻¹ ^ c := by gcongr
    _ = (l⁻¹ ^ c) ^ 2 := by
      simp only [inv_pow]
      field_simp
      ring
theorem _root_.Arithmetic2.NSDef.add_add_abs (hA : Struct65 d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic2.NSDef.Pred12 (C : ℝ)] (h6 : 30 * c + 19 ≤ Arithmetic2.NSDef.Def2.be) : ∃ C' : ℕ, C' = 30 * c + 17 ∧ (∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ (S : Subgroup Ren) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (projAbsMem S v) ≤ 2 * s.lamInvPow c ∧
      AlmostAll (2 * s.lamInvPow c) fun p : PrimeWindow C₀ s.J => dist (A.pushforwardEqRes p.1 w) (projAbsMem S (A.pushforwardEqRes p.1 v)) ≤ 2 * s.lamInvPow c) := by
  obtain ⟨C', x2, hC'⟩ := Arithmetic2.NSDef.add_add_abs2 hA h₀ (5 * c + 2) (Arithmetic2.NSDef.fn261 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    Arithmetic2.NSDef.le_lam 3 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.zero_lt_invPow_and_antitone_invPow_and] with s mean hl ⟨_, _, pos, anti⟩ S _ v R B fn94 hR hB
  clear h6 x2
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
  have h8 : nrm v ≤ R := (fn94.range.nrm_le2 A.mass).1
  have small := mul_pow_div_inv_pow_le_inv hl ((zero_le_nrm v).trans h8) hR low
  have h9 : s.lamInvPow c ≤ 1 := by simpa [Sc.lamInvPow] using anti (Nat.zero_le c)
  have h10 : s.lamInvPow (5 * c + 2) ≤ s.lamInvPow c := anti (by omega)
  obtain ⟨θ, hθ, x3⟩ := AlmostAll.choice (C₀ := C₀) (J := s.J) (ε' := 0)
    (fun θ : Fin N → S => dist (geZeroInv (ltOneSmul θ v) N) (projAbsMem S v) ^ 2)
    (fun θ p => dist (geZeroInv (ltOneSmul θ (A.pushforwardEqRes p.1 v)) N) (projAbsMem S (A.pushforwardEqRes p.1 v)) ^ 2)
    (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (fin_imp_dist_geZero S h8 hN) (pos c)
    (AlmostAll.aux255 le_rfl fun p => fin_imp_dist_geZero S ((pushforwardEq_average_eq_average p.1 v).2.trans_le h8) hN)
  have rat : ∀ i < N, IsRat d (ltOneSmul θ v i) R B := fun i hi => by
    rw [ltOneSmul, dite_eq_left hi]
    exact fn94.g hA _
  obtain ⟨w, hw, imp2, x4⟩ := mean _ N R B hN rat up (hR.trans (pow_le_pow_right₀ h1 (by omega))) hB
  refine ⟨w, hw, ?_, (x4.eq_gt_and x3).mono (by linarith) fun p ⟨h₁, h₂⟩ => ?_⟩
  · have : dist (geZeroInv (ltOneSmul θ v) N) (projAbsMem S v) ≤ s.lamInvPow c :=
      (sq_le_sq₀ dist_nonneg (pos c).le).1 (hθ.trans ((le_div_self (by positivity) (pos c) h9).trans small))
    linarith [dist_triangle w (geZeroInv (ltOneSmul θ v) N) (projAbsMem S v)]
  · simp only [pushforwardEq_ltOne_eq_ltOne] at h₁
    have := (sq_le_sq₀ dist_nonneg (pos c).le).1 (h₂.trans small)
    linarith [dist_triangle (A.pushforwardEqRes p.1 w) (geZeroInv (ltOneSmul θ (A.pushforwardEqRes p.1 v)) N) (projAbsMem S (A.pushforwardEqRes p.1 v))]
end CoreLib.ModP.Lift
