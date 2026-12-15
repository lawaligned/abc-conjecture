import Arithmetic.CoreLib.ModP.DistGeZeroMul
import Arithmetic.NSDef.PowLeLam
import Arithmetic.CoreLib.ModP.ZeroInvPowLam
import Arithmetic.CoreLib.ModP.AlmostAllMulLamInvOne

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSImpImp2
variable [Arithmetic2.NSDef.Def2]
open MetricCone
variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.Arithmetic2.NSDef.one_abs (hA : Struct65 d C) (c : ℕ)
    [Arithmetic2.NSDef.Pred12 (C : ℝ)] : ∃ C' : ℕ, C' = 7 * c + 1 ∧ (∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ {k : ℕ} (E : GlobalSystem.Data2FinImpMatrixFin A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.field40 v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.eq20 (oneNamespaceGlobalSystem (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (nrm (E.eq20 (oneNamespaceGlobalSystem (Q, 1))).average2 * (∑ v, nrm (E.z v).average2 - nrm (E.eq20 (oneNamespaceGlobalSystem (Q, 1))).average2)) +
      s.lam ^ C') := by
  refine ⟨7 * c + 1, by omega, ?_⟩
  filter_upwards [Arithmetic2.NSDef.le_lam (8 * C) (Arithmetic2.NSDef.mul_le18 C),
    Arithmetic2.NSDef.le_lam 1 (Arithmetic2.NSDef.le204 (by norm_num))] with s hC h1 k E R Q hQ hR hg hH hk hR'
  refine (oneNamespace_one_le_sum hA E hQ hR hg).trans (add_le_add_right ?_ _)
  have hl : 1 ≤ s.lam ^ c := one_le_pow₀ h1
  have := hA.nonneg
  have h₀ : 0 ≤ mulPowMul C k R k := by
    have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
    have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
    unfold mulPowMul
    positivity
  calc (k + 1) * mulPowMul C k R E.H ≤ (s.lam ^ c + s.lam ^ c) * (4 * C * (s.lam ^ c) ^ 6) := by
        rw [hH]
        gcongr
        exact mulPow_le_mul_pow hA.nonneg hl hk hR'
    _ = 8 * C * s.lam ^ (7 * c) := by ring
    _ ≤ s.lam * s.lam ^ (7 * c) := by gcongr
    _ = s.lam ^ (7 * c + 1) := by ring
variable (hA : Struct65 d C) (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.Arithmetic2.NSDef.one_one5 (C₁ : ℝ)
    [Arithmetic2.NSDef.Pred12 (C₁ : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam → Real.log Q ≤ C₁ * s.J →
    AlmostAll (s.lamInvPow 1) fun p : PrimeWindow C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [Arithmetic2.NSDef.pow_le6 h₀,
    Arithmetic2.NSDef.le269 (2 * C₁ + 2) (Arithmetic2.NSDef.mul_add_le5 C₁),
    Arithmetic2.NSDef.mul_lam_pow_le 1 2 (Arithmetic2.NSDef.le204 (by norm_num)) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.aux494] with s hn hC h2 ⟨ht, x2, x3⟩ k Q hQ hk x4
  have hl : 0 < s.lam := by linarith
  have tendstoAtTop : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, AlmostAll (s.lamInvPow 2) fun p : PrimeWindow C₀ s.J => ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine AlmostAll.not_dvd (by omega) ?_
    have fn94 : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans x3)
    have h6 : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    have h₁ : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log Q + (v : ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q + (v : ℕ)) ≤ Real.log (Q * ((v : ℕ) + 1)) := Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q + Real.log ((v : ℕ) + 1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by linarith)]
    have h₂ : s.J ^ 2 ≤ s.lamInvPow 2 * s.J ^ 9 := by
      rw [Sc.lamInvPow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J ^ 2 * s.lam ^ 2 ≤ s.J ^ 2 * s.J := by gcongr; linarith
        _ = s.J ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ tendstoAtTop (by norm_num)
    have h₃ : 0 ≤ s.lamInvPow 2 := by unfold Sc.lamInvPow; positivity
    calc _ ≤ (2 * C₁ + 2) * s.J := by linarith
      _ ≤ s.J * s.J := by gcongr
      _ ≤ s.lamInvPow 2 * s.J ^ 9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (AlmostAll.almostAll_mul_eq_gt one).mono ?_ fun _ h => h
  calc k * s.lamInvPow 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.lamInvPow; gcongr
    _ = s.lamInvPow 1 := by unfold Sc.lamInvPow; field_simp
include hA
end CoreLib.ModP.NSImpImp2
