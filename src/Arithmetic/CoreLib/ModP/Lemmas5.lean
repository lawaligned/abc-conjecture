import Arithmetic.CoreLib.ModP.DistLeMulAddMulSqrtBinEntropy
import Arithmetic.CoreLib.GlobalSystem.StepEqOneIffIntegralIn
import Arithmetic.CoreLib.RFiltration.AverageEqZero
import Arithmetic.NSDef.PowLeLam
import Arithmetic.CoreLib.ModP.Lemmas
import Arithmetic.CoreLib.ModP.PushforwardEqAverageEqPushforwardEq
import Arithmetic.CoreLib.DegreeFn.DataFinStructMul

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.Lift
variable [Arithmetic2.NSDef.Def2]
open MetricCone
section Data
variable {K : Type} [Field K] {M : FinSystem.{0} K}
variable {hc : Function.Injective fun i => ((zeroDefGe i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, ProjLine.IntegralIn (z v) ρ}
end Data
variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {C₀ : ℕ}
section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, ProjLine.IntegralIn (z v) ρ) (fin : ∀ v, A.RangeStepFinite (z v))
end Exact
theorem _root_.Arithmetic2.NSDef.le_one19 (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ p : PrimeWindow C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [Arithmetic2.NSDef.le269 7 (Arithmetic2.NSDef.le204 (by norm_num))] with s tendstoAtTop p
  exact_mod_cast (tendstoAtTop.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem _root_.Arithmetic2.NSDef.eq_abs2 (hA : Struct65 d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic2.NSDef.Pred12 (C : ℝ)] (h6 : 3 * c + 8 ≤ Arithmetic2.NSDef.Def2.be) : ∃ C' : ℕ, C' = 3 * c + 4 ∧ (∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ (y : Fin 3 → A.M.F) (R D : ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ nrm w ≤ ∑ v, nrm (y v) + 6 ∧
      AlmostAll (s.lamInvPow c) fun p : PrimeWindow C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.pushforwardEqRes p.1 w) (eqGt5 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (zeroDefGe v : ℤ)) yb 6) ≤
          ∑ v, dist (A.pushforwardEqRes p.1 (y v)) (yb v) + 13) := by
  refine ⟨3 * (c + 1) + 1, by omega, ?_⟩
  filter_upwards [Arithmetic2.NSDef.dist_pushforwardEq_one_oneNamespace_of_abs hA h₀ (c + 2) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.le_one19 h₀,
    Arithmetic2.NSDef.le_lam 18 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.le_lam (6 + 6 * C) (Arithmetic2.NSDef.add_mul_le3 C),
    Arithmetic2.NSDef.le269 3 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.zero_lt_invPow_and_antitone_invPow_and]
    with s fib le2 hl x2 tendstoAtTop ⟨_, _, _, anti⟩ y R D hy hR hD
  clear h6
  have h8 : 0 ≤ R := (zero_le_nrm _).trans ((hy 0).range.nrm_le2 A.mass).1
  have h1 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have h9 : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one h8]
  choose z fin fn130 ht imp2 mean using fun v => (hy v).aux26 hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int : ∀ v, ProjLine.IntegralIn (z v) ρ := fun v => stepEq_one_iff_integralIn.1 (fn130 v)
  obtain ⟨range, h10, h11⟩ := stepSub_eqPt_fin_oneNamespace int fin
  have eq_add := eqPt_fin_eqAdd_eq int fin
  have h14 : ((3 * ρ : ℕ) : ℝ) ≤ s.lam ^ (c + 1) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have up : 18 * s.lam ^ (c + 1) ≤ s.lam ^ (c + 2) := by
    rw [pow_succ _ (c + 1), mul_comm]
    gcongr
  have x3 : ∑ v, d.D (z v) ≤ 3 * D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have h15 := eqPt_oneNamespace_one_le hA int fin (one_le_pow₀ (by linarith)) h14
  set E := eqPtOneZeroEq z ρ int fin
  have h16 : |(E.eq20 (oneNamespaceGlobalSystem (6, 1))).average| ≤ 6 := by
    rw [h10]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.average2 hA (GlobalSystem.rangeStep2 E.toData2 fin (oneNamespaceGlobalSystem (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (h15.trans (add_le_add x3 ?_)), ?_, ?_⟩
  · rw [← pow_mul, mul_comm (c + 1), pow_succ, mul_comm]
    gcongr
  · refine (RFiltration.nrm_average_le (L := A.M.Sub Unit) A.mass _).trans (h11.trans ?_)
    have : ∀ v, nrm (z v) ≤ nrm (y v) + 2 := fun v => by
      linarith [dist_triangle (z v) (y v) 0, imp2 v, show nrm (z v) = dist (z v) 0 from rfl,
        show nrm (y v) = dist (y v) 0 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  · have h17 : 0 ≤ s.lam ^ (c + 1) := by positivity
    have log : Real.log (2 * E.H * E.eq_add) ≤ s.lam ^ (c + 2) := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [eq_add, show E.H = 3 from rfl]
      push_cast at h14 ⊢
      linarith
    have htJ : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := x3.trans (by nlinarith [pow_le_pow_left₀ (by norm_num) tendstoAtTop 3])
    refine (fib E (by rw [eq_add]; linarith) log htJ).mono (anti (by omega)) fun p hp yb => ?_
    obtain ⟨E', red, x4, e⟩ := eqPt_eqCast_and_pred p.1 (le2 p) int fin
    have h₁ : dist (A.pushforwardEqRes p.1 (E.eq20 (oneNamespaceGlobalSystem (6, 1))).average2) (A.pushforwardEqRes p.1 (E.eq20 (oneNamespaceGlobalSystem (6, 1)))) ≤ 6 :=
      (pushforwardEq _ _ _).trans ((dist_average_eq_abs_average_abs (L := A.M.Sub Unit) A.mass _).trans_le h16)
    have h₂ := (hp E' red (6, 1) x4).trans (anti (Nat.zero_le _))
    have h₃ := dist_eqGt_le_sum_dist p.1 (injective_eq_gt_zeroDef_algebraicClosure_zMod (le2 p)) (fun v => A.pushforwardEqRes p.1 (z v)) yb 6
    have h₄ : ∀ v, dist (A.pushforwardEqRes p.1 (z v)) (yb v) ≤ 2 + dist (A.pushforwardEqRes p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.pushforwardEqRes p.1 (y v)) _).trans (by linarith [pushforwardEq p.1 (z v) (y v), imp2 v])
    rw [e, Sc.lamInvPow, pow_zero] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]
end CoreLib.ModP.Lift
