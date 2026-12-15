import Arithmetic.E.Lifting.Lifts
import Arithmetic.CoreLib.ModP.Lemmas15
import Arithmetic.CoreLib.ModP.DistGeZeroMul

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.Lifting
open CoreLib CoreLib.ModP MetricCone
open CoreLib.ModP.NSImpImp2 (fn144 eq42 pred_one4 fn159)
open Arithmetic2.NSDef (Def2)

theorem defGlobal6 : DefGlobalSystemDegreeFn := by
  intro _ A d C s _ _ k z R Q hf hz hA x2 hQ hk hR x3 hD
  haveI : NSDef.Pred12 (2 : ℝ) := ⟨(by norm_num : (2 : ℝ) ≤ ((10 : ℕ) : ℝ)).trans (NSDef.Pred12.le (x := ((10 : ℕ) : ℝ)))⟩
  have h₀ : (10 : ℕ) ≤ 10 := le_rfl
  have hdvd := NSDef.of_abs_iff.1 (NSDef.one_one5 h₀ 2) s x2
  obtain ⟨_, _, _, anti⟩ := NSDef.of_abs_iff.1 NSDef.zero_lt_invPow_and_antitone_invPow_and s x2
  obtain ⟨ht, x4, h6⟩ := NSDef.of_abs_iff.1 NSDef.aux494 s x2
  have hl : 2 ≤ s.lam := ht.trans x4
  have eq_add : ((fn159 z R hf hz).eq_add : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (fn159 z R hf hz).eq_add = k * R := by simp [ProjLine.Data2.eq_add, fn159, eq42]
    rw [this, Nat.cast_mul]
    gcongr
  have x5 := NSDef.of_abs_iff.1 (NSDef.dist_pushforwardEq_one_oneNamespace_of_abs hA h₀ 5 (NSDef.fn261 (by intro _ _; omega))) s x2
    (fn159 z R hf hz) (eq_add.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (x5.eq_gt_and (hdvd k Q hQ hk x3)).mono (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ 10 := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (h6.trans (this.trans p.2.1))
    have hc := NSImpImp2.injective_eq (AlgebraicClosure (ZMod p.1)) p.1 hkp
    let D := eq42 (M := (A.res p.1).M) hc (fun v => A.pushforwardEqRes p.1 (z v)) R
      fun v => GlobalSystem.integralIn_pushforwardEq _ (hz v)
    have off : D.Pred49 ((Q : ℤ), (1 : ℤ)) := pred_one4 D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have e : D.eq20 ((Q : ℤ), (1 : ℤ)) = eqGt5 p.1 (fn144 k) D.z Q := by
      rw [eqGt_eq_one2 p.1 hc (A.res p.1).mass D (fun v => NSImpImp2.castMat_one_zero_one _ v), ← D.eq502 off, Int.cast_one]
    have h₂ := dist_eqGt_le_sum_dist p.1 hc D.z x Q
    have h₃ : s.lamInvPow 5 ≤ 1 := by simpa [Sc.lamInvPow] using anti (Nat.zero_le 5)
    rw [e] at h₁
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((fn159 z R hf hz).H : ℝ) * (fn159 z R hf hz).eq_add ≤ s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring
