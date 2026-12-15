import Arithmetic.ExplicitBounds.ZeroZero.PredMoveRepLevelPrimesOne
import Arithmetic.ExplicitBounds.ZeroZero.IsUniformEqGtAbsFalse
import Arithmetic.ExplicitBounds.ZeroZero.AppUnitInvEq
import Arithmetic.CoreLib.MetricCone.InnerSubInnerLeNrmMulDist
import Arithmetic.CoreLib.RFiltration.EqVolume
import Arithmetic.CoreLib.GlobalSystem.PushforwardEqSmulEqSmul
import Arithmetic.CoreLib.FieldSystem.FieldSystem
import Arithmetic.CoreLib.RFiltration.AverageEqZero
import Arithmetic.CoreLib.RFiltration.SmulAverageEqSmul
import Arithmetic.CoreLib.RFiltration.InnerConstEqMul

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone Arithmetic2
open Arithmetic2.G (Struct4 bool)
open CoreLib.JetTheory (Term)
open CoreLib.JetTheory.TransferProp (numAtoms)

private theorem eqEq_indic_eq_indic {F' : Type} [Field F'] (B : FieldSystem F') (g : RenamingGroup)
    {S : B.M.Sub Unit} (hS : (B.act.hom g).app Unit S = S) : B.eqEq9 g (RFiltration.indic S) = RFiltration.indic S := by
  refine RFiltration.ext (funext fun c => ?_)
  rw [FieldSystem.eqEq_step_eq_app, RFiltration.indic_step_eq_le]
  split_ifs
  · simp
  · exact hS
  · simp

private theorem mul_one_div_pow {q w : ℝ} (hq : 2 ≤ q) (hw : w ≤ q) :
    w * (1 / q ^ 32 + 1 / q ^ 60) ≤ (1 / q ^ 15) ^ 2 := by
  have hq₀ : 0 < q := by linarith
  have h₁ : 1 / q ^ 60 ≤ 1 / q ^ 32 :=
    one_div_pow_le_one_div_pow_of_le (by linarith) (by norm_num)
  have h₂ : q * (2 / q ^ 32) = 2 / q ^ 31 := by field_simp
  have h₃ : (1 / q ^ 15) ^ 2 = q / q ^ 31 := by field_simp
  calc w * (1 / q ^ 32 + 1 / q ^ 60) ≤ q * (2 / q ^ 32) :=
        mul_le_mul hw (by linarith [show 2 / q ^ 32 = 1 / q ^ 32 + 1 / q ^ 32 by ring])
          (by positivity) hq₀.le
    _ ≤ (1 / q ^ 15) ^ 2 := by
        rw [h₂, h₃]
        gcongr

private theorem average_eq_average6 {L : Type*} [ValLattice L] (u v : RFiltration L) :
    u.average2 ⊞₂ v.average2 = (u ⊞₂ v).average2 := by
  rw [RFiltration.average2, RFiltration.average2, RFiltration.average2, RFiltration.aux_eq_aux6, MetricCone.eq70, RFiltration.aux_eq_aux6,
    MetricCone.eq70, RFiltration.aux_eq_aux_add, RFiltration.average_eq_average_add_average, neg_add_rev]

private theorem nrm_ge_zero_smul {A : GlobalSystem} (y : A.M.F) (T : A.M.Sub Unit) (k : ℕ) :
    nrm (y ⊞₂ (k : ℝ≥0) • RFiltration.indic T).average2 ≤ nrm y.average2 + k := by
  have hm : CoreLib.totalOf (A.M.Sub Unit) = 1 := A.mass
  have h₁ : nrm (RFiltration.indic T) ≤ 1 := by
    have h₂ := (RFiltration.le_totalOf2 T).trans_eq hm
    rw [← RFiltration.nrm_indic_pow_eq] at h₂
    nlinarith [zero_le_nrm (RFiltration.indic T)]
  have h₃ := (RFiltration.nrm_average_le hm (RFiltration.indic T)).trans h₁
  rw [← average_eq_average6, RFiltration.smul_average_eq_smul]
  have h₄ : nrm (y.average2 ⊞₂ (k : ℝ≥0) • (RFiltration.indic T).average2) ≤
      nrm y.average2 + nrm ((k : ℝ≥0) • (RFiltration.indic T).average2) := by
    simpa [MetricCone.nrm] using MetricCone.dist_dist2 y.average2 ((k : ℝ≥0) • (RFiltration.indic T).average2) 0 0
  rw [nrm_smul_eq_mul_nrm, NNReal.coe_natCast] at h₄
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

namespace PrimesFrameDep.RepStructDep
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelDefImp d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : PrimesFrameDep K dep τ}
  (V : a.RepStructDep)

private theorem mul_add_pow_mul_lamDef_mul_add (h : K.LeZeroLt) (k h6 ny : ℝ) (hk₁ : K.fn171 4 ≤ k)
    (hk₂ : k ≤ 2 * K.fn171 4) (hnx : h6 ≤ K.Q * K.lamDefEq) (hny : ny ≤ h6 + k) :
    K.fn171 10 * ny +
        (K.Q : ℝ) ^ 11 * K.lamDefEq * (K.fn171 60 + k / (K.Q : ℝ) ^ 15 + K.level.sqrtMulField)
            +
        K.fn171 40 + 2 * K.fn171 9 * K.lamDefEq + k ^ 2 / 2 +
        K.fn171 10 * (2 * h6 + k) + 1 / (K.Q : ℝ) ^ 60 ≤
      k * K.fn171 3 := by
  have h8 := h.zero_lt_lamDef
  have hk₀ : 0 ≤ k := (h.zero_lt27 4).le.trans hk₁
  have e₁ : (K.Q : ℝ) ^ 11 * K.fn171 60 = K.fn171 49 := h.pow_mul_eq rfl
  have e₂ : (K.Q : ℝ) ^ 11 * K.fn171 19 = K.fn171 8 := h.pow_mul_eq rfl
  have e₃ : k / (K.Q : ℝ) ^ 15 ≤ 2 * K.fn171 19 := by
    rw [div_le_iff₀ (h.zero_lt_pow3 15)]
    have : (K.Q : ℝ) ^ 15 * K.fn171 19 = K.fn171 4 := h.pow_mul_eq rfl
    linarith
  have e₄ : K.lamDefEq * K.level.sqrtMulField ≤ K.fn171 60 := by
    rw [LevelDefImp.eq_lamDef_div_pow, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left h.trace.1 h8.le
  have f₁ := mul_le_mul_of_nonneg_left e₃ (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 11 * K.lamDefEq)
  have f₂ := mul_le_mul_of_nonneg_left e₄ (h.zero_lt_pow3 11).le
  have f₃ : (K.Q : ℝ) ^ 11 * K.lamDefEq * (2 * K.fn171 19) =
      2 * K.lamDefEq * K.fn171 8 := by
    rw [← e₂]; ring
  have f₄ : (K.Q : ℝ) ^ 11 * K.lamDefEq * (K.fn171 60 + k / (K.Q : ℝ) ^ 15 +
      K.level.sqrtMulField) =
      K.lamDefEq * ((K.Q : ℝ) ^ 11 * K.fn171 60) +
        (K.Q : ℝ) ^ 11 * K.lamDefEq * (k / (K.Q : ℝ) ^ 15) +
        (K.Q : ℝ) ^ 11 * (K.lamDefEq * K.level.sqrtMulField) := by ring
  have x2 := (h.zero_lt27 10).le
  have a₁ := mul_le_mul_of_nonneg_left hny x2
  have a₂ := mul_le_mul_of_nonneg_left hnx x2
  have a₃ : K.fn171 10 * (K.Q * K.lamDefEq) = K.fn171 9 * K.lamDefEq := by
    rw [← h.mul_add_one_eq 9]; ring
  have a₄ := mul_le_mul_of_nonneg_left hk₂ hk₀
  have b₁ : 1 / (K.Q : ℝ) ^ 60 ≤ K.fn171 60 := by
    rw [LevelDefImp.eq_lamDef_div_pow]; gcongr; exact h.one_le_lamDef
  have c₁ := mul_le_mul_of_nonneg_left (h.mul_le17 (show 3 < 4 by norm_num)) hk₀
  have c₂ := mul_le_mul_of_nonneg_left (h.mul_le17 (show 3 < 10 by norm_num)) hk₀
  have c₃ := mul_le_mul_of_nonneg_left (h.mul_le17 (by norm_num : 8 < 9)) h8.le
  have c₄ := mul_le_mul_of_nonneg_left (h.mul_le17 (by norm_num : 7 < 8)) h8.le
  have x3 := mul_le_mul_of_nonneg_left (h.mul_le17 (by norm_num : 7 < 49)) h8.le
  have c₆ := h.mul_le17 (show 7 < 40 by norm_num)
  have x4 := h.mul_le17 (show 7 < 49 by norm_num)
  have x5 := h.mul_le17 (show 7 < 60 by norm_num)
  have h9 : K.fn171 7 ≤ K.lamDefEq * K.fn171 7 :=
    le_mul_of_one_le_left (h.zero_lt27 7).le h.one_le_lamDef
  have p₁ : K.fn171 4 * K.fn171 3 = K.fn171 7 * K.lamDefEq :=
    K.mul_eq_add_mul_lamDef 4 3
  have p₂ := mul_le_mul_of_nonneg_right hk₁ (h.zero_lt27 3).le
  have h10 : 0 ≤ K.lamDefEq * K.fn171 7 := mul_nonneg h8.le (h.zero_lt27 7).le
  rw [f₄, e₁]
  linarith

theorem struct_eval (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) (x : Term (G.StructImpGeZero dep (ι → ℤ)))
    (hx : x.AllAtoms a.PredAndLeOne) (hw : numAtoms x ≤ K.Q) :
    A.Struct70 (x.eval V.moveRepStep) ∧ -d.deg (x.eval V.moveRepStep) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧
      ∀ N : ℕ, NSEqGtImp.EqGtImp K.level a.frame ((N : ℝ≥0) • RFiltration.indic (x.eval V.moveRepStep))
        (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ) := by
  have hc : numAtoms x * (3 + 1) ≤ K.Q ^ 9 := by
    have := h.mul_pow_le_pow3 (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at this
    nlinarith
  have hc' : ((numAtoms x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨x2, x3, B, hB, x4⟩ := PrimesFrameDep.Pred46.eval h hs V.moveRepStep V.levelPrimesFrameZeroZero _ _ x
    (hx.mono fun i hi => (V.pred_moveRep_levelPrimes_one h hs i hi).1) hc
  have hfix := a.memNe_eq_gt_eval V.levelPrimesFrameZeroZero x fun i =>
    a.memNe_absFalse i.y i.s i.t (V.level i.s i.t i.β)
  refine ⟨x2, ?_, fun N => ⟨B, hB.trans (by gcongr; exact h.zero_le40), fun P hP h6 E hE => ?_⟩⟩
  · nlinarith [h.zero_lt17]
  obtain ⟨x5, hd⟩ := x4 P hP h6
  refine ⟨(N : ℝ≥0) • RFiltration.indic (x.eval fun i => V.levelPrimesFrameZeroZero i P E), fun g hg => ?_, ?_⟩
  · change (A.res P).eqEq9 g _ = _
    rw [FieldSystem.eqEq_smul_eq_smul, eqEq_indic_eq_indic _ g (hfix P hP x5 E hE.1 g hg)]
  · rw [GlobalSystem.pushforwardEq_smul_eq_smul, MetricCone.dist_smul_eq_mul_dist, GlobalSystem.pushforwardEq_indic_eq_indic, NNReal.coe_natCast, div_eq_mul_one_div]
    gcongr
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [RFiltration.NSAbsZeroAbs.dist_indic_pow_eq_spread]
    exact (hd E hE).trans (mul_one_div_pow (by linarith [h.le197])
      (by exact_mod_cast hw))

theorem def_eval_moveRep_le_mul_inner__indic (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) (ω : ι → ℝ≥0)
    (p : A.X a.q) (x : Term (G.StructImpGeZero dep (ι → ℤ))) (hω : ∀ l, ω l ≤ 1) (hp : (A.pl a.q).fn269 p = 0)
    (h6 : AndLevelDepZero K a.q a.Λ a.frame ω p) (hx : x.AllAtoms a.PredAndLeOne) (hw : numAtoms x ≤ K.Q) :
    NSGlobalSystemDegree.def3 d a.q p (x.eval V.moveRepStep) ≤
      K.J * inner_ (RFiltration.indic (x.eval V.moveRepStep)).average2 (V.rep 0 fun β => ω (G.Struct4.eq38 β)).average2 +
        K.fn171 3 * K.J := by
  obtain ⟨-, hrp, -, hnx, h8⟩ := V.rep_spec 0 (fun β => ω (G.Struct4.eq38 β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.rangeStepRep 0 (fun β => ω (G.Struct4.eq38 β))
  generalize V.rep 0 (fun β => ω (G.Struct4.eq38 β)) = y at hrp hnx h8 hfin ⊢
  obtain ⟨h9, h10, h11⟩ := V.struct_eval h hs x hx hw
  generalize x.eval V.moveRepStep = T at h9 h10 h11 ⊢
  obtain ⟨hk₁, hk₂, hk₀, h14⟩ := h.le_and_le_mul
  generalize ⌈K.fn171 4⌉₊ = k at hk₁ hk₂ hk₀ h14
  have hQ : 1 ≤ K.Q ^ 10 := h.one_le_pow4 10
  have p3 : K.level.Pred65 y := (hrp.1.andIntegral h hQ).low h
  have hind := LevelDefImp.andIntegral_ge_zero_smul h k h9 h10 h14 hrp.1
  have h15 : K.level.Pred65 ((k : ℝ≥0) • RFiltration.indic T) := hind.1.low h
  obtain ⟨hdist, hb⟩ := h6 y (hrp.mono h (h.le256 (by norm_num)) (by norm_num) hQ)
  obtain ⟨-, -, -, -, -, -, -, -, -, x2, -, -, x3, -⟩ :=
    NSEqGtImp.omegaImp4 fintypeImp39 oneLe15 NSEqGtExists.globalSystem107
  have hπ : 0 ≤ K.π := h.zeroLtAnd.1.le
  have hμ := h.zero_le40
  have x4 := x3 K.level a.frame y _ _ _ (K.fn171 60) (10 * K.π) K.μ (hrp.eqGt_level_mul h) le_rfl
    (by push_cast; linarith) (by simp)
  have x5 := x3 K.level a.frame _ _ _ _ (k / (K.Q : ℝ) ^ 15) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
    (h11 k) le_rfl (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.level.mulThresholdAdd ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (h.mul_pow_le_pow2 (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (h.one_le_pow2 9) hμ
    linarith [h.zeroLeMulThreshold.2.1]
  have x6 := x3 K.level a.frame _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (x2 K.level a.frame y _ _ _ _ _ _ x4 x5 p3 h15) le_rfl le_rfl hm
  have htop := a.top _ _ hind.2
    (add_nonneg (add_nonneg (h.zero_lt27 60).le (by positivity)) (Real.sqrt_nonneg _)) x6
  have h16 : k ≤ K.level.field9 :=
    h14.trans ((Nat.le_mul_of_pos_left _ (h.one_le_pow4 60)).trans h.low.1)
  have h17 := mul_def_le_add d K.level.structField.box K.level.oneLeField h16 hfin p3.2.1
      h9 a.fn269 hp
    h.zero_lt24.le (h.zero_lt27 10).le hdist (hb y) htop h8
  have hC : K.level.field105 * (K.level.field9 : ℝ) * Real.log (2 * K.level.field9) ≤
      K.J * (1 / (K.Q : ℝ) ^ 60) := by
    have hR : (1 : ℝ) ≤ K.level.field9 := by exact_mod_cast K.level.oneLeField
    have h18 : Real.log (2 * K.level.field9) ≤ 2 * K.level.field9 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.level.field105 * (K.level.field9 : ℝ) * Real.log (2 * K.level.field9)
        ≤ K.level.field105 * K.level.field9 * (2 * K.level.field9) :=
          mul_le_mul_of_nonneg_left h18 (mul_nonneg K.level.structField.nonneg (by linarith))
      _ = 2 * K.level.field105 * (K.level.field9 : ℝ) ^ 2 := by ring
      _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.mul_mul_add
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (mul_add_pow_mul_lamDef_mul_add h k _ _ hk₁ hk₂ hnx
    (nrm_ge_zero_smul y T k)) h.zero_lt24.le
  have h19 : √(8 * (K.level.field9 : ℝ) * K.level.η) = K.level.sqrtMulField := rfl
  rw [h19] at h17
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hk₀ : (0 : ℝ) < k)
  linarith

end PrimesFrameDep.RepStructDep

end ExplicitBounds2.ZeroZero2
