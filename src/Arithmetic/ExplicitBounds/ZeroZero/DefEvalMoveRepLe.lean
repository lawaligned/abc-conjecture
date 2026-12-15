import Arithmetic.ExplicitBounds.ZeroZero.DefEvalMoveRepLeMulInnerIndic
import Arithmetic.ExplicitBounds.NSEqGtImp.GlobalSystem

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone Arithmetic2
open Arithmetic2.G (Struct4 bool)
open CoreLib.JetTheory (Term)
open CoreLib.JetTheory.TransferProp (numAtoms)

private theorem nrm_indic_average_le (A : GlobalSystem) (q : Nat.Primes) (T : A.M.Sub Unit) :
    nrm (RFiltration.indic T).average2 ≤ 1 := by
  have hm := (A.pl q).totalOf_eq_one
  refine (RFiltration.nrm_average_le hm (RFiltration.indic T)).trans ((sq_le_one_iff₀ (zero_le_nrm _)).1 ?_)
  exact (RFiltration.nrm_indic_pow_eq T).trans_le ((RFiltration.le_totalOf2 T).trans_eq hm)

private theorem def_sub_log_mul {A : GlobalSystem} (d : DegreeFn A) {q : Nat.Primes} {p : A.X q}
    (hp : (A.pl q).fn269 p = 0) {T T' : A.M.Sub Unit} (h6 : d.deg T' = d.deg T) :
    NSGlobalSystemDegree.def3 d q p T - Real.log (q : ℕ) * (√(ModularVal.spread T T') * dist p PosPath.o) ≤
        NSGlobalSystemDegree.def3 d q p T' := by
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 ((NSGlobalSystemDegree.lipschitz2.lipschitz A d q p p hp
      hp).2.2.1 T T')).2
    (Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le))
  rw [mul_sub] at hb
  simp only [NSGlobalSystemDegree.def3, h6]
  linarith

private theorem log_mul_sqrt_mul {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {K : LevelDefImp d n}
    (h : K.LeZeroLt) {q : Nat.Primes} {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.lamDefEq * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.fn171 7 * K.J := by
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rwa [div_pow, one_pow, ← pow_mul]
  have h8 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hQ := (h.zero_lt_pow3 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.lamDefEq * K.J) :=
        mul_le_mul hs hr (mul_nonneg h8 hr0) (by positivity)
    _ = K.fn171 7 * K.J := by
        rw [K.eq_lamDef_div_pow, show (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q :     ℝ) ^ 7 by ring]
        field_simp

private theorem spread_le_one_div {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι] {K : LevelDefImp d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    {a : PrimesFrameDep K dep τ} (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) {T T' : A.M.Sub Unit}
    {U : primesImpOmega A n (bool dep)} (hT : a.Pred46 T U (1 / (K.Q : ℝ) ^ 32) 3)
    (hT' : a.Pred46 T' U (1 / (K.Q : ℝ) ^ 32) 3) : ModularVal.spread T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := h.mul_pow_le_pow3 (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have h8 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    one_div_le_one_div_of_le (h.zero_lt_pow3 32) (h.pow_le_pow2 (by norm_num))
  have x2 := h.mul_div_pow_le zero_le_one (i := 30) (j := 32) (by norm_num)
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := by positivity
  linarith [hT.spread_le_mul_add h hs hT' hc]

namespace PrimesFrameDep.RepStructDep
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelDefImp d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : PrimesFrameDep K dep τ}
  (V : a.RepStructDep)

theorem def_eval_moveRep_le (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) (z : ι → ℤ)
    (x : Term (G.StructImpGeZero dep (ι → ℤ))) (hz : a.Pred6 z) (hx : x.AllAtoms a.PredAndLeOne)
    (hw : numAtoms x ≤ K.Q) : a.def3 z (x.eval V.moveRepStep) ≤ K.fn171 2 * K.J := by
  obtain ⟨x2, h6, x3⟩ := V.struct_eval h hs x hx hw
  set T := x.eval V.moveRepStep
  set g := a.move z
  set y : A.M.F := ((1 : ℕ) : ℝ≥0) • RFiltration.indic T
  have hy : K.AndIntegralInPow y := (LevelDefImp.andIntegral_ge_zero_smul h 1 x2 h6 h.one_le17
    ((LevelDefImp.rangeStep_zero h).mono h zero_le_one)).1
  have e3 : NSEqGtImp.EqGtImp K.level a.frame (g⁻¹ • y) (1 / (K.Q : ℝ) ^ 15) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    refine eqGt_inv_smul K.level a.locAnd.1 (a.field144 z hz) ?_
    refine NSEqGtImp.globalSystem15 oneLe15 K.level a.frame y _ _ _ _ _ _ (x3 1)
      (by norm_num) (by linarith [h.zeroLtAnd.1]) ?_
    exact mul_le_mul_of_nonneg_right (h.pow_le_pow2 (by norm_num)) h.zero_le40
  have htop := a.top _ _ (hy.smul h g⁻¹) (by positivity) e3
  have hΛ : (A.pl a.q).fn269 (g • a.Λ) = 0 := (A.smul_eq_smul_eq a.q g a.Λ).1.trans a.fn269
  have h8 := (NSGlobalSystemDegree.lipschitz2.field115 A d a.q g a.Λ).2.2.1 _ (hy.smul h g⁻¹).1
  rw [show A.toFieldSystem.eqEq9 g (g⁻¹ • y) = y from smul_inv_smul g y,
    (NSGlobalSystemDegree.lipschitz2.aux14 A d a.q _ hΛ).1] at h8
  have hn : nrm (g⁻¹ • y).average2 ≤ 1 := by
    rw [LevelDefImp.nrm_smul_average_eq g⁻¹ hy.1, RFiltration.smul_average_eq_smul, nrm_smul_eq_mul_nrm]
    simpa using nrm_indic_average_le A a.q T
  have tendstoAtTop := h.zero_lt24
  have e₁ : K.fn171 10 * K.J * nrm (g⁻¹ • y).average2 ≤ K.fn171 10 * K.J :=
    mul_le_of_le_one_right (mul_pos (h.zero_lt27 10) tendstoAtTop).le hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lamDefEq * K.J * (1 / (K.Q : ℝ) ^ 15) = K.fn171 4 * K.J := by
    have := (h.zero_lt_pow3 4).ne'
    rw [K.eq_lamDef_div_pow, show (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 11 * (K.Q : ℝ) ^ 4 by ring]
    field_simp
  have e₃ : K.fn171 10 + K.fn171 4 + K.fn171 40 ≤ K.fn171 2 := by
    linarith [h.le256 (i := 4) (j := 10) (by norm_num),
      h.le256 (i := 4) (j := 40) (by norm_num),
      h.mul_le17 (i := 2) (j := 4) (by norm_num), h.zero_lt27 4]
  have e₄ := mul_le_mul_of_nonneg_right e₃ tendstoAtTop.le
  simp only [Nat.cast_one, NNReal.coe_one, one_mul] at h8
  change NSGlobalSystemDegree.def3 d a.q (g • a.Λ) T ≤ _
  linarith

theorem sub_mul_le_def (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ)
    (z : ι → ℤ) (x : G.StructImpGeZero dep (ι → ℤ)) (hz : a.Pred6 z) (hx : a.PredAndLeOne x)
    (h8 : x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ ExistsImpAbs K a.q a.imp6 x.y)) :
    -(K.fn171 2 * K.J) ≤ a.def3 z (V.moveRepStep x) := by
  obtain ⟨hxa, hW⟩ := hx
  set T₀ := (V.rep x.s x.t).step (V.level x.s x.t x.β)
  have h9 : -(K.fn171 4 * K.J) ≤ NSGlobalSystemDegree.def3 d a.q a.Λ T₀ := V.leOneAnd _ _ _
      hW.1
  have p3 : a.Pred6 0 := fun l => by
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have h10 : ∀ T, NSGlobalSystemDegree.appUnitDef A (a.move 0) T = T := fun T => by
    rw [a.move_eq]
    exact A.act.one Unit T
  have x2 := V.pred_appUnit_rep_step_absFalse_one_div h hs
  have h11 := x2 (a.move 0) 0 x.s x.t (V.level x.s x.t x.β) hW (a.field144 0 p3)
  simp only [h10] at h11
  have hinv : ∀ g : RenamingGroup, NSGlobalSystemDegree.def3 d a.q (g • a.Λ) (NSGlobalSystemDegree.appUnitDef A g T₀) =
      NSGlobalSystemDegree.def3 d a.q a.Λ T₀ :=
    fun g => (NSGlobalSystemDegree.lipschitz2.field115 A d a.q g a.Λ).2.1 T₀ h11.1.1
  have h6 : ∀ g : RenamingGroup, d.deg (NSGlobalSystemDegree.appUnitDef A g T₀) = d.deg T₀ :=
      fun g => d.act g T₀ h11.1.1
  have tendstoAtTop := h.zero_lt24
  have hsum : K.fn171 4 + K.fn171 7 + K.fn171 10 ≤ K.fn171 2 := by
    linarith [h.le256 (i := 4) (j := 7) (by norm_num),
      h.le256 (i := 4) (j := 10) (by norm_num),
      h.mul_le17 (i := 2) (j := 4) (by norm_num), h.zero_lt27 4]
  have x3 := mul_le_mul_of_nonneg_right hsum tendstoAtTop.le
  have h7 := mul_pos (h.zero_lt27 7) tendstoAtTop
  have x4 := mul_pos (h.zero_lt27 10) tendstoAtTop
  change -(K.fn171 2 * K.J) ≤ NSGlobalSystemDegree.def3 d a.q (a.move z • a.Λ)
      (NSGlobalSystemDegree.appUnitDef A (a.move x.y) T₀)
  rcases h8 with hy | ⟨hy, hst⟩ | ⟨h14, x5⟩
  · rw [hy, hinv]
    linarith
  · rw [hy, h10]
    have hd := spread_le_one_div h hs ((x2 (a.move z) z x.s x.t (V.level x.s x.t x.β) hW
      (a.field144 z hz)).2 hst) (h11.2 hst)
    have hc := def_sub_log_mul d ((A.smul_eq_smul_eq a.q (a.move z) a.Λ).1.trans a.fn269)
      (h6 (a.move z)).symm
    rw [hinv] at hc
    have hdist : dist (a.move z • a.Λ) PosPath.o = dist a.Λ PosPath.o := by
      calc dist (a.move z • a.Λ) PosPath.o
          = dist (a.move z • a.Λ) (a.move z • (PosPath.o : A.X a.q)) := by
            rw [(A.smul_eq_smul_eq a.q (a.move z) PosPath.o).2]
        _ = dist a.Λ PosPath.o := dist_smul _ _ _
    have hm := log_mul_sqrt_mul h hd (r := dist (a.move z • a.Λ) PosPath.o) dist_nonneg
      (by rw [hdist]; exact a.subLe)
    linarith
  · rw [h14, a.move_eq, one_smul]
    obtain ⟨g, x6, hoff⟩ := a.small x.y x5
    have hd := spread_le_one_div h hs (x2 g x.y x.s x.t (V.level x.s x.t x.β) hW hoff).1
      (x2 (a.move x.y) x.y x.s x.t (V.level x.s x.t x.β) hW (a.field144 x.y hxa)).1
    have hc := def_sub_log_mul d a.fn269 ((h6 (a.move x.y)).trans (h6 g).symm)
    have hm := log_mul_sqrt_mul h hd (r := dist a.Λ PosPath.o) dist_nonneg a.subLe
    have h15 := (abs_le.1 ((NSGlobalSystemDegree.lipschitz2.lipschitz A d a.q a.Λ (g • a.Λ) a.fn269
      ((A.smul_eq_smul_eq a.q g a.Λ).1.trans a.fn269)).1 (NSGlobalSystemDegree.appUnitDef A g T₀))).1
    rw [hinv, dist_comm] at h15
    linarith

end PrimesFrameDep.RepStructDep

end ExplicitBounds2.ZeroZero2
