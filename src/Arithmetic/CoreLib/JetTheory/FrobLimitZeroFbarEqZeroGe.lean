module

public import Arithmetic.CoreLib.JetTheory.AuxOneStepEqLtLt
public import Arithmetic.CoreLib.JetTheory.ActSysActionStruct
public import Arithmetic.CoreLib.ModP.FrobLimitZeroOnePointOne
import Arithmetic.CoreLib.ModP.EqPtPointOfVariable
import Arithmetic.CoreLib.TopMemBot.PowMulRelStep
import Arithmetic.CoreLib.RFiltration.StepLeStepAdd

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace CoreLib.JetTheory.NSActOnBinary
open ProjLine FinSystem MetricCone CoreLib.ModP CoreLib.ModP.NSMapEndLe

section Limits
variable {K : Type} [Field K] {M : FinSystem.{0} K}

theorem le_step {A : M.Sub Unit} {x : ℕ → M.F} {x₀ : M.F} (hx : Tendsto x atTop (𝓝 x₀)) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) {a : ℝ} (h : ∀ᶠ n in atTop, ModularVal.rel A ((x n).step a) ≤ ε n) : A ≤ x₀.step a := by
  rw [x₀.left a]
  refine le_iInf₂ fun c hc => ModularVal.le161 ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, c = a - r := ⟨a - c, sub_pos.2 hc, by ring⟩
  have lim : Tendsto (fun n => ε n + dist (x n) x₀ ^ 2 / r ^ 2) atTop (𝓝 0) := by
    simpa using hε.add (((hx.dist (tendsto_const_nhds (x := x₀))).pow 2).div_const (r ^ 2))
  refine ge_of_tendsto lim (h.mono fun n hn => (ModularVal.rel_le_rel_add_rel _ _ _).trans (add_le_add hn ?_))
  exact (le_div_iff₀' (by positivity)).2 (RFiltration.pow_mul_rel_step (x n) x₀ a hr)

theorem tendsto_eq_gt13 {z : M.F} (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) :
    Tendsto (fun R : ℕ => dist (fn54 R z) z) atTop (𝓝 0) := by
  refine (RFiltration.tendsto_eq_gt_dist_aux_atTop_zero z).congr fun R => ?_
  rw [dist_comm]
  congr 1
  refine RFiltration.ext (funext fun a => ?_)
  rw [(integralIn10 R z).1 a, step_eq_step9, RFiltration.aux_step_eq_le, ← hz]
  simp only [Int.ceil_le, NNReal.coe_natCast, Int.cast_neg, Int.cast_natCast]

theorem tendsto_eq_gt_one_sub_prOf_icc (G : ImpIdemMulEqNe M) :
    Tendsto (fun R : ℕ => FinSystem.fn262 (1 - G.prOf (Set.Icc (-R : ℤ) R))) atTop (𝓝 0) := by
  have lim : Tendsto (fun R : ℕ => Finset.Icc (-R : ℤ) R) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun R R' h => Finset.Icc_subset_Icc (by omega) (by omega))
      fun i => ⟨i.natAbs, Finset.mem_Icc.2 (by omega)⟩
  refine (G.tendsto_finset_eq_gt.comp lim).congr fun R => ?_
  refine congrArg (fun e => FinSystem.fn262 (1 - e)) (G.eq309 fun i => ?_)
  rw [sum_mem_mul_eq_mem_zero, G.prOf_mul_eq_mem_zero]
  simp only [Finset.mem_Icc, Set.mem_Icc]

theorem rel_mapEnd_sub_unit {u e : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {P B : M.Sub Unit} (h : ∀ v ∈ oneComapEqGt P, e.1 v = v → u.1 v ∈ oneComapEqGt B) :
    ModularVal.rel (P.mapEnd u : M.Sub Unit) B ≤ FinSystem.fn262 (1 - e) := by
  have le : (P ⊓ LatticeSystem.Sub.oneComapCompLeft (1 - e) ⊥).mapEnd u ≤ B ⊔ ⊥ := by
    rintro _ ⟨x, hx, rfl⟩
    have : (1 - e).1 (x ()) = 0 := congrFun (LatticeSystem.Sub.mem_bot_sub_one_iff_eq_zero.1 hx.2) ()
    exact oneComap_le_oneComap le_sup_left (h _ hx.1 (sub_eq_zero.1 this).symm)
  have := rel_mapEnd_sub_mapEnd_le u inf_le_left le
  rw [dimOf_bot_sub_eq, dimOf_eq_dimOf_mapEnd_sub_add_dimOf (1 - e) P] at this
  linarith [dimOf_le_dimOf2 (mapEnd_le_mapEnd2 (1 - e) P), dimOf_mapEnd_eq (1 - e)]
end Limits

variable {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} (Fbar p)}

@[simp] theorem eqZero_zero_fbar_fbar_eq (a b c : M.F) : eqZeroFbar a b c ((0 : Fbar p) : OnePoint (Fbar p)) = a := by simp [eqZeroFbar]
@[simp] theorem eqZero_one_fbar_fbar_eq (a b c : M.F) : eqZeroFbar a b c ((1 : Fbar p) : OnePoint (Fbar p)) = b := by simp [eqZeroFbar]
@[simp] theorem eqZero_eq (a b c : M.F) : eqZeroFbar a b c OnePoint.infty = c := by simp [eqZeroFbar]

theorem mem_zeroFbar_iff_eq {v : OnePoint (Fbar p)} :
    v ∈ zeroFbarOnePoint p ↔ v = (0 : Fbar p) ∨ v = (1 : Fbar p) ∨ v = OnePoint.infty := by simp [zeroFbarOnePoint]

theorem sum_mem_zeroFbar_eq (f : OnePoint (Fbar p) → ℝ) :
    ∑ v ∈ zeroFbarOnePoint p, f v = f (0 : Fbar p) + f (1 : Fbar p) + f OnePoint.infty := by
  classical
  rw [zeroFbarOnePoint, Finset.sum_insert (by simp), Finset.sum_pair (by simp), add_assoc]

theorem frobLimit_zeroFbar_eqZero_eq (T : Pred8 M) (t : Fbar p) :
    frobLimit p (zeroFbarOnePoint p) (eqZeroFbar T.x₀ T.x₁ T.x') t = T.eq27.eqGtTheoremPred.eq20 (t, 1) := by
  refine frobLimit_eq_pointOf p _ _ _ T.eq27 ![(0 : Fbar p), OnePoint.infty, (1 : Fbar p)] (fun v => ?_) (fun v => ?_) fun v => ?_
  · simp [mem_zeroFbar_iff_eq]
    tauto
  · fin_cases v <;> simp [Data2.mulSum, Pred8.eq27, Pred8.fn6, pointOf]
  · fin_cases v <;> simp [Pred8.eq27]

theorem dist_frobLimit_zeroFbar_eqZero (a b c a' b' c' : M.F) (s : OnePoint (Fbar p)) :
    dist (frobLimit p (zeroFbarOnePoint p) (eqZeroFbar a b c) s) (frobLimit p (zeroFbarOnePoint p) (eqZeroFbar a' b' c') s) ≤
      dist a a' + dist b b' + dist c c' := by
  simpa [sum_mem_zeroFbar_eq] using dist_frobLimit_le_sum_mem_dist p (zeroFbarOnePoint p) (eqZeroFbar a b c) (eqZeroFbar a' b' c') s

theorem frobLimit_zeroFbar_eqZero_step {a b c a' b' c' : M.F} {α β γ : ℝ} (ha : ∀ r, a.step r ≤ a'.step (r - α))
    (hb : ∀ r, b.step r ≤ b'.step (r - β)) (hc : ∀ r, c.step r ≤ c'.step (r - γ)) (s : OnePoint (Fbar p)) (r : ℝ) :
    (frobLimit p (zeroFbarOnePoint p) (eqZeroFbar a b c) s).step r ≤ (frobLimit p (zeroFbarOnePoint p) (eqZeroFbar a' b' c') s).step (r - (α + β + γ)) := by
  classical
  let k : OnePoint (Fbar p) → ℝ := fun v => if v = (0 : Fbar p) then α else if v = (1 : Fbar p) then β else γ
  have sum : ∑ v ∈ zeroFbarOnePoint p, k v = α + β + γ := by simp [sum_mem_zeroFbar_eq, k]
  rw [← RFiltration.aux_step_eq_step_sub, ← sum, ← frobLimit_eq_gt_aux]
  refine frobLimit_step_le_frobLimit_step p _ _ _ s (fun v fn94 => ?_) r
  rcases mem_zeroFbar_iff_eq.1 fn94 with rfl | rfl | rfl <;> simpa [k]

theorem frobLimit_zeroFbar_eqZero_ge (a b c : M.F) (e : ℕ) (t : Fbar p) :
    frobLimit p (zeroFbarOnePoint p) (eqZeroFbar ((p : ℝ≥0) ^ e • a) ((p : ℝ≥0) ^ e • b) ((p : ℝ≥0) ^ e • c)) t =
      (p : ℝ≥0) ^ e • frobLimit p (zeroFbarOnePoint p) (eqZeroFbar a b c) (t ^ p ^ e : Fbar p) := by
  classical
  have nodes : ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
      Finset (OnePoint (ZMod p))).map (ptEmb p) = zeroFbarOnePoint p := by
    rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton, ptEmb_eq_zero_zMod_eq_zero, ptEmb_eq_one_zMod_eq_one, ptEmb_eq_infty_eq_infty, zeroFbarOnePoint]
  have h := frobLimit_map_ptEmb_eq p (eqZeroFbar a b c) ((Struct34.frobIter (Fbar p) p).up e t)
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} e
  rw [fn21, Struct34.eq192, nodes, NSMemIffMem.frobIter_onePoint_eq_pow] at h
  rw [← h]
  refine frobLimit_eq_frobLimit2 p _ _ _ _ fun v fn94 => ?_
  rcases mem_zeroFbar_iff_eq.1 fn94 with rfl | rfl | rfl <;> simp

variable (G : ImpIdemMulEqNe M) {b : M.F} (int : ∀ a, b.step a = b.step (⌈a⌉ : ℤ))
include int

theorem tendsto_eq_gt_one_atTop_frobLimit_zeroFbar (t : Fbar p) :
    Tendsto (fun R => (fn225 G b R).eq27.eqGtTheoremPred.eq20 (t, 1)) atTop (𝓝 (frobLimit p (zeroFbarOnePoint p) (eqZeroFbar (fn261 G) b (auxOneDiv G)) t)) := by
  have lim := ((tendsto_eq_gt13 (z := fn261 G) fun a => by rw [step_eq_iSup, step_eq_iSup, Int.ceil_intCast]).add
    (tendsto_eq_gt13 int)).add (tendsto_eq_gt13 (z := auxOneDiv G) fun a => by rw [auxOne_step_eq_ltLt, auxOne_step_eq_ltLt, Int.ceil_intCast])
  rw [add_zero, add_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun R => ?_) lim)
  rw [← frobLimit_zeroFbar_eqZero_eq]
  exact dist_frobLimit_zeroFbar_eqZero ..

theorem frobLimit_zeroFbar_eqZero_auxOne (low : ∀ n, MapEndLeSub (fun l : ℤ => b.step l) n (G.aux43 (mulAddModP (Fbar p) (-1) (-1) n))) {t : Fbar p}
    (h₀ : t ≠ 0) (h₁ : t ≠ 1) {u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ} (hu : u.1 = G.aux43 fun H => t⁻¹ ^ H) :
    frobLimit p (zeroFbarOnePoint p) (eqZeroFbar (fn261 G) b (auxOneDiv G)) t = theoremCarrierTheoremCarrierEq u b := by
  have h6 : ∀ l : ℤ, (b.step l).mapEnd u.1 ≤ (frobLimit p (zeroFbarOnePoint p) (eqZeroFbar (fn261 G) b (auxOneDiv G)) t).step l := fun l => by
    refine le_step (tendsto_eq_gt_one_atTop_frobLimit_zeroFbar G int t) (tendsto_eq_gt_one_sub_prOf_icc G) ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop l] with R hR
    exact rel_mapEnd_sub_unit fun v hb fn94 => hu ▸ aux_eq_gt_inv G low fn94 hR hb h₀ h₁
  refine (RFiltration.eq388 (fun a => ?_) (le_of_eq ?_)).symm
  · rw [theoremCarrier_step_eq_step, int]
    exact (h6 _).trans (RFiltration.anti _ (Int.le_ceil a))
  · rw [frobLimit_average_eq_sum, sum_mem_zeroFbar_eq, eqZero_zero_fbar_fbar_eq, eqZero_one_fbar_fbar_eq, eqZero_eq, add_right_comm, average_add_auxOne_average, zero_add]
    rw [theoremCarrierTheoremCarrierEq, FinSystem.fn101, RFiltration.pushforward_average_eq_average]

end CoreLib.JetTheory.NSActOnBinary
