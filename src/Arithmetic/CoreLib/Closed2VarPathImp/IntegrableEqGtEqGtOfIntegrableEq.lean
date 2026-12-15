module

public import Arithmetic.CoreLib.Closed2VarPathImp.MemAndRangeEqGt
import Arithmetic.CoreLib.Closed2VarPathImp.IntegrableEqGtEqGt
import Arithmetic.CoreLib.NSAlongLe.AlongLe
import Arithmetic.CoreLib.NSAlongEqGt.ContinuousIntegralMax
import Arithmetic.CoreLib.NSAbsOneMem.TendstoEqGtReal

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

variable {N : Type} [Alphabet N] [DecidableEq N] {Q : VarPath N → Prop} {J f : ImpImpImpStructure N} {Δ : ℕ → ImpImpImpStructure N}

namespace Closed2VarPathImp
variable (R : Closed2VarPathImp Q f)
variable (hQ : PlusImpIsTame Q) (hf : Struct52 Q f) (hp : FinsetVarPathImpTameAndImp Q f) {x : VarPath N}
include hQ hf hp
theorem integrable_eq_gt_eqGt_of_integrable_eq {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 N ρ κ) (hs : s.AndAnd Q) :
    Integrable (fun b => R.T.fn262 (R.T.eq2 (R.eqGtSub2 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
    ∀ φ ξ : ℝ, 0 < φ → 0 < ξ →
      Integrable (fun b => R.T.fn87 (R.eqGtSub2 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
      ξ * (∫ b, (R.T.fn87 (R.eqGtSub2 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) -
        Fintype.card ρ * φ ≤ f (s.rescaleBy ξ) ∧
      f (s.rescaleBy ξ) ≤ ξ * ∫ b, (R.T.fn262 (R.T.eq2 (R.eqGtSub2 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  refine ⟨R.integrable_eq_gt_eqGt_sub_lt_zero hQ hf hp hs, fun φ ξ hφ hξ => ⟨R.integrable_eq_gt_eqGt hQ hf hp hs hφ, ?_⟩⟩
  have hs' : (s.rescaleBy ξ).AndAnd Q := ⟨fun i => hQ.scale (hs.1 i) hξ, hs.2⟩
  have rescale : ∀ g : R.T.Sub ρ → ℝ,
      ∫ b, (g (R.eqGtSub2 (s.rescaleBy ξ) b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) =
        ξ * ∫ b, (g (R.eqGtSub2 s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := fun g => by
    have e := Measure.integral_comp_div (fun b => g (R.eqGtSub2 s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ξ
    simpa only [R.eqGt_rescaleBy_eq_eqGt hQ hf hp hs hξ, div_lt_iff₀ hξ, zero_mul, abs_of_pos hξ, smul_eq_mul] using e
  exact ⟨rescale (fun S => R.T.fn87 S φ / φ) ▸ R.integral_eqGt_div_sub hQ hf hp hs' hφ,
    rescale (fun S => R.T.fn262 (R.T.eq2 S)) ▸ R.le_integral_eqGt_sub hQ hf hp hs'⟩
end Closed2VarPathImp

namespace Closed2VarPathImp
variable (R : Closed2VarPathImp Q J) (hQ : PlusImpIsTame Q) (h : StructUnitFintype Q J Δ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {s : ImpImp4 N ρ κ} {x : VarPath N}
include hQ h

private theorem memAnd_eqGt (hs : s.AndAnd Q) (b : ℝ) : R.T.MemAndLe (R.eqGtSub2 s b) := by
  have ho := R.eqGt_le_pow hQ h.field133 h.pair hs b
  refine (Closed2.eq_mul_of_memAnd_iff (R.eqGt_mem hQ h.field133 h.pair hs b) ho).2 fun c hc => ?_
  rcases hc.eq_or_lt with rfl | hc
  · rw [Closed2.fn87, Closed2.powerOf_zero_eq2 Closed2.mem54, R.T.rel2 ho, ENNReal.toReal_zero, zero_mul]
  have e := R.eq_gt_mul_eq_mul_eq_gt hQ h.field133 h.pair (fun p : {x // Q x} => p.1) (fun p => p.1.rescaleBy c) (fun p => p.2)
    (fun p => hQ.scale p.2 hc) ⟨⟨_, hQ.zero⟩, rfl, VarPath.trivObj_varPath_rescaleBy_eq hc⟩ c hc
    (fun v a ξ β hξ fn94 => by
      rw [← h.scale ⟨v, fun i => (a i).1.rescaleBy (ξ i), β⟩ c hc ⟨fun i => hQ.scale (a i).2 (hξ i), fn94⟩]
      simp only [ImpImp4.rescaleBy, VarPath.rescaleBy_eq_rescaleBy_mul, mul_comm c (ξ _)])
    s.v (fun i => ⟨s.x i, hs.1 i⟩) (fun i => b - s.β i) zero_le_one
  simp only [R.rescaleBy_mul_eq2 hQ h.field133 h.pair (hs.1 _) hc, mul_one] at e
  exact e

private theorem eq_integral_eqGt_sub (hs : s.AndAnd Q) :
    J s = ∫ b, (R.T.fn262 (R.eqGtSub2 s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have le_le := fun ξ hξ => ((R.integrable_eq_gt_eqGt_of_integrable_eq hQ h.field133 h.pair s hs).2 1 ξ one_pos hξ).2
  simp only [NSAlongLe.eq347 (R.memAnd_eqGt hQ h hs _), div_one] at le_le
  refine le_antisymm ?_ (NSAlongEqGt.le43 fun ξ hξ => (le_le ξ hξ).1.trans (h.scale s ξ hξ hs).le)
  simpa only [h.scale s 1 one_pos hs, one_mul] using (le_le 1 one_pos).2

variable (r : R.T.Struct54 ℚ)

private theorem antiAntitone_eq_sub_unit (hx : Q x) : AntiAntitoneStep (L := r.M.Sub Unit) fun b => r.ρ (R.fn201 x b) := by
  have field91 : Measurable fun z : ℝ => x.norm * z := by fun_prop
  refine NSAbsOneMem.antiAntitone5 (fun _ _ le => r.ρ.mono (R.antitone6 hQ h.field133 h.pair hx le))
    ((ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z) ?_ (fun b => ?_) ?_
  · exact (memLp_map_measure_iff (by fun_prop) field91.aemeasurable).2
      ((ProbabilityTheory.memLp_id_gaussianReal 2).const_mul _)
  · obtain ⟨pure, rk⟩ := R.memAnd4 hQ h.field133 h.pair hx b
    rw [FinSystem.eq_dimOf, r.fintypeMemLe3 _ pure.1 pure.2.1, rk, map_measureReal_apply field91 measurableSet_Ici]
    rfl
  · rw [FinSystem.totalOf_eq, r.mass, map_measureReal_apply field91 .univ, Set.preimage_univ, probReal_univ]

end Closed2VarPathImp

theorem Closed2VarPathImp.eq103 (R : Closed2VarPathImp Q J) (hQ : PlusImpIsTame Q) (h : StructUnitFintype Q J Δ) :
    ∃ (M : FinSystem.{0} ℚ) (F : VarPath N → M.F), Struct41 Q J M F := by
  classical
  obtain ⟨r⟩ := R.T.nonempty_struct3 (R.fn160 hQ h)
  let F : VarPath N → r.M.F := fun x => if hx : Q x then RFiltration.ofData _ (R.antiAntitone_eq_sub_unit hQ h r hx) else 0
  have step : ∀ {x}, Q x → ∀ b, (F x).step b = r.ρ (R.fn201 x b) := fun hx b => by simp only [F, dite_eq_left hx]
  refine ⟨r.M, F, r.mass, RFiltration.ext (funext fun b => ?_), fun s hs => ?_⟩
  · rw [step hQ.zero, R.trivObj_eq_le_zero hQ h.field133 h.pair, RFiltration.zero_rFiltration_step_zero]
    split_ifs
    · rw [← LatticeSystem.Sub.pow_unit_eq2 R.T.o, r.pow_eq_top]
    · exact ValLattice.eq_bot6 ((r.fintypeMemLe3 _ Closed2.memAnd_bot_sub_bot_sub.1.1 bot_le).trans Closed2.memAnd_bot_sub_bot_sub.2).le
  · have pure := fun i b => (R.memAnd4 hQ h.field133 h.pair (hs.1 i) b).1
    rw [finiteEq_eq_gt, fn254, R.eq_integral_eqGt_sub hQ h hs]
    refine integral_congr_ae (.of_forall fun b => ?_)
    simp only [dimOfEqGt, iSup_eq_castMat, step (hs.1 _)]
    rw [← r.eq_castMat_eq_gt _ fun i => ⟨(pure i _).1, (pure i _).2.1⟩,
      ← r.fintypeMemLe3 _ (R.eqGt_mem hQ h.field133 h.pair hs b) (R.eqGt_le_pow hQ h.field133 h.pair hs b)]
    rfl
theorem StructUnitFintype.eq103 (hQ : PlusImpIsTame Q) (h : StructUnitFintype Q J Δ) :
    ∃ (M : FinSystem.{0} ℚ) (F : VarPath N → M.F), Struct41 Q J M F ∧
      ∀ (ι : Type) [Fintype ι], M.exists2 (fn92 Q F) ι = Set.univ :=
  let ⟨R⟩ := nonempty_closedVar hQ h h.mul_one_mul
  let ⟨_, _, r⟩ := R.eq103 hQ h
  r.aux228 hQ h

end CoreLib
