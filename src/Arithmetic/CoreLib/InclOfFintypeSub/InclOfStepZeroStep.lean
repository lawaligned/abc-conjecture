module

public import Arithmetic.CoreLib.InclOfFintypeSub.InclOfFintypeSub
public import Arithmetic.CoreLib.Closed.AlongUnitEqGtOneEq
import Arithmetic.CoreLib.RFiltration.IntegrableEqGtStepSubLtZero

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace CoreLib

theorem RFiltration.average_add_average_eq_average_add_average {L : Type*} [ValLattice L] (y y' : RFiltration L) :
    (y ⊔ y').average + (y ⊓ y').average = y.average + y'.average := by
  simp only [RFiltration.average_eq_integral_step]
  rw [← integral_add (RFiltration.integrable_eq_gt_step_sub_lt_zero _) (RFiltration.integrable_eq_gt_step_sub_lt_zero _),
    ← integral_add (RFiltration.integrable_eq_gt_step_sub_lt_zero _) (RFiltration.integrable_eq_gt_step_sub_lt_zero _)]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [RFiltration.step_eq_step6, RFiltration.step_eq2]
  linarith [ModularVal.modular (y.step a) (y'.step a)]

theorem RFiltration.zero_eq_zero21 {L : Type*} [ValLattice L] (y y' : RFiltration L) : (y ⊔ y') ⊓ 0 = y ⊓ 0 ⊔ y' ⊓ 0 := by
  ext a
  simp only [RFiltration.step_eq_step6, RFiltration.step_eq2, RFiltration.zero_rFiltration_step_zero]
  split_ifs <;> simp

namespace Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

private theorem MemAndMem2.eq301 {s : Set (T.Sub ι)} (h : T.MemAndMem2 s S) (h' : T.MemAndMem2 s S') : S = S' :=
  le_antisymm (h.2.2 S' h'.1 h'.2.1) (h'.2.2 S h.1 h.2.1)

private theorem add_eq_add23 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.toSubUnitFintype.fn269 (S ⊔ S') + T.toSubUnitFintype.fn269 (S ⊓ S') = T.toSubUnitFintype.fn269 S + T.toSubUnitFintype.fn269 S' :=
  SubUnitFintype.add_eq_add23 ⟨S, hS⟩ ⟨S', hS'⟩
end Closed2

namespace InclOfFintypeSub
variable {M : FinSystem.{0} ℚ} {T : Closed2} (b : InclOfFintypeSub M T)

def RangeEqGtPowerOf (y : M.F) (n : T.Sub Unit) : Prop := T.MemAndMem2 (Set.range fun β => T.powerOf (-β) (b.inclOf (y.step β))) n

variable {b} {y y' : M.F} {n n' : T.Sub Unit}

private theorem inclOf_mem_unit (S : M.Sub Unit) : b.inclOf S ∈ T.C Unit := (b.pure S).1.1

theorem RangeEqGtPowerOf.le (h : b.RangeEqGtPowerOf y n) (β : ℝ) : T.powerOf (-β) (b.inclOf (y.step β)) ≤ n := h.2.1 _ ⟨β, rfl⟩

theorem RangeEqGtPowerOf.inclOf_le (h : b.RangeEqGtPowerOf y n) : b.inclOf (y.step 0) ≤ n := by
  simpa only [neg_zero, Closed2.powerOf_zero_eq2 (inclOf_mem_unit _)] using h.le 0

theorem RangeEqGtPowerOf.mono (h : b.RangeEqGtPowerOf y n) (h' : b.RangeEqGtPowerOf y' n') (le : y ≤ y') : n ≤ n' :=
  h.2.2 _ h'.1 <| Set.forall_mem_range.2 fun β =>
    ((Closed2.powerOf_le_powerOf_iff _ (inclOf_mem_unit _) (inclOf_mem_unit _)).2 (b.inclOf.mono (le β))).trans (h'.le β)

theorem RangeEqGtPowerOf.aux30 (h : b.RangeEqGtPowerOf y n) (c : ℝ) : b.RangeEqGtPowerOf (y.aux30 c) (T.powerOf (-c) n) := by
  have term : ∀ β, T.powerOf (-(β + c)) (b.inclOf ((y.aux30 c).step (β + c))) =
      T.powerOf (-c) (T.powerOf (-β) (b.inclOf (y.step β))) := fun β => by
    rw [RFiltration.aux_step_eq_step_sub, add_sub_cancel_right, ← Closed2.powerOf_add_powerOf _ _ (inclOf_mem_unit _), neg_add, add_comm]
  refine ⟨T.fintypeMemPowerOf _ _ h.1, ?_, fun B hB up => ?_⟩
  · refine Set.forall_mem_range.2 ((add_right_surjective c).forall.2 fun β => ?_)
    rw [term]
    exact (Closed2.powerOf_le_powerOf_iff _ (T.fintypeMemPowerOf _ _ (inclOf_mem_unit _)) h.1).2 (h.le β)
  · have back : B = T.powerOf (-c) (T.powerOf c B) := by rw [← Closed2.powerOf_add_powerOf _ _ hB, neg_add_cancel, Closed2.powerOf_zero_eq2 hB]
    have x2 := T.fintypeMemPowerOf c B hB
    rw [back, Closed2.powerOf_le_powerOf_iff _ h.1 x2]
    refine h.2.2 _ x2 (Set.forall_mem_range.2 fun    β => ?_)
    rw [← Closed2.powerOf_le_powerOf_iff (-c) (T.fintypeMemPowerOf _ _ (inclOf_mem_unit    _)) x2, ← back, ← term]
    exact up _ ⟨β + c, rfl⟩

variable (hm : M.totalOf = 1)
include hm

theorem rangeEq_zero2 : b.RangeEqGtPowerOf 0 T.o := by
  have ho : T.o ∈ T.C Unit := LatticeSystem.Sub.pow_unit_eq2 T.o ▸ Closed2.mem54
  have top : b.inclOf (⊤ : M.Sub Unit) = T.o := (b.inclOf_top_eq hm).trans (LatticeSystem.Sub.pow_unit_eq2 _)
  refine ⟨ho, Set.forall_mem_range.2 fun β => ?_, fun B _ up => ?_⟩
  · rw [RFiltration.zero_rFiltration_step_zero]
    split_ifs with hβ
    · rw [top]
      exact T.zeroLeImpFintypeMem _ (neg_nonneg.2 hβ) _ ho
    · rw [b.inclOf_bot_eq_bot, Closed2.powerOf_bot_sub_eq_bot]
      exact bot_le
  · simpa only [RFiltration.zero_rFiltration_step_zero, le_refl, ite_true, top, neg_zero, Closed2.powerOf_zero_eq2 ho] using up _ ⟨0, rfl⟩

variable (b) in
theorem rangeEq_and_eq_average (y : M.F) : ∃ n ∈ T.L Unit, b.RangeEqGtPowerOf y n ∧ T.toSubUnitFintype.fn269 n = y.average := by
  have mass : totalOf (M.Sub Unit) = 1 := hm
  have e : (fun β => T.fn262 (b.inclOf (y.step β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) =
      fun β => val (y.step β) - if β < 0 then CoreLib.totalOf (M.Sub Unit) else 0 := by
    simp only [(b.pure _).2, Fintype.card_unit, Nat.cast_one, mass, FinSystem.eq_dimOf]
  rw [RFiltration.average_eq_integral_step, ← e]
  exact Closed2.memAnd_range_eq_gt_powerOf_sub_and (fun β => (b.pure _).1) (fun _ _ le => b.inclOf.mono (y.anti le))
    (e ▸ RFiltration.integrable_eq_gt_step_sub_lt_zero y)

theorem RangeEqGtPowerOf.mem61 (h : b.RangeEqGtPowerOf y n) : n ∈ T.L Unit :=
  let ⟨_, mem, h', _⟩ := b.rangeEq_and_eq_average hm y
  Closed2.MemAndMem2.eq301 h' h ▸ mem

theorem RangeEqGtPowerOf.fn269 (h : b.RangeEqGtPowerOf y n) : T.toSubUnitFintype.fn269 n = y.average :=
  let ⟨_, _, h', fn269⟩ := b.rangeEq_and_eq_average hm y
  Closed2.MemAndMem2.eq301 h' h ▸ fn269

theorem RangeEqGtPowerOf.rangeEq_zero (h : b.RangeEqGtPowerOf y n) : b.RangeEqGtPowerOf (y ⊔ 0) (n ⊔ T.o) := by
  have zero := rangeEq_zero2 (b := b) hm
  obtain ⟨N, -, hN, -⟩ := b.rangeEq_and_eq_average hm (y ⊔ 0)
  suffices e : N = n ⊔ T.o from e ▸ hN
  refine le_antisymm (hN.2.2 _ ((T.C _).sup_mem h.1 zero.1) (Set.forall_mem_range.2 fun β => ?_))
    (sup_le (h.mono hN le_sup_left) (zero.mono hN le_sup_right))
  have term := zero.le β
  rw [RFiltration.zero_rFiltration_step_zero] at term
  rw [RFiltration.step_eq_step6, RFiltration.zero_rFiltration_step_zero]
  split_ifs at term ⊢
  · exact le_sup_of_le_right (by rwa [sup_top_eq])
  · exact le_sup_of_le_left (by simpa only [sup_bot_eq] using h.le β)

theorem RangeEqGtPowerOf.eq_zero_average (h : b.RangeEqGtPowerOf y n) : T.toSubUnitFintype.fn269 (n ⊓ T.o) = (y ⊓ 0).average := by
  have zero := rangeEq_zero2 (b := b) hm
  have e := Closed2.add_eq_add23 (h.mem61 hm) (zero.mem61 hm)
  rw [(h.rangeEq_zero hm).fn269 hm, h.fn269 hm, zero.fn269 hm] at e
  linarith [RFiltration.average_add_average_eq_average_add_average y 0]

theorem RangeEqGtPowerOf.aux41 (h : b.RangeEqGtPowerOf y n) (h' : b.RangeEqGtPowerOf y' n') (e : (y ⊔ y').average ≤ T.toSubUnitFintype.fn269 (n ⊔ n')) :
    b.RangeEqGtPowerOf (y ⊓ y') (n ⊓ n') := by
  obtain ⟨m, mem, hm', fn269⟩ := b.rangeEq_and_eq_average hm (y ⊓ y')
  refine Closed2.eq324 mem ((T.L _).inf_mem (h.mem61 hm) (h'.mem61 hm))
    (le_inf (hm'.mono h inf_le_left) (hm'.mono h' inf_le_right)) ?_ ▸ hm'
  have modular := Closed2.add_eq_add23 (h.mem61 hm) (h'.mem61 hm)
  rw [h.fn269 hm, h'.fn269 hm] at modular
  linarith [RFiltration.average_add_average_eq_average_add_average y y']

theorem RangeEqGtPowerOf.inclOf_step_zero_step (h : b.RangeEqGtPowerOf y n) (h' : b.RangeEqGtPowerOf y' n')
    (e : (y ⊔ y').average ≤ T.toSubUnitFintype.fn269 (n ⊔ n')) : b.inclOf (y.step 0 ⊔ y'.step 0) ≤ n ⊓ T.o ⊔ n' ⊓ T.o := by
  have ho := (rangeEq_zero2 (b := b) hm).mem61 hm
  have hn := (T.L _).inf_mem (h.mem61 hm) ho
  have hn' := (T.L _).inf_mem (h'.mem61 hm) ho
  obtain ⟨N, mem, hN, -⟩ := b.rangeEq_and_eq_average hm (y ⊔ y')
  have eq : n ⊓ T.o ⊔ n' ⊓ T.o = N ⊓ T.o := by
    refine Closed2.eq324 ((T.L _).sup_mem hn hn') ((T.L _).inf_mem mem ho)
      (sup_le (inf_le_inf_right _ (h.mono hN le_sup_left)) (inf_le_inf_right _ (h'.mono hN le_sup_right))) ?_
    have modular := Closed2.add_eq_add23 hn hn'
    have h6 := RFiltration.average_add_average_eq_average_add_average (y ⊓ 0) (y' ⊓ 0)
    rw [← inf_inf_distrib_right, h.eq_zero_average hm, h'.eq_zero_average hm, (h.aux41 hm h' e).eq_zero_average hm] at modular
    rw [← inf_inf_distrib_right, ← RFiltration.zero_eq_zero21] at h6
    rw [hN.eq_zero_average hm]
    linarith
  rw [eq]
  exact le_inf hN.inclOf_le ((b.pure _).1.2.1.trans (LatticeSystem.Sub.pow_unit_eq2 _).le)
end InclOfFintypeSub

end CoreLib
