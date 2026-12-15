module

public import Arithmetic.CoreLib.Closed.LimUnderAtTopEqGtPow
public import Arithmetic.CoreLib.RFiltration.SmulAverageEqSmul

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib
open MetricCone Convexity RFiltration
namespace Closed2

structure TotalOfEqOne (T : Closed2) (𝔏 : Type) [ValLattice 𝔏] where
  totalOf_eq_one : totalOf 𝔏 = 1
  inclOf : 𝔏 →o T.toLatticeSystem.Sub Unit
  pure : ∀ S, T.MemAndLe (inclOf S)
  inclOfEq : ∀ S, T.fn262 (inclOf S) = val S

namespace TotalOfEqOne
variable {T : Closed2}

theorem mem_unit6 : T.o ∈ T.L Unit := pow_unit_eq2 T.o ▸ T.mem_unit Unit
theorem mem_unit4 : T.o ∈ T.C Unit := T.fintypeLe Unit mem_unit6
theorem one_eq14 : (PosPath.o : T.toSubUnitFintype.X).pt.1 = T.o := pow_unit_eq2 T.o
theorem shift_one_eq_powerOf (r : ℝ) (A : T.L Unit) : (ShiftLattice.shift r A).1 = T.powerOf (-r) A.1 := by
  rw [T.fintypePowerOfOne, neg_neg]; rfl
theorem rank_unit_eq_one : ShiftLattice.rank (T.L Unit) = 1 := by
  change ((Fintype.card Unit : ℕ) : ℝ) = 1
  simp
theorem eq383 {F G : T.toSubUnitFintype.X} (h : F.pt.1 = G.pt.1) : F = G := PosPath.ext (Subtype.ext h)
theorem le237 {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) (h : A ≤ B) :
    T.toSubUnitFintype.fn269 A ≤ T.toSubUnitFintype.fn269 B :=
  (T.toSubUnitFintype.strictMono_eq_gt_one ι).monotone (a := ⟨A, hA⟩) (b := ⟨B, hB⟩) h
theorem powerOf_sub_powerOf_eq {ι : Type} [Fintype ι] {A : T.Sub ι} (hA : A ∈ T.C ι) (c : ℝ) : T.powerOf (-c) (T.powerOf c A) = A := by
  rw [← powerOf_add_powerOf _ _ hA, neg_add_cancel, powerOf_zero_eq2 hA]
theorem eq_one_sub_one (F G : T.toSubUnitFintype.X) (r : ℝ) :
    PosPath.fn87 F G r = T.toSubUnitFintype.fn269 F.pt.1 - T.toSubUnitFintype.fn269 (F.pt.1 ⊓ T.powerOf (-r) G.pt.1) := by
  rw [← shift_one_eq_powerOf]; rfl
theorem eq_one_powerOf_sub (F G : T.toSubUnitFintype.X) (r : ℝ) :
    PosPath.fn87 F G r = T.toSubUnitFintype.fn269 (F.pt.1 ⊔ T.powerOf (-r) G.pt.1) - T.toSubUnitFintype.fn269 (T.powerOf (-r) G.pt.1) := by
  rw [← shift_one_eq_powerOf, PosPath.fn87, ModularVal.rel_eq_sub]; rfl

variable {𝔏 : Type} [ValLattice 𝔏] (P : T.TotalOfEqOne 𝔏) {s s' : ℝ → 𝔏} {n n' : T.Sub Unit}

theorem inclOf_mem_unit (S : 𝔏) : P.inclOf S ∈ T.C Unit := (P.pure S).1
theorem inclOf_le2 (S : 𝔏) : P.inclOf S ≤ T.o := pow_unit_eq2 T.o ▸ (P.pure S).2.1
theorem inclOf_top_eq : P.inclOf ⊤ = T.o := by
  rw [← pow_unit_eq2 T.o]
  refine (P.pure ⊤).eq135 memAnd_pow_pow.1 (P.pure ⊤).2.1 ?_
  rw [memAnd_pow_pow.2, P.inclOfEq, ← totalOf, P.totalOf_eq_one]
  simp
theorem inclOf_bot_eq_bot : P.inclOf ⊥ = ⊥ :=
  (memAnd_bot_sub_bot_sub.1.eq135 (P.pure ⊥) bot_le (by rw [memAnd_bot_sub_bot_sub.2, P.inclOfEq, ValLattice.val_bot])).symm

def RangeEqGtPowerOf (s : ℝ → 𝔏) (n : T.Sub Unit) : Prop := IsLUB (range fun β : ℝ => T.powerOf (-β) (P.inclOf (s β))) n

theorem eq_gt8 (hs : Struct12 s) : ∃ n ∈ T.L Unit, P.RangeEqGtPowerOf s n ∧ T.toSubUnitFintype.fn269 n = ∫ β, fn162 s β := by
  have e : (fun β => T.fn262 (P.inclOf (s β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) = fn162 s := by
    funext β
    simp [fn162, P.inclOfEq, P.totalOf_eq_one]
  have anti : Antitone fun β => P.inclOf (s β) := P.inclOf.monotone.comp_antitone hs.anti
  obtain ⟨n, hn, sup, fn269⟩ := memAnd_range_eq_gt_powerOf_sub_and (fun β => P.pure (s β)) anti (e ▸ hs.integrable5)
  obtain ⟨a, ha⟩ := hs.low
  exact ⟨n, hn, isLUB_range_eq_gt (fun β => P.pure (s β)) anti ⟨a, by rw [ha, P.inclOf_top_eq, pow_unit_eq2]⟩ sup hn, e ▸ fn269⟩

variable {P}
theorem RangeEqGtPowerOf.le (h : P.RangeEqGtPowerOf s n) (β : ℝ) : T.powerOf (-β) (P.inclOf (s β)) ≤ n := h.1 (mem_range_self β)
theorem RangeEqGtPowerOf.le110 (h : P.RangeEqGtPowerOf s n) {U : T.Sub Unit} (hU : ∀ β, T.powerOf (-β) (P.inclOf (s β)) ≤ U) : n ≤ U :=
  h.2 (forall_mem_range.2 hU)
theorem RangeEqGtPowerOf.mem53 (h : P.RangeEqGtPowerOf s n) (hs : Struct12 s) : n ∈ T.L Unit :=
  let ⟨_, hm, h', _⟩ := P.eq_gt8 hs
  h'.unique h ▸ hm
theorem RangeEqGtPowerOf.mem_unit9 (h : P.RangeEqGtPowerOf s n) (hs : Struct12 s) : n ∈ T.C Unit := T.fintypeLe Unit (h.mem53 hs)
theorem RangeEqGtPowerOf.fn269 (h : P.RangeEqGtPowerOf s n) (hs : Struct12 s) : T.toSubUnitFintype.fn269 n = ∫ β, fn162 s β :=
  let ⟨_, _, h', fn94⟩ := P.eq_gt8 hs
  h'.unique h ▸ fn94
theorem RangeEqGtPowerOf.mono (h : P.RangeEqGtPowerOf s n) (h' : P.RangeEqGtPowerOf s' n') (le : ∀ β, s β ≤ s' β) : n ≤ n' :=
  h.le110 fun β => ((powerOf_le_powerOf_iff _ (P.inclOf_mem_unit _) (P.inclOf_mem_unit _)).2 (P.inclOf.monotone (le β))).trans (h'.le β)

private theorem RangeEqGtPowerOf.le_powerOf_sub {c : ℝ} (h : P.RangeEqGtPowerOf (fun β => s (β - c)) n') (h' : P.RangeEqGtPowerOf s n)
    (hn : n ∈ T.C Unit) : n' ≤ T.powerOf (-c) n :=
  h.le110 fun β => by
    rw [show -β = -c + -(β - c) by ring, powerOf_add_powerOf _ _ (P.inclOf_mem_unit _)]
    exact (powerOf_le_powerOf_iff _ (T.fintypeMemPowerOf _ _ (P.inclOf_mem_unit _)) hn).2 (h'.le _)

theorem RangeEqGtPowerOf.powerOf (h : P.RangeEqGtPowerOf s n) (hs : Struct12 s) (c : ℝ) : P.RangeEqGtPowerOf (fun β => s (β - c)) (T.powerOf (-c) n) := by
  obtain ⟨m, hm, h', -⟩ := P.eq_gt8 (hs.aux36 c)
  have h6 := T.fintypeLe Unit hm
  have back : n ≤ T.powerOf (- -c) m := RangeEqGtPowerOf.le_powerOf_sub (s := fun β => s (β - c)) (by simpa using h) h' h6
  have := (powerOf_le_powerOf_iff (-c) (h.mem_unit9 hs) (T.fintypeMemPowerOf _ _ h6)).2 back
  rw [neg_neg, powerOf_sub_powerOf_eq h6] at this
  rwa [le_antisymm this (h'.le_powerOf_sub h (h.mem_unit9 hs))]

theorem RangeEqGtPowerOf.aux20 (h : P.RangeEqGtPowerOf s n) (h' : P.RangeEqGtPowerOf s' n') (cmp : ∀ β, s β ≤ s' β ∨ s' β ≤ s β) :
    P.RangeEqGtPowerOf (fun β => s β ⊔ s' β) (n ⊔ n') := by
  have e : ∀ β, T.powerOf (-β) (P.inclOf (s β ⊔ s' β)) = T.powerOf (-β) (P.inclOf (s β)) ⊔ T.powerOf (-β) (P.inclOf (s' β)) := fun β => by
    rw [← powerOf_eq_powerOf _ (P.inclOf_mem_unit _) (P.inclOf_mem_unit _)]
    rcases cmp β with le | le
    · rw [sup_eq_right.2 le, sup_eq_right.2 (P.inclOf.monotone le)]
    · rw [sup_eq_left.2 le, sup_eq_left.2 (P.inclOf.monotone le)]
  refine ⟨forall_mem_range.2 fun β => (e β).trans_le (sup_le_sup (h.le β) (h'.le β)), fun U hU => ?_⟩
  have hU' := fun β => (e β).ge.trans (hU (mem_range_self β))
  exact sup_le (h.le110 fun β => le_sup_left.trans (hU' β)) (h'.le110 fun β => le_sup_right.trans (hU' β))

theorem RangeEqGtPowerOf.eq303 (h : P.RangeEqGtPowerOf s n) (hs : Struct12 s) : ∃ F : T.toSubUnitFintype.X, F.pt.1 = n := by
  obtain ⟨R, -, low, high⟩ := hs.and2
  refine Closed2.eq303 (h.mem53 hs) (φ := R) ⟨?_, h.le110 fun β => ?_⟩
  · simpa only [low _ le_rfl, P.inclOf_top_eq, neg_neg] using h.le (-R)
  · rcases le_total β R with hβ | hβ
    · exact ((powerOf_le_powerOf_iff _ (P.inclOf_mem_unit _) mem_unit4).2 (P.inclOf_le2 _)).trans (powerOf_le_powerOf2 (neg_le_neg hβ) mem_unit4)
    · rw [high β hβ, P.inclOf_bot_eq_bot, powerOf_bot_sub_eq_bot]
      exact bot_le

theorem rangeEq_zero2 : P.RangeEqGtPowerOf (0 : RFiltration 𝔏).step T.o := by
  refine ⟨forall_mem_range.2 fun β => ?_, fun U hU => ?_⟩
  · rw [zero_rFiltration_step_zero]
    split_ifs with h
    · rw [P.inclOf_top_eq]
      exact T.zeroLeImpFintypeMem _ (neg_nonneg.2 h) _ mem_unit4
    · rw [P.inclOf_bot_eq_bot, powerOf_bot_sub_eq_bot]
      exact bot_le
  · simpa only [zero_rFiltration_step_zero, le_refl, ite_true, P.inclOf_top_eq, neg_zero, powerOf_zero_eq2 mem_unit4] using hU (mem_range_self 0)

variable {y y' : RFiltration 𝔏} {F G : T.toSubUnitFintype.X}

theorem RangeEqGtPowerOf.le252 (h : P.RangeEqGtPowerOf y.step F.pt.1) (h' : P.RangeEqGtPowerOf y'.step G.pt.1) (hy : Struct12 y.step)
    (hy' : Struct12 y'.step) (r : ℝ) : PosPath.fn87 F G r ≤ RFiltration.fn87 y y' r := by
  obtain ⟨m, hm, hj, fn269⟩ := P.eq_gt8 (hy.aux41 (hy'.aux36 r))
  have le : m ≤ F.pt.1 ⊓ T.powerOf (-r) G.pt.1 :=
    le_inf (hj.mono h fun _ => inf_le_left) (hj.mono (h'.powerOf hy' r) fun _ => inf_le_right)
  rw [eq_one_sub_one, RFiltration.fn87, hy.integral_rel_eq_integral (hy'.aux36 r), ← fn269, h.fn269 hy]
  exact sub_le_sub_left (le237 hm ((T.L Unit).inf_mem F.pt.2 (powerOf_mem _ G.pt.2)) le) _

theorem RangeEqGtPowerOf.eq_sub (h : P.RangeEqGtPowerOf y.step F.pt.1) (h' : P.RangeEqGtPowerOf y'.step G.pt.1) (hy : Struct12 y.step)
    (hy' : Struct12 y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) (r : ℝ) :
    PosPath.fn87 F G r = RFiltration.fn87 y y' r := by
  rw [eq_one_powerOf_sub, RFiltration.fn87, hy.integral_rel_eq_integral_eq_gt_sub (hy'.aux36 r), (h'.powerOf hy' r).fn269 (hy'.aux36 r),
    (h.aux20 (h'.powerOf hy' r) fun _ => cmp _ _).fn269 (hy.aux20 (hy'.aux36 r))]

theorem RangeEqGtPowerOf.dist_le4 (h : P.RangeEqGtPowerOf y.step F.pt.1) (h' : P.RangeEqGtPowerOf y'.step G.pt.1) (hy : Struct12 y.step)
    (hy' : Struct12 y'.step) : dist F G ≤ dist y y' := by
  rw [PosPath.dist_eq_sqrt_mul_integral_ioi_zero, RFiltration.dist_eq_sqrt_mul_integral_ioi_zero]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (integral_mono
    ((PosPath.integrableOn_ioi_zero3 F G).add (PosPath.integrableOn_ioi_zero3 G F))
    ((hy.integrableOn_ioi_zero3 hy').add (hy'.integrableOn_ioi_zero3 hy)) fun r => ?_) zero_le_two)
  exact add_le_add (h.le252 h' hy hy' r) (h'.le252 h hy' hy r)

theorem RangeEqGtPowerOf.dist_eq_dist10 (h : P.RangeEqGtPowerOf y.step F.pt.1) (h' : P.RangeEqGtPowerOf y'.step G.pt.1) (hy : Struct12 y.step)
    (hy' : Struct12 y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) : dist F G = dist y y' := by
  simp only [PosPath.dist_eq_sqrt_mul_integral_ioi_zero, RFiltration.dist_eq_sqrt_mul_integral_ioi_zero, h.eq_sub h' hy hy' cmp, h'.eq_sub h hy' hy fun a b => (cmp b a).symm]

theorem RangeEqGtPowerOf.dist_eq_nrm (h : P.RangeEqGtPowerOf y.step F.pt.1) (hy : Struct12 y.step) : dist F PosPath.o = nrm y := by
  refine h.dist_eq_dist10 (one_eq14 (T := T) ▸ rangeEq_zero2) hy zero_rFiltration_zero.fn196 fun a b => ?_
  rw [zero_rFiltration_step_zero]
  split_ifs
  exacts [.inl le_top, .inr bot_le]

variable (P) in
theorem of_exists_rFiltration : ∃ rFiltrationImp : RFiltration 𝔏 → T.toSubUnitFintype.X, Continuous rFiltrationImp ∧
    ∀ y : RFiltration 𝔏, (range y.step).Finite → P.RangeEqGtPowerOf y.step (rFiltrationImp y).pt.1 := by
  have ex : ∀ y : {y : RFiltration 𝔏 | (range y.step).Finite}, ∃ F : T.toSubUnitFintype.X, P.RangeEqGtPowerOf y.1.step F.pt.1 := fun y => by
    obtain ⟨n, -, hn, -⟩ := P.eq_gt8 (struct_step y.2)
    obtain ⟨F, rfl⟩ := hn.eq303 (struct_step y.2)
    exact ⟨F, hn⟩
  choose f hf using ex
  have subLe : LipschitzWith 1 f := LipschitzWith.mk_one fun y y' =>
    (hf y).dist_le4 (hf y') (struct_step y.2) (struct_step y'.2)
  refine ⟨dense_rFiltration_abs_range_step_finite.extend f,
    (dense_rFiltration_abs_range_step_finite.uniformContinuous_extend subLe.uniformContinuous).continuous, fun y hy => ?_⟩
  rw [dense_rFiltration_abs_range_step_finite.extend_eq subLe.continuous ⟨y, hy⟩]
  exact hf ⟨y, hy⟩

end TotalOfEqOne
end Closed2
end CoreLib
