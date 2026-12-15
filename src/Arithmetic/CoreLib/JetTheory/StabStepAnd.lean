module

public import Arithmetic.CoreLib.JetTheory.MeasurableSetInvRange
import Arithmetic.CoreLib.RFiltration.StepLeStepAdd
import Arithmetic.CoreLib.JetTheory.MapEndEqGtLeISup
import Arithmetic.CoreLib.JetTheory.TendstoEqGtVariableImp

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone CoreLib.ModP
variable {K : Type} [Field K] {M : FinSystem.{0} K}

namespace Struct66
variable (m : Struct66 M)
def two_ne_zeroDefEqGt (k : ℕ) : ImpIdemMulEqNe M := (m.aux496 two_ne_zero k).choose
def eqGtMul2 (k : ℕ) (φ : LabelledNetwork M) : LabelledNetwork M := ((m.two_ne_zeroDefEqGt k).eq_eq_eq fun i => (m.two_ne_zeroDefEqGt k).π i * φ).choose
def iSup2 (k : ℕ) (S : M.Sub Unit) : M.Sub Unit := ⨆ i, (S ⊓ (m.two_ne_zeroDefEqGt k).iSupGeDef i).mapEnd ((m.two_ne_zeroDefEqGt k).π i)
def StabStepAnd (φ φ₀ : LabelledNetwork M) : Prop :=
  (∀ a, Stab φ (m.up.step a)) ∧ Tendsto (fun k => FinSystem.fn262 (m.eqGtMul2 k φ - φ₀)) atTop (𝓝 0)
def TendstoEqGtSpreadStep (x x₀ : M.F) : Prop :=
  ∀ a, Tendsto (fun k => ModularVal.spread (m.iSup2 k (x.step a)) (x₀.step a)) atTop (𝓝 0)

variable {m} {φ ψ φ₀ l2 : LabelledNetwork M} {x y x₀ y₀ : M.F} {S T : M.Sub Unit} {k : ℕ} {c : ℝ}

private theorem twoNe_eq_prOf (m : Struct66 M) (k : ℕ) (i : ℤ) : (m.two_ne_zeroDefEqGt k).π i = m.prOf 2 k i :=
  (m.aux496 two_ne_zero k).choose_spec.1 i
private theorem twoNe_iSup_eq_step (m : Struct66 M) (k : ℕ) (i : ℤ) : (m.two_ne_zeroDefEqGt k).iSupGeDef i = m.up.step (i / 2 ^ k) := by
  simpa [two_ne_zeroDefEqGt] using (m.aux496 two_ne_zero k).choose_spec.2.2.1 i
private theorem twoNe_ltLt_le_step (m : Struct66 M) (k : ℕ) (i : ℤ) : (m.two_ne_zeroDefEqGt k).ltLt i ≤ m.field98.step (-(i / 2 ^ k)) := by
  have lt : (m.two_ne_zeroDefEqGt k).ltLt i = _ := (m.aux496 two_ne_zero k).choose_spec.2.2.2 i
  exact lt.trans_le (iSup₂_le fun b hb => m.field98.anti (by simpa using hb.le))
private theorem stab_iSup (h : ∀ a, Stab φ (m.up.step a)) (k : ℕ) (i : ℤ) : Stab φ ((m.two_ne_zeroDefEqGt k).iSupGeDef i) :=
  twoNe_iSup_eq_step m k i ▸ h _
private theorem stab_twoNe (h : m.Pred37 S) (k : ℕ) (i : ℤ) : Stab ((m.two_ne_zeroDefEqGt k).π i) S := twoNe_eq_prOf m k i ▸ stab_aux2 h _
private theorem eqGt_eq_eqGt_twoNe (m : Struct66 M) (k : ℕ) (φ : LabelledNetwork M) : m.eqGtMul2 k φ = NSClosed.eqGtMul2 (m.two_ne_zeroDefEqGt k) φ := rfl
private theorem iSup_eq_iSup_twoNe (m : Struct66 M) (k : ℕ) (S : M.Sub Unit) : m.iSup2 k S = NSClosed.iSup2 (m.two_ne_zeroDefEqGt k) S := rfl

theorem iSup_le_iSup2 (h : S ≤ T) : m.iSup2 k S ≤ m.iSup2 k T := NSClosed.iSup_le_iSup2 (m.two_ne_zeroDefEqGt k) h
theorem dimOf_iSup_eq_dimOf (S : M.Sub Unit) : FinSystem.dimOf (m.iSup2 k S) = FinSystem.dimOf S := NSClosed.dimOf_iSup_eq_dimOf (m.two_ne_zeroDefEqGt k) S
theorem iSup_eq (h : m.Pred37 S) : m.iSup2 k S = S := NSClosed.iSup_eq (stab_twoNe h k)
theorem eqGt_mul_eq_eqGt_mul_eqGt (h : ∀ a, Stab φ (m.up.step a)) (h' : ∀ a, Stab ψ (m.up.step a)) :
    m.eqGtMul2 k (φ * ψ) = m.eqGtMul2 k φ * m.eqGtMul2 k ψ := NSClosed.eqGt_mul_eq_eqGt_mul_eqGt (stab_iSup h k) (stab_iSup h' k)
theorem iSup_mapEnd_eqGt_le_iSup_mapEnd (h : ∀ a, Stab φ (m.up.step a)) (S : M.Sub Unit) :
    (m.iSup2 k S).mapEnd (m.eqGtMul2 k φ) ≤ m.iSup2 k (S.mapEnd φ) := NSClosed.iSup_mapEnd_eqGt_le_iSup_mapEnd (stab_iSup h k) S

theorem StabStepAnd.one_one : m.StabStepAnd 1 1 :=
  ⟨fun _ => Stab.one_one _, by simp [eqGt_eq_eqGt_twoNe, NSClosed.eqGt_one_eq_one, FinSystem.eq_zero_iff_eq_zero.2 rfl]⟩

private theorem StabStepAnd.trivObj : m.StabStepAnd 0 0 :=
  ⟨fun _ => Stab.trivObj _, by simp [eqGt_eq_eqGt_twoNe, NSClosed.eqGt_zero_eq_zero3, FinSystem.eq_zero_iff_eq_zero.2 rfl]⟩

theorem StabStepAnd.mul (h : m.StabStepAnd φ φ₀) (h' : m.StabStepAnd ψ l2) : m.StabStepAnd (φ * ψ) (φ₀ * l2) := by
  refine ⟨fun a => (h.1 a).mul (h'.1 a), squeeze_zero (fun _ => FinSystem.zero_le38 _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  have split : m.eqGtMul2 k φ * m.eqGtMul2 k ψ - φ₀ * l2 = (m.eqGtMul2 k φ - φ₀) * m.eqGtMul2 k ψ + φ₀ * (m.eqGtMul2 k ψ - l2) := by
    noncomm_ring
  rw [eqGt_mul_eq_eqGt_mul_eqGt h.1 h'.1, split]
  exact (FinSystem.add_le_add14 _ _).trans (add_le_add (FinSystem.mul_le_and_mul_le _ _).1 (FinSystem.mul_le_and_mul_le _ _).2)

private theorem StabStepAnd.add (h : m.StabStepAnd φ φ₀) (h' : m.StabStepAnd ψ l2) : m.StabStepAnd (φ + ψ) (φ₀ + l2) := by
  refine ⟨fun a => (h.1 a).add (h'.1 a), squeeze_zero (fun _ => FinSystem.zero_le38 _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  rw [eqGt_eq_eqGt_twoNe, NSClosed.eqGt_add_eq_eqGt5, add_sub_add_comm]
  exact FinSystem.add_le_add14 _ _

private theorem StabStepAnd.smul (c : K) (h : m.StabStepAnd φ φ₀) : m.StabStepAnd (c • φ) (c • φ₀) := by
  refine ⟨fun a => (h.1 a).smul c, squeeze_zero (fun _ => FinSystem.zero_le38 _) (fun k => ?_) h.2⟩
  rw [eqGt_eq_eqGt_twoNe, NSClosed.eqGt_smul_eq_smul, ← smul_sub]
  exact NSClosed.smul_le2 _ _

private theorem StabStepAnd.aux332 {a a₀ : ℕ → LabelledNetwork M} (h : ∀ n, m.StabStepAnd (a n) (a₀ n)) (hφ : ∀ b, Stab φ (m.up.step b))
    (lim : Tendsto (fun n => FinSystem.fn262 (a n - φ)) atTop (𝓝 0))
    (h6 : Tendsto (fun n => FinSystem.fn262 (a₀ n - φ₀)) atTop (𝓝 0)) : m.StabStepAnd φ φ₀ := by
  refine ⟨hφ, tendsto_order.2 ⟨fun b hb => .of_forall fun _ => hb.trans_le (FinSystem.zero_le38 _), fun ε hε => ?_⟩⟩
  have h8 : 0 < ε / 3 := by positivity
  obtain ⟨n, h₁, h₂⟩ := ((lim.eventually_lt_const h8).and (h6.eventually_lt_const h8)).exists
  filter_upwards [(h n).2.eventually_lt_const h8] with k hk
  have small : FinSystem.fn262 (m.eqGtMul2 k φ - m.eqGtMul2 k (a n)) ≤ FinSystem.fn262 (a n - φ) := by
    rw [NSClosed.sub_eq_sub10, eqGt_eq_eqGt_twoNe, eqGt_eq_eqGt_twoNe, ← NSClosed.eqGt_sub_eq_eqGt_sub_eqGt]
    exact NSClosed.eqGt_le5 (stab_iSup (fun b => ((h n).1 b).aux36 (hφ b)) k)
  linarith [NSClosed.sub_add2 (m.eqGtMul2 k φ) (m.eqGtMul2 k (a n)) φ₀, NSClosed.sub_add2 (m.eqGtMul2 k (a n)) (a₀ n) φ₀]

theorem TendstoEqGtSpreadStep.aux313 (h : m.Pred64 x) : m.TendstoEqGtSpreadStep x x := fun a => by
  simpa only [iSup_eq (h a), ModularVal.spread_eq_zero] using tendsto_const_nhds

private theorem iSup_step_le_step (h : m.Pred64 x₀) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) (k : ℕ) (a : ℝ) :
    m.iSup2 k (x.step a) ≤ x₀.step (a - 1 / 2 ^ k) := by
  refine iSup_le fun i => ?_
  have up : x.step a ⊓ (m.two_ne_zeroDefEqGt k).iSupGeDef i ≤ (x₀ ⊞₂ m.up).step (a + i / 2 ^ k) := by
    rw [twoNe_iSup_eq_step, ← e]
    exact RFiltration.step_le_step_add _ _ _ _
  have keep := stab_twoNe (m.opposite2.pred83 h m.opposite2.pred87 (a + i / 2 ^ k)) k i
  have field98 := ((m.two_ne_zeroDefEqGt k).mapEnd_le_ltLt2 (lt_add_one i)).trans (twoNe_ltLt_le_step m k _)
  refine (le_inf ((LatticeSystem.Sub.mapEnd_le_mapEnd _ up).trans keep) ((mapEnd_le_mapEnd2 _ _).trans field98)).trans ?_
  refine (RFiltration.step_le_step_add _ _ _ _).trans (le_of_eq ?_)
  rw [m.opposite2.eq528 h]
  congr 1
  push_cast
  ring

private theorem tendsto_eq_gt3 (x : M.F) (a : ℝ) :
    Tendsto (fun k : ℕ => val (x.step (a - 1 / 2 ^ k))) atTop (𝓝 (val (x.step a))) := by
  have fn130 : Tendsto (fun k : ℕ => a - 1 / 2 ^ k) atTop (𝓝 a) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_sub a
  have anti : Antitone fun k : ℕ => x.step (a - 1 / 2 ^ k) := fun j k h => x.anti (by gcongr; norm_num)
  have inf : ⨅ k : ℕ, x.step (a - 1 / 2 ^ k) = x.step a := by
    refine le_antisymm ?_ (le_iInf fun k => x.anti (sub_le_self _ (by positivity)))
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨k, hk⟩ := (fn130.eventually_const_lt hb).exists
    exact iInf_le_of_le k (x.anti hk.le)
  exact inf ▸ ValLattice.tendsto_eq_gt_atTop_iInf anti

theorem TendstoEqGtSpreadStep.tendstoEq (h : m.Pred64 x₀) (law : x.lawOn = x₀.lawOn) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) : m.TendstoEqGtSpreadStep x x₀ := by
  intro a
  have lim := ((tendsto_eq_gt3 x₀ a).sub_const (val (x₀.step a))).const_mul 2
  rw [sub_self, mul_zero] at lim
  refine squeeze_zero (fun _ => ModularVal.zero_le_spread2 _ _) (fun k => ?_) lim
  have len : val (m.iSup2 k (x.step a)) = val (x₀.step a) :=
    (dimOf_iSup_eq_dimOf _).trans (by rw [← FinSystem.eq_dimOf, ← RFiltration.real_ici_eq_step, law, RFiltration.real_ici_eq_step])
  have fn103 := ModularVal.le_add18 (m.iSup2 k (x.step a)) (x₀.step (a - 1 / 2 ^ k)) (x₀.step a)
  rw [ModularVal.spread_eq_sub (iSup_step_le_step h e k a), ModularVal.spread_eq_spread2 (x₀.step (a - _)),
    ModularVal.spread_eq_sub (x₀.anti (sub_le_self a (by positivity))), len] at fn103
  linarith

section Sec157
variable (N : Struct66 M) (a : ℝ)
private theorem measurableSet_ici_indicator_one : MeasurableSetInvRange ((Set.Ici a).indicator (1 : ℝ → K)) := .indicator2 measurableSet_Ici
private theorem measurableSet_iio_indicator_one : MeasurableSetInvRange ((Set.Iio a).indicator (1 : ℝ → K)) := .indicator2 measurableSet_Iio

private theorem aux_ici_indicator_one :
    N.aux43 ((Set.Ici a).indicator 1) * N.aux43 ((Set.Ici a).indicator 1) = N.aux43 ((Set.Ici a).indicator 1) := by
  rw [aux43, ← variableImp_mul_eq_variableImp (measurableSet_ici_indicator_one a) (measurableSet_ici_indicator_one a), ← Set.inter_indicator_one, Set.inter_self]

private theorem mapEnd_one_sub_aux : mapEndTopDef (1 - N.aux43 ((Set.Ici a).indicator 1)) ≤ N.field98.step (-a) := by
  have compl : 1 - N.aux43 ((Set.Ici a).indicator 1) = N.aux43 ((Set.Iio a).indicator 1) := by
    rw [sub_eq_iff_eq_add', aux43, aux43, ← variableImp_add_eq_variableImp (measurableSet_ici_indicator_one a) (measurableSet_iio_indicator_one a), ← Set.compl_Ici,
      Set.indicator_self_add_compl, variableImp_one_eq_one]
  rw [compl, ← N.mapEnd_aux_iic_sub, neg_neg, ← Set.inter_eq_right.2 (Set.Iio_subset_Iic_self (a := a)),
    Set.inter_indicator_one, aux43, variableImp_mul_eq_variableImp (.indicator2 measurableSet_Iic) (measurableSet_iio_indicator_one a)]
  exact mapEnd_mul_le_mapEnd _ _

private theorem mapEnd_one_sub_aux_ici_indicator_one (ha : N.up.lawOn {a} = 0) :
    mapEndTopDef (1 - N.aux43 ((Set.Ici a).indicator 1)) = N.field98.step (-a) := by
  refine FinSystem.eq282 (mapEnd_one_sub_aux N a) ?_
  have idem : IsCompl (mapEndTopDef _) (mapEndTopDef _) := LatticeSystem.Sub.isCompl_top_sub_mapEnd (aux_ici_indicator_one N a)
  have add := FinSystem.dimOf_add_dimOf_eq idem
  rw [mapEnd_aux_ici_indicator] at add
  linarith [FinSystem.dimOf_add_dimOf_eq (N.opposite2.isCompl5 ha)]
end Sec157

private theorem StabStepAnd.stabStep_aux_ici_indicator {N N₀ : Struct66 M} (h : N.Pred64 m.up) (up : m.TendstoEqGtSpreadStep N.up N₀.up) (field98 : m.TendstoEqGtSpreadStep N.field98 N₀.field98)
    {a : ℝ} (ha : N₀.up.lawOn {a} = 0) :
    m.StabStepAnd (N.aux43 ((Set.Ici a).indicator 1)) (N₀.aux43 ((Set.Ici a).indicator 1)) := by
  have fn26 := fun b => stab_aux2 (h b) ((Set.Ici a).indicator (1 : ℝ → K))
  refine ⟨fn26, squeeze_zero (fun _ => FinSystem.zero_le38 _) (fun k => ?_) (by simpa using (up a).add (field98 (-a)))⟩
  refine (NSClosed.sub_le_rel_mapEnd (aux_ici_indicator_one N₀ a) _).trans (add_le_add ?_ ?_)
  · rw [mapEnd_aux_ici_indicator, ← N.mapEnd_aux_ici_indicator]
    exact (ModularVal.rel_le_rel7 (NSClosed.mapEnd_eqGt_le_iSup (stab_iSup fn26 k)) _).trans (NSClosed.rel_le_spread _ _)
  · rw [mapEnd_one_sub_aux_ici_indicator_one N₀ a ha, eqGt_eq_eqGt_twoNe, ← NSClosed.eqGt_one_eq_one (m.two_ne_zeroDefEqGt k), ← NSClosed.eqGt_sub_eq_eqGt_sub_eqGt]
    refine (ModularVal.rel_le_rel7 ?_ _).trans (NSClosed.rel_le_spread _ _)
    exact (NSClosed.mapEnd_eqGt_le_iSup (stab_iSup (fun b => (Stab.one_one _).aux36 (fn26 b)) k)).trans
      (iSup_le_iSup2 (mapEnd_one_sub_aux N a))

theorem StabStepAnd.aux43 {N N₀ : Struct66 M} (h : N.Pred64 m.up) (up : m.TendstoEqGtSpreadStep N.up N₀.up) (field98 : m.TendstoEqGtSpreadStep N.field98 N₀.field98) (f : ℝ → K) :
    m.StabStepAnd (N.aux43 f) (N₀.aux43 f) := by
  by_cases hf : MeasurableSetInvRange f
  · have closed : NSClosed.Closed2 fun f : ℝ → K => m.StabStepAnd (variableImpTheorem N.eq5 f) (variableImpTheorem N₀.eq5 f) :=
      { one := by simpa only [variableImp_one_eq_one] using StabStepAnd.one_one
        add := fun f g hf hg p q => by simpa only [variableImp_add_eq_variableImp hf hg] using p.add q
        mul := fun f g hf hg p q => by simpa only [variableImp_mul_eq_variableImp hf hg] using p.mul q
        smul := fun c f hf p => by simpa only [variableImp_smul_eq_smul c hf] using p.smul c
        lim := fun f g hf hg p lim => StabStepAnd.aux332 p (fun b => stab_aux2 (h b) f)
          (NSClosed.tendsto_eq_gt_variableImp _ hf hg lim) (NSClosed.tendsto_eq_gt_variableImp _ hf hg lim) }
    have atoms : {a : ℝ | 0 < N₀.up.lawOn {a}}.Countable := Measure.countable_meas_level_set_pos measurable_id
    exact closed.aux109 (atoms.dense_compl ℝ) (fun a ha => StabStepAnd.stabStep_aux_ici_indicator h up field98 (by simpa using ha)) hf
  · have zero : ∀ n : Struct66 M, n.aux43 f = 0 := fun n => (eq_zero_of_exists_imp n.eq5).choose_spec.2.2.2.2 f hf
    rw [zero, zero]
    exact StabStepAnd.trivObj

private theorem StabStepAnd.tendsto_eq_gt_spread_eq_sub_unit (h : m.StabStepAnd φ φ₀) {S₀ : M.Sub Unit}
    (hS : Tendsto (fun k => ModularVal.spread (m.iSup2 k S) S₀) atTop (𝓝 0)) :
    Tendsto (fun k => ModularVal.spread (L := M.Sub Unit) ((m.iSup2 k S).mapEnd (m.eqGtMul2 k φ)) (S₀.mapEnd φ₀)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => ModularVal.zero_le_spread2 _ _) (fun k => ?_) (by simpa using (h.2.const_mul 2).add hS)
  refine (ModularVal.le_add18 _ ((m.iSup2 k S).mapEnd φ₀) _).trans (add_le_add ?_ (NSClosed.spread_mapEnd_sub_mapEnd_le _ _ _))
  simpa using FinSystem.spread_mapEnd_sub_mapEnd_le (m.eqGtMul2 k φ) φ₀ (m.iSup2 k S)

theorem TendstoEqGtSpreadStep.twistBy {u u₀ : (LabelledNetwork M)ˣ} (h : m.StabStepAnd u.1 u₀.1) (h' : m.StabStepAnd u⁻¹.1 u₀⁻¹.1) (hx : m.TendstoEqGtSpreadStep x x₀) :
    m.TendstoEqGtSpreadStep (eqMapEndOne u • x) (eqMapEndOne u₀ • x₀) := fun a =>
  (h.tendsto_eq_gt_spread_eq_sub_unit (hx a)).congr fun k => by
    rw [eqMap_smul_step_eq, eqMap_smul_step_eq, iSup_eq_iSup_twoNe, iSup_eq_iSup_twoNe, eqGt_eq_eqGt_twoNe,
      NSClosed.iSup_mapEnd_eqGt_one (stab_iSup h.1 k) (stab_iSup h'.1 k)]

theorem struct47 (h : m.StabStepAnd φ φ₀) (hx : m.TendstoEqGtSpreadStep x x₀) (hy : m.TendstoEqGtSpreadStep y y₀) (s : Struct55 φ x y c) :
    Struct55 φ₀ x₀ y₀ c := fun a =>
  ModularVal.le160 (h.tendsto_eq_gt_spread_eq_sub_unit (hx a)) (hy (a - c))
    (.of_forall fun _ => (iSup_mapEnd_eqGt_le_iSup_mapEnd h.1 _).trans (iSup_le_iSup2 (s a)))

theorem aux425 (hx : m.TendstoEqGtSpreadStep x x₀) (hy : m.TendstoEqGtSpreadStep y y₀) (s : Eq7 x y c) : Eq7 x₀ y₀ c :=
  ⟨fun a => ModularVal.le160 (hx a) (hy (a - c)) (.of_forall fun _ => iSup_le_iSup2 (s.1 a)),
    fun a => ModularVal.le160 (hy a) (hx (a - c)) (.of_forall fun _ => iSup_le_iSup2 (s.2 a))⟩
end Struct66

end CoreLib.JetTheory
