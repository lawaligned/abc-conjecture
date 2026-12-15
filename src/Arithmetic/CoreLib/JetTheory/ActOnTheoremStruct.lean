module

public import Arithmetic.CoreLib.JetTheory.NonemptyFinSystem
public import Arithmetic.CoreLib.JetTheory.MeasurableSetAbsLeSetDef
import Arithmetic.CoreLib.JetTheory.EqPullbackUnitMapEndActOn
import Arithmetic.CoreLib.NSAux.DimOfEqMapEndEq
import Arithmetic.CoreLib.LatticeSystem.EqOneZeroTheoremCommRing

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp
open FinSystem LatticeSystem

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FinSystem.{0} (Fpbar p)} {κ : ℝ}

namespace Struct20
variable (X : Struct20 p Ω j κ)
theorem mapEnd_le_of_univ_eq : X.e Set.univ = 1 ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → X.e (E ∩ F) = X.e E * X.e F) ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → X.e (E ∪ F) = X.e E + X.e F) ∧
    (∀ E, MeasurableSet E → Sub.mapEnd (X.e E) ⊤ = X.C.cell E) ∧
    ∀ S, X.C.Pred37 S ↔ ∀ E, MeasurableSet E → Sub.mapEnd (X.e E) S ≤ S := (mapEnd_le_of_exists_set X.C).choose_spec
theorem le271 (P : Struct39) : X.fn272 P ≤ X.M P :=
  X.C.le174 (P.measurableSet_absLe_set_def2.diff P.measurableSet_interAbs_set_def) P.measurableSet_absLe_set_def2 Set.sdiff_subset.eventuallyLE
abbrev Pred34 (P : Struct39) : FinSystem.{0} (Fpbar p) := Ω.theoremFintypeImp (X.fn272 P) (X.M P) (X.le271 P)
abbrev translate (P : Struct39) (S : Ω.Sub Unit) : (X.Pred34 P).Sub Unit := eqPullbackSelMat (X.le271 P) Unit S
def fn24 (P : Struct39) (D : ℕ) (ω : Def2 B) (β : B) : ℤ := ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(ω β).1 * (p : ℝ) ^ D⌋

private theorem le135 {E F : Set (Def2 B)} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    X.C.cell E ≤ X.C.cell F := X.C.le174 hE hF h.eventuallyLE

private theorem cell_mapEnd_eq_cell {E F : Set (Def2 B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (X.C.cell F).mapEnd (X.e E) = X.C.cell (E ∩ F) := by
  rw [← X.mapEnd_le_of_univ_eq.2.2.2.1 F hF, ← Sub.mapEnd_mul_eq_mapEnd, ← X.mapEnd_le_of_univ_eq.2.1 E F hE hF, X.mapEnd_le_of_univ_eq.2.2.2.1 _ (hE.inter hF)]

private def Stab (f : Ω.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (E : Set (Def2 B)) : Prop :=
  MeasurableSet E ∧ (X.C.cell E).mapEnd f ≤ X.C.cell E

variable {X} in
private theorem Stab.inter2 {f : Ω.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {E F : Set (Def2 B)} (hE : X.Stab f E) (hF : X.Stab f F) :
    X.Stab f (E ∩ F) := by
  refine ⟨hE.1.inter hF.1, ?_⟩
  rw [X.C.measurableSetImpMeasurableSet E F hE.1 hF.1]
  exact le_inf ((NSAux9.mapEnd_le_mapEnd f inf_le_left).trans hE.2) ((NSAux9.mapEnd_le_mapEnd f inf_le_right).trans hF.2)

variable {X} in
private theorem Stab.union2 {f : Ω.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {E F : Set (Def2 B)} (hE : X.Stab f E) (hF : X.Stab f F) :
    X.Stab f (E ∪ F) := by
  refine ⟨hE.1.union hF.1, ?_⟩
  rw [X.C.measurableSetImpMeasurableSetImpCell E F hE.1 hF.1]
  exact (Sub.galoisConnection_mapEnd_eq_oneComap f).l_sup.trans_le (sup_le_sup hE.2 hF.2)

private theorem stab_mem {f : Ω.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {E : B → Set (Def2 B)} (hE : ∀ β, X.Stab f (E β)) (s : Finset B) :
    X.Stab f (⋂ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => simpa using ⟨MeasurableSet.univ, le_top.trans X.C.cellUnivEq.ge⟩
  | insert β s _ ih => simpa only [Finset.set_biInter_insert] using (hE β).inter2 ih

private theorem stab_mem2 {f : Ω.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {E : B → Set (Def2 B)} (hE : ∀ β, X.Stab f (E β)) (s : Finset B) :
    X.Stab f (⋃ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact ⟨MeasurableSet.empty, by rw [X.C.cell_empty_eq_bot]; exact (Sub.galoisConnection_mapEnd_eq_oneComap f).l_bot.le⟩
  | insert β s _ ih => simpa only [Finset.set_biUnion_insert] using (hE β).union2 ih

private theorem stab2 {f : Ω.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {E : Set (Def2 B)} (hE : MeasurableSet E)
    (h : Commute f (X.e E)) : X.Stab f E := by
  refine ⟨hE, ?_⟩
  rw [← X.mapEnd_le_of_univ_eq.2.2.2.1 E hE, ← Sub.mapEnd_mul_eq_mapEnd, h.eq]
  exact NSAux9.top_sub_mapEnd_mul_le_top_sub _ _

omit [Fintype B] [DecidableEq B] in
private theorem measurable_def_eq_gt (β : B) : Measurable fun ω : Def2 B => (ω β).1 := (measurable_pi_apply β).fst
omit [Fintype B] [DecidableEq B] in
private theorem measurable_def_eq_gt2 (β : B) : Measurable fun ω : Def2 B => (ω β).2 := (measurable_pi_apply β).snd

private theorem mem_carrierEq (P : Struct39) {f : Ω.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}
    (fn94 : ∀ F : Set (B → ℝ), MeasurableSet F → Commute f (X.e (add2 ⁻¹' F)))
    (hx : ∀ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).mapEnd f ≤ X.C.cell {ω | a ≤ (ω β).2}) :
    f ∈ carrierEqAbs6 (X.fn272 P) (X.M P) := by
  have cardMulCard : ∀ β (a : ℝ), X.Stab f {ω | a ≤ add2 ω β} := fun β a =>
    have hF : MeasurableSet {v : B → ℝ | a ≤ v β} := measurableSet_le measurable_const (measurable_pi_apply β)
    X.stab2 (measurable_add_def_imp hF) (fn94 _ hF)
  have h6 : ∀ β (a : ℝ), X.Stab f {ω | a ≤ (ω β).2} := fun β a =>
    ⟨measurableSet_le measurable_const (measurable_def_eq_gt2 β), hx β a⟩
  have hM : X.Stab f P.absLeAddAndZero := by
    convert X.stab_mem (fun β => (cardMulCard β P.A).inter2 (h6 β 0)) Finset.univ using 1
    ext ω
    simp [Struct39.absLeAddAndZero]
  have hK : X.Stab f (P.absLeAddAndZero \ P.interAbsZero) := by
    convert hM.inter2 (X.stab_mem2 (fun β => (cardMulCard β (P.A + P.Δ)).union2 (h6 β P.R)) Finset.univ) using 1
    ext ω
    simp only [Struct39.absLeAddAndZero, Struct39.interAbsZero, Struct39.absLeAdd, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_univ,
      Set.iUnion_true, Set.mem_iUnion, Set.mem_union]
    refine and_congr_right fun h => ⟨fun h' => ?_, fun ⟨β, hβ⟩ h' => ?_⟩
    · by_contra ne
      simp only [not_exists, not_or, not_le] at ne
      exact h' ⟨fun β => ⟨(h β).1, (ne β).1⟩, fun β => ⟨(h β).2, (ne β).2⟩⟩
    · exact hβ.elim (h'.1 β).2.not_ge (h'.2 β).2.not_ge
  exact ⟨hM.2, hK.2⟩

private theorem mem_carrierEq3 (P : Struct39) {E : Set (Def2 B)} (hE : MeasurableSet E) : X.e E ∈ carrierEqAbs6 (X.fn272 P) (X.M P) :=
  ⟨(X.mapEnd_le_of_univ_eq.2.2.2.2 _).1 (X.C.pred_cell P.measurableSet_absLe_set_def2) E hE,
    (X.mapEnd_le_of_univ_eq.2.2.2.2 _).1 (X.C.pred_cell (P.measurableSet_absLe_set_def2.diff P.measurableSet_interAbs_set_def)) E hE⟩

private theorem translate_cell_le_translate_cell (P : Struct39) {E F : Set (Def2 B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.interAbsZero ⊆ F) : X.translate P (X.C.cell E) ≤ X.translate P (X.C.cell F) := by
  have hM : MeasurableSet (P.absLeAddAndZero : Set (Def2 B)) := P.measurableSet_absLe_set_def2
  have hK := hM.diff P.measurableSet_interAbs_set_def
  rw [NSActOn.unit_le_unit, M, fn272, ← X.C.measurableSetImpMeasurableSet _ _ hE hM, ← X.C.measurableSetImpMeasurableSet _ _ hF hM,
    ← X.C.measurableSetImpMeasurableSetImpCell _ _ (hF.inter hM) hK]
  refine X.le135 (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR : ω ∈ P.interAbsZero
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

private def actOnTheoremStruct (P : Struct39) (E : Set (Def2 B)) : (X.Pred34 P).toLatticeSystem.carrierEqAbsExistsMemMul_mem' := NSActOn.actOn (X.le271 P) (X.e E)

private theorem mapEnd_actOn_top_eq (P : Struct39) {E : Set (Def2 B)} (hE : MeasurableSet E) :
    Sub.mapEnd (X.actOnTheoremStruct P E) ⊤ = X.translate P (X.C.cell E) := by
  have hM : MeasurableSet (P.absLeAddAndZero : Set (Def2 B)) := P.measurableSet_absLe_set_def2
  have cut : (X.M P).mapEnd (X.e E) = X.C.cell (E ∩ P.absLeAddAndZero) := X.cell_mapEnd_eq_cell hE hM
  rw [← NSActOn.top_unit_top_eq_top (X.le271 P), actOnTheoremStruct, NSActOn.eqPullback_unit_mapEnd_actOn (X.mem_carrierEq3 P hE) le_rfl, cut]
  exact le_antisymm (X.translate_cell_le_translate_cell P (hE.inter hM) hE fun ω hω => hω.1.1)
    (X.translate_cell_le_translate_cell P hE (hE.inter hM) fun ω hω => ⟨hω.1, fun β => ⟨(hω.2.1 β).1, (hω.2.2 β).1⟩⟩)

private theorem actOn_eq_zero (P : Struct39) {E : Set (Def2 B)} (hE : MeasurableSet E) (h : E ∩ P.interAbsZero ⊆ ∅) : X.actOnTheoremStruct P E = 0 := by
  rw [← NSAux9.top_sub_unit_mapEnd_eq_bot_iff, X.mapEnd_actOn_top_eq P hE, ← le_bot_iff, ← eqPullback_bot_eq_bot (X.le271 P) Unit, ← X.C.cell_empty_eq_bot]
  exact X.translate_cell_le_translate_cell P hE .empty h

private theorem actOn_inter_eq_actOn (P : Struct39) {E F : Set (Def2 B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    X.actOnTheoremStruct P (E ∩ F) = X.actOnTheoremStruct P E * X.actOnTheoremStruct P F := by
  rw [actOnTheoremStruct, X.mapEnd_le_of_univ_eq.2.1 E F hE hF, NSActOn.actOn_mul_eq_actOn2 (X.mem_carrierEq3 P hE) (X.mem_carrierEq3 P hF), actOnTheoremStruct, actOnTheoremStruct]

private theorem actOn_union_eq_actOn (P : Struct39) {E F : Set (Def2 B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : X.actOnTheoremStruct P (E ∪ F) = X.actOnTheoremStruct P E + X.actOnTheoremStruct P F := by
  rw [actOnTheoremStruct, X.mapEnd_le_of_univ_eq.2.2.1 E F hE hF h, NSActOn.actOn_add_eq_actOn_add_actOn (X.mem_carrierEq3 P hE) (X.mem_carrierEq3 P hF), actOnTheoremStruct, actOnTheoremStruct]

private theorem actOn_eq_actOn3 (P : Struct39) {E F : Set (Def2 B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.interAbsZero = F ∩ P.interAbsZero) : X.actOnTheoremStruct P E = X.actOnTheoremStruct P F := by
  have hR : MeasurableSet (P.interAbsZero : Set (Def2 B)) := P.measurableSet_interAbs_set_def
  have cut : ∀ E, MeasurableSet E → X.actOnTheoremStruct P E = X.actOnTheoremStruct P (E ∩ P.interAbsZero) := fun E hE => by
    conv_lhs => rw [← Set.inter_union_sdiff E P.interAbsZero]
    rw [X.actOn_union_eq_actOn P (hE.inter hR) (hE.diff hR) (Set.disjoint_sdiff_right.mono_left Set.inter_subset_right),
      X.actOn_eq_zero P (hE.diff hR) fun ω hω => hω.1.2 hω.2, add_zero]
  rw [cut E hE, cut F hF, h]

variable (p) in
private def eq20 (P : Struct39) (D : ℕ) (H : Set (B → ℕ)) : Set (Def2 B) := {ω | ∃ h ∈ H, ∀ β, fn24 (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSet_eq (D : ℕ) (k : B → ℤ) : MeasurableSet (eq45 (p := p) D k) := by
  have m : Measurable fun (ω : Def2 B) β => ⌊(ω β).1 * (p : ℝ) ^ D⌋ :=
    Measurable.of_eval fun β => ((measurable_def_eq_gt β).mul_const _).floor
  exact m (MeasurableSet.of_discrete (s := {k' | ∀ β, k' β = k β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSet5 (P : Struct39) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (eq20 p P D H) := by
  have m : Measurable (fn24 (p := p) P D : Def2 B → B → ℤ) :=
    Measurable.of_eval fun β => ((measurable_def_eq_gt β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

variable (p) in
private def fn162 (P : Struct39) (D : ℕ) (h : B → ℕ) : B → ℤ := fun β => ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - h β

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem eq380 (P : Struct39) (D : ℕ) (h : B → ℕ) : eq20 p P D {h} = eq45 (p := p) D (fn162 p P D h) := by
  ext ω
  simp only [eq20, eq45, fn162, fn24, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
  exact forall_congr' fun β => by omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem union_eq_union (P : Struct39) (D : ℕ) (H H' : Set (B → ℕ)) :
    eq20 p P D (H ∪ H') = eq20 p P D H ∪ eq20 p P D H' := by
  ext ω
  simp only [eq20, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or]

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem disjoint4 (P : Struct39) (D : ℕ) {H H' : Set (B → ℕ)} (h : Disjoint H H') :
    Disjoint (eq20 p P D H) (eq20 p P D H') := by
  rw [Set.disjoint_left]
  rintro ω ⟨a, ha, fieldMulEqProdFinPow⟩ ⟨b, hb, mulSubEq⟩
  obtain rfl : a = b := funext fun β => Nat.cast_injective (R := ℤ) ((fieldMulEqProdFinPow β).symm.trans (mulSubEq β))
  exact Set.disjoint_left.1 h ha hb

variable (p B) in
private def box (P : Struct39) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem mem_box (P : Struct39) (D : ℕ) {ω : Def2 B} (hω : ω ∈ P.interAbsZero) : ω ∈ eq20 p P D (box B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have le_le : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have fn94 := hω.1 β
    have hx := hω.2 β
    simp only [add2] at fn94
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [fn94.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [fn94.2, hx.1]) hq)⟩
  refine ⟨fun β => (fn24 (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_), fun β => ?_⟩
  · have := le_le β
    rw [Finset.mem_range, fn24]
    omega
  · have := le_le β
    simp only [fn24]
    omega

omit [Fact p.Prime] in
private theorem inter_box_inter_interAbs (P : Struct39) (D : ℕ) (H : Set (B → ℕ)) :
    eq20 p P D (H ∩ box B p P D) ∩ P.interAbsZero = eq20 p P D H ∩ P.interAbsZero := by
  refine Set.Subset.antisymm (fun ω ⟨⟨h, hh, e⟩, hω⟩ => ⟨⟨h, hh.1, e⟩, hω⟩) fun ω ⟨⟨h, hh, e⟩, hω⟩ => ?_
  obtain ⟨h', hh', e'⟩ := mem_box (p := p) P D hω
  obtain rfl : h = h' := funext fun β => Nat.cast_injective (R := ℤ) ((e β).symm.trans (e' β))
  exact ⟨⟨h, ⟨hh, hh'⟩, e⟩, hω⟩

private theorem sum_mem_actOn_eq (P : Struct39) (D : ℕ) (s : Finset (B → ℕ)) :
    ∑ h ∈ s, X.actOnTheoremStruct P (eq20 p P D {h}) = X.actOnTheoremStruct P (eq20 p P D s) := by
  induction s using Finset.induction_on with
  | empty => exact (X.actOn_eq_zero P (measurableSet5 P D _) fun ω ⟨⟨h, hh, _⟩, _⟩ => by simp at hh).symm
  | insert h s hs ih =>
    rw [Finset.sum_insert hs, ih, Finset.coe_insert, Set.insert_eq, union_eq_union, X.actOn_union_eq_actOn P
      (measurableSet5 P D _) (measurableSet5 P D _) (disjoint4 P D (Set.disjoint_singleton_left.2 hs))]

private theorem mem_box2 (P : Struct39) (D : ℕ) (h : B → ℕ) (ne : X.actOnTheoremStruct P (eq20 p P D {h}) ≠ 0) :
    h ∈ box B p P D := by
  by_contra hh
  refine ne (X.actOn_eq_zero P (measurableSet5 P D _) ?_)
  rw [← inter_box_inter_interAbs]
  rintro ω ⟨⟨h', ⟨rfl, hb⟩, -⟩, -⟩
  exact hh hb

private def eqGt21 (P : Struct39) (D : ℕ) : (B → ℕ) →₀ (X.Pred34 P).toLatticeSystem.carrierEqAbsExistsMemMul_mem' :=
  Finsupp.onFinset (box B p P D) (fun h => X.actOnTheoremStruct P (eq20 p P D {h})) (X.mem_box2 P D)

private theorem eqGt_sum_eq_gt (P : Struct39) (D : ℕ) : (X.eqGt21 P D).sum (fun _ f => f) = 1 := by
  rw [eqGt21, Finsupp.onFinset_sum _ fun _ => rfl, sum_mem_actOn_eq,
    X.actOn_eq_actOn3 P (measurableSet5 P D _) .univ, actOnTheoremStruct, X.mapEnd_le_of_univ_eq.1, NSActOn.actOn_one_matrix_eq2]
  rw [Set.univ_inter, Set.inter_eq_right]
  exact fun ω => mem_box P D

private def eqEq19 (P : Struct39) (D : ℕ) : Eq6 (X.Pred34 P) (B → ℕ) where
  π := X.eqGt21 P D
  idem h := (X.actOn_inter_eq_actOn P (measurableSet5 P D _) (measurableSet5 P D _)).symm.trans (by rw [Set.inter_self]; rfl)
  neImpImp h h' ne := (X.actOn_inter_eq_actOn P (measurableSet5 P D _) (measurableSet5 P D _)).symm.trans (by
    rw [(disjoint4 P D (Set.disjoint_singleton.2 ne)).inter_eq]
    exact X.actOn_eq_zero P .empty Set.inter_subset_left)
  total := X.eqGt_sum_eq_gt P D

private theorem eqEq_eq_actOn_eq (P : Struct39) (D : ℕ) (h : B → ℕ) :
    (X.eqEq19 P D).π h = NSActOn.actOn (X.le271 P) (X.e (eq45 (p := p) D (fn162 p P D h))) := by
  rw [← eq380]
  rfl

private theorem eqEq_aux_eq_translate (P : Struct39) (D : ℕ) (H : Set (B → ℕ)) :
    (X.eqEq19 P D).aux36 H = X.translate P (X.C.cell (eq20 p P D H)) := by
  classical
  have pr : (X.eqEq19 P D).prOf H = X.actOnTheoremStruct P (eq20 p P D H) := by
    change (X.eqGt21 P D).sum _ = _
    rw [eqGt21, Finsupp.onFinset_sum _ fun _ => by simp, ← Finset.sum_filter, sum_mem_actOn_eq]
    refine X.actOn_eq_actOn3 P (measurableSet5 P D _) (measurableSet5 P D _) ?_
    rw [← inter_box_inter_interAbs P D H, Finset.coe_filter, Set.inter_comm H]
    rfl
  rw [Eq6.aux36, pr, X.mapEnd_actOn_top_eq P (measurableSet5 P D H)]

private theorem aux502 (P : Struct39) {D : ℕ} {F : Jet.WittPt p B (Fpbar p) → Ω.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (hF : X.ImpExistsMon D F)
    (keep : ∀ ξ, F ξ ∈ carrierEqAbs6 (X.fn272 P) (X.M P)) :
    ∃ co : Jet.Mon (oneAddOne j) →₀ (X.Pred34 P).toLatticeSystem.carrierEqAbsExistsMemMul_mem', (∀ ξ, NSActOn.actOn (X.le271 P) (F ξ) = fn219 co ξ) ∧
      ∀ I h h', (X.eqEq19 P D).π h' * co I * (X.eqEq19 P D).π h ≠ 0 →
        ∀ β, h' β * p ^ j β = h β * p ^ j β + Jet.pdeg p I β := by
  refine NSActOn.aux205 (X.eqEq19 P D) _ (fun I h h' => ∀ β, h' β * p ^ j β = h β * p ^ j β + Jet.pdeg p I β)
    fun h h' => ?_
  obtain ⟨co, supp, val⟩ := hF (fn162 p P D h) (fn162 p P D h')
  have m := X.mem_carrierEq3 P (measurableSet_eq (p := p) D (fn162 p P D h))
  have m' := X.mem_carrierEq3 P (measurableSet_eq (p := p) D (fn162 p P D h'))
  have mem : ∀ I, co I ∈ carrierEqAbs6 (X.fn272 P) (X.M P) :=
    NSActOn.mem29 (p := p) co (Subalgebra.toSubmodule _) fun ξ =>
      (Subalgebra.mem_toSubmodule _).2 (val ξ ▸ mul_mem (mul_mem m' (keep ξ)) m)
  refine ⟨co.mapRange _ NSActOn.actOn_zero_eq_zero, fun I hI β => ?_, fun ξ => ?_⟩
  · have := supp I (Finsupp.support_mapRange hI) β
    simp only [fn162] at this
    zify
    linear_combination -this
  · rw [NSActOn.mapRange_actOn_eq_actOn _ co mem, ← val, NSActOn.actOn_mul_eq_actOn2 (mul_mem m' (keep ξ)) m, NSActOn.actOn_mul_eq_actOn2 m' (keep ξ), eqEq_eq_actOn_eq, eqEq_eq_actOn_eq]

private theorem eq_mul_eq_zero {D c : ℕ} {f : Ω.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {β : B} (hf : ∀ a : ℝ,
      (X.C.cell {ω | a ≤ (ω β).1}).mapEnd f ≤ X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1})
    {k k' : B → ℤ} (h : k' β + c < k β) : X.e (eq45 (p := p) D k') * f * X.e (eq45 (p := p) D k) = 0 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have m : ∀ a : ℝ, MeasurableSet {ω : Def2 B | a ≤ (ω β).1} := fun a =>
    measurableSet_le measurable_const (measurable_def_eq_gt β)
  have up : X.C.cell (eq45 (p := p) D k) ≤ X.C.cell {ω | k β / (p : ℝ) ^ D ≤ (ω β).1} :=
    X.le135 (measurableSet_eq D k) (m _) fun ω hω => (div_le_iff₀ hq).2 (hω β ▸ Int.floor_le _)
  rw [← NSAux9.top_sub_unit_mapEnd_eq_bot_iff, Sub.mapEnd_mul_eq_mapEnd, Sub.mapEnd_mul_eq_mapEnd, X.mapEnd_le_of_univ_eq.2.2.2.1 _ (measurableSet_eq D k),
    ← le_bot_iff]
  refine (NSAux9.mapEnd_le_mapEnd _ ((NSAux9.mapEnd_le_mapEnd f up).trans (hf _))).trans ?_
  rw [X.cell_mapEnd_eq_cell (measurableSet_eq D k') (m _), ← X.C.cell_empty_eq_bot]
  refine X.le135 ((measurableSet_eq D k').inter (m _)) .empty fun ω hω => ?_
  have low : k β / (p : ℝ) ^ D - c / (p : ℝ) ^ D ≤ (ω β).1 := hω.2
  rw [← sub_div, div_le_iff₀ hq] at low
  have : k β - c ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ := Int.le_floor.2 (by exact_mod_cast low)
  rw [hω.1 β] at this
  omega
end Struct20

namespace WittPtFpbarImp
variable {X : Struct20 p Ω j κ} {D c : ℕ} (u : WittPtFpbarImp X D c) (P : Struct39)
private theorem mem63 (ξ : Jet.WittPt p B (Fpbar p)) : (u.U ξ).1 ∈ carrierEqAbs6 (X.fn272 P) (X.M P) :=
  X.mem_carrierEq P (u.setImpMeasurableSetImpCommute ξ) fun β a => (u.cellAbsLe ξ β a).le

private theorem inv_mem2 (ξ : Jet.WittPt p B (Fpbar p)) : (u.U ξ)⁻¹.1 ∈ carrierEqAbs6 (X.fn272 P) (X.M P) :=
  X.mem_carrierEq P (fun F hF => (u.setImpMeasurableSetImpCommute ξ F hF).units_inv_left) fun β a => by
    conv_lhs => rw [← u.cellAbsLe ξ β a]
    rw [← Sub.mapEnd_mul_eq_mapEnd, Units.inv_mul, Sub.mapEnd_one_eq]

private def actOnTheoremWittPt (ξ : Jet.WittPt p B (Fpbar p)) : (X.Pred34 P).toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ := NSActOn.actOnOneActOn (u.U ξ) (u.mem63 P ξ) (u.inv_mem2 P ξ)

private theorem eqEq_mul_actOn_inv (ξ ε : Jet.WittPt p B (Fpbar p)) (h h' : B → ℕ) (β : B) (hh : h β + (c + 1) < h' β) :
    (X.eqEq19 P D).π h' * ((u.actOnTheoremWittPt P ε)⁻¹ * (u.actOnTheoremWittPt P ξ)⁻¹ * u.actOnTheoremWittPt P (ξ + ε)).1 * (X.eqEq19 P D).π h = 0 := by
  have m := fun h => X.mem_carrierEq3 P (Struct20.measurableSet_eq (p := p) D (Struct20.fn162 p P D h))
  have m768693 := mul_mem (u.inv_mem2 P ε) (u.inv_mem2 P ξ)
  have x2 := mul_mem m768693 (u.mem63 P (ξ + ε))
  have eq : ((u.actOnTheoremWittPt P ε)⁻¹ * (u.actOnTheoremWittPt P ξ)⁻¹ * u.actOnTheoremWittPt P (ξ + ε)).1 =
      NSActOn.actOn (X.le271 P) ((u.U ε)⁻¹.1 * (u.U ξ)⁻¹.1 * (u.U (ξ + ε)).1) := by
    rw [NSActOn.actOn_mul_eq_actOn2 m768693 (u.mem63 P _), NSActOn.actOn_mul_eq_actOn2 (u.inv_mem2 P ε) (u.inv_mem2 P ξ)]
    rfl
  rw [eq, Struct20.eqEq_eq_actOn_eq, Struct20.eqEq_eq_actOn_eq, ← NSActOn.actOn_mul_eq_actOn2 (m h') x2, ← NSActOn.actOn_mul_eq_actOn2 (mul_mem (m h') x2) (m h),
    ← Units.val_mul, ← Units.val_mul, X.eq_mul_eq_zero (u.field29 ξ ε β) (by simp only [Struct20.fn162]; omega), NSActOn.actOn_zero_eq_zero]
end WittPtFpbarImp

theorem aux440 {X : Struct20 p Ω j κ} {D c : ℕ} (u : WittPtFpbarImp X D c) (P : Struct39) :
    ∃ w : Zero3 (X.Pred34 P) j (c + 1),
      (∀ H : Set (B → ℕ), w.G.aux36 H = X.translate P (X.C.cell {ω | ∃ h ∈ H, ∀ β, Struct20.fn24 (p := p) P D ω β = h β})) ∧
      ∀ ξ S, S ≤ X.M P → (X.translate P S).mapEnd (w.U ξ).1 = X.translate P (S.mapEnd (u.U ξ).1) := by
  obtain ⟨co, val, hom⟩ := X.aux502 P u.poly (u.mem63 P)
  obtain ⟨imp9, val', hom'⟩ := X.aux502 P u.impExistsEqGt (u.inv_mem2 P)
  have zero : u.actOnTheoremWittPt P 0 = 1 := Units.ext ((congrArg (fun v : Ω.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ => NSActOn.actOn _ v.1) u.zero).trans NSActOn.actOn_one_matrix_eq2)
  exact ⟨⟨X.eqEq19 P D, u.actOnTheoremWittPt P, zero, co, imp9, val, val', fun I h h' ne => ne.elim (hom I h h') (hom' I h h'),
    u.eqEq_mul_actOn_inv P⟩, X.eqEq_aux_eq_translate P D, fun ξ S hS => NSActOn.eqPullback_unit_mapEnd_actOn (u.mem63 P ξ) hS⟩

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem aux153 (P : Struct39) (D : ℕ) {ω : Def2 B} {β : B} {h : ℕ} (e : Struct20.fn24 (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [Struct20.fn24, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', Struct39.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem le_relDim_mul_pow (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ relDim p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (relDim p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [relDim, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem aux130 (P : Struct39) {D s : ℕ} (hs : s ≤ p ^ D) {ω : Def2 B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : Struct20.fn24 (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - relDim p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ relDim p j D d β * (p : ℝ) ^ D := by
    simpa using le_relDim_mul_pow (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : relDim p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : relDim p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [relDim, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (aux153 P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]

namespace FinSystemZeroFpbar
variable {M : FinSystem.{0} (Fpbar p)} {c s : ℕ} {w : Zero3 M j c} {η : ℝ} (g : FinSystemZeroFpbar w s η)
omit [Fintype B] in
private theorem mono : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem lift_bot_eq_bot : g.lift ⊥ = ⊥ :=
  ValLattice.eq_bot6 (L := g.N.Sub Unit) ((g.dimOfLe ⊥).trans_eq (by rw [dimOf_bot_sub_eq, mul_zero]))
end FinSystemZeroFpbar

private theorem Struct20.dimOf_translate_le_one2 (X : Struct20 p Ω j κ) (P : Struct39) (S : Ω.Sub Unit) : dimOf (X.translate P S) ≤ 1 := by
  have top : dimOf (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.cellUnivEq, ← eq_dimOf, X.C.measurableSetImpCell _ .univ, X.law, probReal_univ]
  have h₁ : dimOf (S ⊓ X.M P) ≤ dimOf (⊤ : Ω.Sub Unit) := strictMono_dimOf_sub_imp.monotone le_top
  have h₂ : 0 ≤ dimOf (S ⊓ X.fn272 P) := ENNReal.toReal_nonneg
  rw [NSActOn.dimOf_eq_dimOf_eq_eq]
  linarith

private theorem mulSum_zero_eq_sum_mem_one (T : Finset B) (ω : Def2 B) : mulSum (fn126 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [mulSum, fn126, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Mod
variable {X : Struct20 p Ω j κ} {P : Struct39} {D c s : ℕ} {η : ℝ} {w : Zero3 (X.Pred34 P) j (c + 1)} (g : FinSystemZeroFpbar w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.aux36 H = X.translate P (X.C.cell {ω | ∃ h ∈ H, ∀ β, Struct20.fn24 (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSet_def_abs_sub (d : B → ℕ) :
    MeasurableSet (P.interAbsZero ∩ {ω : Def2 B | ∀ β, |P.y ω β - relDim p j D d β| ≤ 2}) := by
  refine P.measurableSet_interAbs_set_def.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.measurable_def_imp).sub_const _).abs measurable_const

include hw
private theorem aux_le_translate_cell2 {H : Set (B → ℕ)} {F : Set (Def2 B)} (hF : MeasurableSet F)
    (h : Struct20.eq20 p P D H ∩ P.interAbsZero ⊆ F) : w.G.aux36 H ≤ X.translate P (X.C.cell F) :=
  (hw H).trans_le (X.translate_cell_le_translate_cell P (Struct20.measurableSet5 P D H) hF h)

private theorem auxLeLiftCellInterAbs (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.aux36 {d} ≤ g.lift (X.translate P (X.C.cell (P.interAbsZero ∩ {ω | ∀ β, |P.y ω β - relDim p j D d β| ≤ 2}))) := by
  refine (g.auxLeLiftAuxAbs d).trans (g.mono (aux_le_translate_cell2 hw (measurableSet_def_abs_sub d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => aux130 P hs (e β) (hh β)⟩

private theorem field108 (hs : s ≤ p ^ D) (E : Set (Def2 B)) (hE : MeasurableSet E) : g.lift (X.translate P (X.C.cell E)) ≤
    g.a.G.aux36 {d | ∃ ω ∈ E ∩ P.interAbsZero, ∀ β, |P.y ω β - relDim p j D d β| ≤ 2} := by
  have cover : X.translate P (X.C.cell E) ≤ w.G.aux36 {h | ∃ ω ∈ E ∩ P.interAbsZero, ∀ β, Struct20.fn24 (p := p) P D ω β = h β} := by
    rw [hw]
    refine X.translate_cell_le_translate_cell P hE (Struct20.measurableSet5 (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := Struct20.mem_box (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g.mono cover).trans ((g.field69 _).trans (g.a.G.aux_le_aux ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => aux130 P hs (e β) (hd β)⟩

private theorem top (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) : relDim p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.interAbsZero ∩ {ω : Def2 B | ∀ β, |P.y ω β - relDim p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, imp2⟩ => ?_
    have h₁ := (abs_le.1 (imp2 β)).1
    have h₂ := (hω.1 β).1
    simp only [Struct39.y, add2] at h₁ h₂
    linarith [(hω.2 β).2]
  have := auxLeLiftCellInterAbs g hw hs d
  rw [empty, X.C.cell_empty_eq_bot, Struct20.translate, eqPullback_bot_eq_bot, g.lift_bot_eq_bot, le_bot_iff, Eq6.aux36, Eq6.prOf_eq,
    NSAux9.top_sub_unit_mapEnd_eq_bot_iff] at this
  exact hd this

private theorem move (u : WittPtFpbarImp X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.translate P S).mapEnd (w.U ξ).1 = X.translate P (S.mapEnd (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - relDim p j D d β)) :
    (g.a.G.aux36 {d}).mapEnd (fn219 g.a.T (Jet.intPt p (Fpbar p) z)) ≤ g.lift (X.translate P (X.Y z (fn126 T) 0 a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (fn126 ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [fn126], X.zeroEqCell, ← X.C.cellUnivEq]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [mulSum_zero_eq_sum_mem_one] using ha)
    rw [this, Struct20.translate, eqPullback_top_eq_top, g.lift_top]
    exact le_top
  have hM : MeasurableSet (P.absLeAddAndZero : Set (Def2 B)) := P.measurableSet_absLe_set_def2
  have hL : MeasurableSet {ω : Def2 B | a + c / (p : ℝ) ^ D ≤ mulSum (fn126 T) 0 ω} :=
    measurableSet_le measurable_const (measurable_mulSum _ _)
  have cover : w.G.aux36 {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.translate P (X.M P ⊓ X.Y 0 (fn126 T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (fn126 T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.absLeAddAndZero ∩ {ω | a + c / (p : ℝ) ^ D ≤ mulSum (fn126 T) 0 ω}) := by
      rw [X.zeroEqCell]
      exact (X.C.measurableSetImpMeasurableSet _ _ hM hL).symm
    rw [cut]
    refine aux_le_translate_cell2 hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - relDim p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (aux153 P D (e β))).2
      have h₂ := le_relDim_mul_pow (j := j) D (hh β)
      have h₃ : P.y ω β ≤ relDim p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [Struct39.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, mulSum_zero_eq_sum_mem_one]
    linarith
  refine (g.move _ d).trans (g.mono ((NSAux9.mapEnd_le_mapEnd _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (eqPullbackSelMat _ Unit).mono ((NSAux9.mapEnd_le_mapEnd _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Mod

theorem nonempty_struct (X : Struct20 p Ω j κ) {P : Struct39} (hP : P.IsValid j κ) (c : ℕ) :
    ∀ᶠ D in atTop, Nonempty (WittPtFpbarImp X D c) → Nonempty (Struct19 X P D) := by
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.le24])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := nonempty_finSystem6 (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D h6 h8 ⟨u⟩
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := aux440 u P
  obtain ⟨g⟩ := hs _ w
  exact ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.translate P S)
    mono := g.mono.comp (eqPullbackSelMat (X.le271 P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, Struct20.translate, eqPullback_eq_eqPullback3 _ ((Sub.pow_unit_eq2 _).trans_le h)]
    liftEqLift2 S := congrArg g.lift (NSActOn.eqPullback_unit_eq_eqPullback _ S)
    lift_top := by rw [Struct20.translate, eqPullback_top_eq_top, g.lift_top]
    dimOfLeDimOf S := (NSActOn.dimOf_eq_dimOf_eq_eq _ S).ge.trans (g.dimOfLeDimOf _)
    dimOfLe S := by
      rw [← NSActOn.dimOf_eq_dimOf_eq_eq (X.le271 P)]
      refine (g.dimOfLe _).trans ?_
      nlinarith [X.dimOf_translate_le_one2 P S]
    top := top g hw (h6.trans pow)
    auxLeLiftCellInterAbs := auxLeLiftCellInterAbs g hw (h6.trans pow)
    field108 := field108 g hw (h6.trans pow)
    move := move g hw u (h8.trans pow) hU }⟩

end CoreLib.JetTheory.TransferProp
