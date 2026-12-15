module

public import Arithmetic.CoreLib.JetTheory.CarrierEqAbs2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp.NSGroupRing
open FinSystem LatticeSystem

section Fixed
variable {Ω L : Type} [MeasurableSpace Ω] [ValLattice L] {C : MeasureFinIsFiniteMeasure Ω L} {g : L ≃o L}
variable (C g) in
def MeasurableSetAndCell (E : Set Ω) : Prop := MeasurableSet E ∧ g (C.cell E) = C.cell E
theorem MeasurableSetAndCell.inter2 {E F : Set Ω} (hE : MeasurableSetAndCell C g E) (hF : MeasurableSetAndCell C g F) : MeasurableSetAndCell C g (E ∩ F) :=
  ⟨hE.1.inter hF.1, by rw [C.measurableSetImpMeasurableSet E F hE.1 hF.1, g.map_inf, hE.2, hF.2]⟩
theorem MeasurableSetAndCell.union2 {E F : Set Ω} (hE : MeasurableSetAndCell C g E) (hF : MeasurableSetAndCell C g F) : MeasurableSetAndCell C g (E ∪ F) :=
  ⟨hE.1.union hF.1, by rw [C.measurableSetImpMeasurableSetImpCell E F hE.1 hF.1, g.map_sup, hE.2, hF.2]⟩
theorem MeasurableSetAndCell.aux289 {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, MeasurableSetAndCell C g (E β)) : MeasurableSetAndCell C g (⋂ β, E β) := by
  rw [← Set.iInf_eq_iInter, ← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction ⟨.univ, by rw [Set.top_eq_univ, C.cellUnivEq, g.map_top]⟩ (fun _ a _ b => a.inter2 b)
    fun β _ => h β
theorem MeasurableSetAndCell.aux138 {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, MeasurableSetAndCell C g (E β)) : MeasurableSetAndCell C g (⋃ β, E β) := by
  rw [← Set.iSup_eq_iUnion, ← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction ⟨.empty, by rw [Set.bot_eq_empty, C.cell_empty_eq_bot, g.map_bot]⟩ (fun _ a _ b => a.union2 b)
    fun β _ => h β
end Fixed

section Sec15
variable {B : Type} [Fintype B] [DecidableEq B]
theorem mulSum_single_one_single (β : B) (ω : Def2 B) : mulSum (Pi.single β 1) (Pi.single β 1) ω = add2 ω β := by
  rw [mulSum, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp [add2]
theorem mulSum_zero_single_one (β : B) (ω : Def2 B) : mulSum 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [mulSum, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp
omit [DecidableEq B] in
theorem mulSum_zero_eq_sum (t : B → ℝ≥0) (ω : Def2 B) : mulSum 0 t ω = ∑ β, t β * (ω β).2 := by simp [mulSum]
omit [DecidableEq B] in
theorem mulSum_zero_eq_sum_mul_one (s : B → ℝ≥0) (ω : Def2 B) : mulSum s 0 ω = ∑ β, s β * (ω β).1 := by simp [mulSum]

variable {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FinSystem.{0} (Fpbar p)} {κ : ℝ} (X : Struct20 p Ω j κ) (P : Struct39)

theorem eq421 (z : B → ℤ) : ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, dimOf (g S) = dimOf S) ∧
    (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.Alg P) = X.Alg P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → MeasurableSetAndCell X.C g {ω | c ≤ mulSum s t ω} := fun s t c h =>
    ⟨measurableSet_def_abs_le s t c, by rw [← X.zeroEqCell, hg, X.fix z s t c h]⟩
  have v : ∀ β c, MeasurableSetAndCell X.C g {ω | c ≤ add2 ω β} := fun β c => by
    simpa only [mulSum_single_one_single] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β, MeasurableSetAndCell X.C g {ω | 0 ≤ (ω β).2} := fun β => by
    simpa only [mulSum_zero_single_one] using level 0 (Pi.single β 1) 0 zero_le
  have sum : MeasurableSetAndCell X.C g {ω | P.N ≤ ∑ β, (ω β).2} := by
    simpa [mulSum_zero_eq_sum] using level 0 1 P.N zero_le
  have M : MeasurableSetAndCell X.C g P.absLeAddAndZero := by
    rw [Struct39.absLeAddAndZero, Set.ofPred_forall]
    exact .aux289 fun β => (v β P.A).inter2 (x β)
  have out : MeasurableSetAndCell X.C g {ω | ∃ β, P.A + P.Δ ≤ add2 ω β} := by
    rw [Set.ofPred_exists]
    exact .aux138 fun β => v β _
  exact ⟨g, len, hg, M.2, (M.inter2 (out.union2 sum)).2⟩

theorem dimOf_eq {E : Set (Def2 B)} (hE : MeasurableSet E) : dimOf (X.C.cell E) = (fn61 j κ).real E := by
  rw [← X.law]
  exact X.C.measurableSetImpCell E hE

theorem dimOf_zero_alg_eq (s t : B → ℝ≥0) (c : ℝ) :
    dimOf (X.M P ⊓ X.Y 0 s t c ⊔ X.Alg P) = (fn61 j κ).real (P.absLeAddAndZero ∩ {ω | c ≤ mulSum s t ω} ∪ P.absLeInterAbs) := by
  have inter := P.measurableSet_absLe_set_def2.inter (measurableSet_def_abs_le s t c)
  rw [← dimOf_eq X (inter.union P.measurableSet_absLe_set_def), X.C.measurableSetImpMeasurableSetImpCell _ _ inter P.measurableSet_absLe_set_def,
    X.C.measurableSetImpMeasurableSet _ _ P.measurableSet_absLe_set_def2 (measurableSet_def_abs_le s t c), X.zeroEqCell]
  rfl

theorem dimOf_alg_eq_real (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    dimOf (X.M P ⊓ X.Y z s t c ⊔ X.Alg P) = (fn61 j κ).real (P.absLeAddAndZero ∩ {ω | c ≤ mulSum s t ω} ∪ P.absLeInterAbs) := by
  obtain ⟨g, len, hg, hM, hO⟩ := eq421 X P z
  rw [← dimOf_zero_alg_eq X, ← len (X.M P ⊓ X.Y 0 s t c ⊔ X.Alg P), g.map_sup, g.map_inf, hg, hM, hO]

omit [DecidableEq B] in
theorem mem_absLe_and_zero {ω : Def2 B} (h : ω ∈ P.absLeAddAndZero) (h' : ω ∉ P.absLeInterAbs) :
    ω ∈ P.absLeAdd ∧ (∀ β, 0 ≤ (ω β).2) ∧ ∑ β, (ω β).2 < P.N := by
  refine ⟨fun β => ⟨(h β).1, not_le.1 fun le => h' ⟨h, .inl ⟨β, le⟩⟩⟩, fun β => (h β).2,
    not_le.1 fun le => h' ⟨h, .inr le⟩⟩

theorem dimOf_zero_card_mul (hΔ : 0 ≤ P.Δ) (z : B → ℤ) (T : Finset B) (θ : ℝ) :
    dimOf (X.M P ⊓ X.Y z (fn126 T) 0 (T.card * P.A - θ) ⊔ X.Alg P) - dimOf (X.Alg P) ≤
      (fn61 j κ).real (P.interAbsEq (absZeroLeAndSum (fun β => fn126 T β) (θ + Fintype.card B * P.Δ) P.N)) := by
  rw [dimOf_alg_eq_real, Struct20.Alg, dimOf_eq X P.measurableSet_absLe_set_def, sub_le_iff_le_add]
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_cases out : ω ∈ P.absLeInterAbs
  · exact .inr out
  obtain ⟨hM, hω⟩ := hω.resolve_right out
  obtain ⟨box, pos, lt⟩ := mem_absLe_and_zero P hM out
  refine .inl ⟨box, pos, lt, ?_⟩
  rw [Set.mem_ofPred_eq, mulSum_zero_eq_sum_mul_one, sum_mul_eq_sum_mem] at hω
  have h6 := Finset.sum_le_sum fun β (_ : β ∈ T) => (box β).2.le
  have card : (T.card : ℝ) * P.Δ ≤ Fintype.card B * P.Δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) hΔ
  simp only [add2, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h6
  rw [sum_mul_eq_sum_mem]
  linarith

theorem dimOf_zero_alg_sub (t : B → ℝ≥0) (γ : ℝ) : dimOf (X.M P ⊓ X.Y 0 0 t γ ⊔ X.Alg P) - dimOf (X.Alg P) ≤
    X.relAlgDef P - (fn61 j κ).real (P.interAbsEq (absZeroLeAndSum (fun β => t β) (γ - 1) P.N)) := by
  have le : X.Alg P ≤ X.M P :=
    X.C.le174 P.measurableSet_absLe_set_def P.measurableSet_absLe_set_def2 Set.inter_subset_left.eventuallyLE
  have field101 : Disjoint (P.absLeAddAndZero ∩ {ω | γ ≤ mulSum 0 t ω} ∪ P.absLeInterAbs) (P.interAbsEq (absZeroLeAndSum (fun β => t β) (γ - 1) P.N)) := by
    refine Set.disjoint_left.2 ?_
    rintro ω (⟨-, hω⟩ | ⟨-, ⟨β, hω⟩ | hω⟩) ⟨box, -, lt, low⟩
    · rw [Set.mem_ofPred_eq, mulSum_zero_eq_sum] at hω
      linarith
    · exact (box β).2.not_ge hω
    · exact lt.not_ge hω
  have sub : P.absLeAddAndZero ∩ {ω | γ ≤ mulSum 0 t ω} ∪ P.absLeInterAbs ∪ P.interAbsEq (absZeroLeAndSum (fun β => t β) (γ - 1) P.N) ⊆ P.absLeAddAndZero :=
    Set.union_subset (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      fun ω hω β => ⟨(hω.1 β).1, hω.2.1 β⟩
  have add := measureReal_mono (μ := fn61 j κ) sub
  rw [measureReal_union field101 (P.measurableSet_interAbs2 (measurableSet_absZero _ _ _))] at add
  rw [dimOf_alg_eq_real, Struct20.relAlgDef, ModularVal.rel, inf_eq_right.2 le, eq_dimOf, eq_dimOf, Struct20.M, dimOf_eq X P.measurableSet_absLe_set_def2]
  linarith
end Sec15

end CoreLib.JetTheory.TransferProp.NSGroupRing
