import Arithmetic.Assembly.FactPrimeFintype
import Arithmetic.CoreLib.NSAux.DimOfEqMapEndEq
import Arithmetic.CoreLib.JetTheory.EqPullbackUnitMapEndActOn

open MeasureTheory
noncomputable section
namespace Arithmetic2.Assembly
open CoreLib CoreLib.FinSystem CoreLib.LatticeSystem CoreLib.JetTheory.TransferProp

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : FinSystem.{0} (Fpbar p)} {κ : ℝ}

private def absExistsMemEqOmit (P : Struct39) (D : ℕ) (H : Set (B → ℕ)) : Set (Def2 B) :=
  {ω | ∃ h ∈ H, ∀ β, Struct20.fn24 (p := p) P D ω β = h β}

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem eq_of_exists4 (P : Struct39) (D : ℕ) {ω : Def2 B} (hω : ω ∈ P.interAbsZero) :
    ∃ h : B → ℕ, ∀ β, Struct20.fn24 (p := p) P D ω β = h β := by
  refine ⟨fun β => (Struct20.fn24 (p := p) P D ω β).toNat, fun β => ?_⟩
  have fn94 := (hω.1 β).2
  have hx := (hω.2 β).1
  simp only [add2] at fn94
  have : ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  simp only [Struct20.fn24]
  omega

private theorem mem_carrierEq4 (X : Struct20 p Ω j κ) (P : Struct39) {E : Set (Def2 B)}
    (hE : MeasurableSet E) :
    X.e E ∈ carrierEqAbs6 (X.fn272 P) (X.M P) :=
  ⟨(X.mapEnd_le_of_univ_eq.2.2.2.2 _).1 (X.C.pred_cell P.measurableSet_absLe_set_def2) E hE,
    (X.mapEnd_le_of_univ_eq.2.2.2.2 _).1 (X.C.pred_cell (P.measurableSet_absLe_set_def2.diff P.measurableSet_interAbs_set_def)) E hE⟩

private def actOnTheoremStructSetDef (X : Struct20 p Ω j κ) (P : Struct39) (E : Set (Def2 B)) : (X.Pred34 P).toLatticeSystem.carrierEqAbsExistsMemMul_mem' :=
  NSActOn.actOn (X.le271 P) (X.e E)

private theorem mapEnd_actOn_top_eq_translate_cell_inter (X : Struct20 p Ω j κ) (P : Struct39) {E : Set (Def2 B)}
    (hE : MeasurableSet E) :
    Sub.mapEnd (actOnTheoremStructSetDef X P E) ⊤ = X.translate P (X.C.cell (E ∩ P.absLeAddAndZero)) := by
  have hM : MeasurableSet (P.absLeAddAndZero : Set (Def2 B)) := P.measurableSet_absLe_set_def2
  have cut : (X.M P).mapEnd (X.e E) = X.C.cell (E ∩ P.absLeAddAndZero) := by
    rw [Struct20.M, ← X.mapEnd_le_of_univ_eq.2.2.2.1 P.absLeAddAndZero hM, ← Sub.mapEnd_mul_eq_mapEnd, ← X.mapEnd_le_of_univ_eq.2.1 E P.absLeAddAndZero hE hM,
      X.mapEnd_le_of_univ_eq.2.2.2.1 _ (hE.inter hM)]
  rw [← NSActOn.top_unit_top_eq_top (X.le271 P), actOnTheoremStructSetDef,
    NSActOn.eqPullback_unit_mapEnd_actOn (mem_carrierEq4 X P hE) le_rfl, cut]

private theorem translate_mapEnd_actOn_le (X : Struct20 p Ω j κ) (P : Struct39) {S : Ω.Sub Unit}
    (hS : X.C.Pred37 S) {E : Set (Def2 B)} (hE : MeasurableSet E) :
    (X.translate P S).mapEnd (actOnTheoremStructSetDef X P E) ≤ X.translate P S := by
  have hM : MeasurableSet (P.absLeAddAndZero : Set (Def2 B)) := P.measurableSet_absLe_set_def2
  have key : ∀ T : Ω.Sub Unit, X.C.Pred37 T → T.mapEnd (X.e E) ≤ T := fun T hT =>
    (X.mapEnd_le_of_univ_eq.2.2.2.2 T).1 hT E hE
  have hMk : (X.M P).mapEnd (X.e E) ≤ X.M P := key _ (X.C.pred_cell hM)
  have h6 : (X.fn272 P).mapEnd (X.e E) ≤ X.fn272 P :=
    key _ (X.C.pred_cell (hM.diff P.measurableSet_interAbs_set_def))
  have hSM : (S ⊓ X.M P).mapEnd (X.e E) ≤ S ⊓ X.M P :=
    le_inf ((NSAux9.mapEnd_le_mapEnd _ inf_le_left).trans (key S hS))
      ((NSAux9.mapEnd_le_mapEnd _ inf_le_right).trans hMk)
  rw [Struct20.translate, ← NSActOn.eqPullback_unit_eq_eqPullback (X.le271 P) S, actOnTheoremStructSetDef,
    NSActOn.eqPullback_unit_mapEnd_actOn (mem_carrierEq4 X P hE) (sup_le inf_le_right (X.le271 P))]
  exact (eqPullbackSelMat (X.le271 P) Unit).mono
    ((Sub.galoisConnection_mapEnd_eq_oneComap (X.e E)).l_sup.trans_le (sup_le_sup hSM h6))

theorem factPrime88 : FactPrimeFintype10 := by
  intro p _ B _ _ j Ω κ X P D G hG S hS i
  have hM : MeasurableSet (P.absLeAddAndZero : Set (Def2 B)) := P.measurableSet_absLe_set_def2
  have hK : MeasurableSet (P.absLeAddAndZero \ P.interAbsZero : Set (Def2 B)) := hM.diff P.measurableSet_interAbs_set_def
  have h6 : Measurable (Struct20.fn24 (p := p) P D : Def2 B → B → ℤ) :=
    Measurable.of_eval fun β => (((measurable_pi_apply β).fst).mul_const _).floor.const_sub _
  have h8 : ∀ H : Set (B → ℕ), MeasurableSet (absExistsMemEqOmit (p := p) P D H) := fun H =>
    h6 (MeasurableSet.of_discrete (s := {k : B → ℤ | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))
  set E := absExistsMemEqOmit (p := p) P D {i}
  set F := absExistsMemEqOmit (p := p) P D {i}ᶜ
  have hE : MeasurableSet E := h8 _
  have hF : MeasurableSet F := h8 _
  have one : actOnTheoremStructSetDef X P E + actOnTheoremStructSetDef X P Eᶜ = 1 := by
    rw [actOnTheoremStructSetDef, actOnTheoremStructSetDef,
      ← NSActOn.actOn_add_eq_actOn_add_actOn (mem_carrierEq4 X P hE) (mem_carrierEq4 X P hE.compl),
      ← X.mapEnd_le_of_univ_eq.2.2.1 _ _ hE hE.compl disjoint_compl_right, Set.union_compl_self, X.mapEnd_le_of_univ_eq.1,
      NSActOn.actOn_one_matrix_eq2]
  have h9 : Sub.mapEnd (actOnTheoremStructSetDef X P E) ⊤ ≤ G.aux36 {i} := by
    rw [mapEnd_actOn_top_eq_translate_cell_inter X P hE, hG]
    exact (eqPullbackSelMat (X.le271 P) Unit).mono
      (X.C.le174 (hE.inter hM) hE Set.inter_subset_left.eventuallyLE)
  have sub : Eᶜ ∩ P.absLeAddAndZero ⊆ F ∩ P.absLeAddAndZero ∪ P.absLeAddAndZero \ P.interAbsZero := by
    rintro ω ⟨hω, h10⟩
    by_cases hR : ω ∈ P.interAbsZero
    · obtain ⟨h, h11⟩ := eq_of_exists4 (p := p) P D hR
      refine Or.inl ⟨⟨h, fun hi => hω ⟨i, rfl, fun β => ?_⟩, h11⟩, h10⟩
      rw [h11 β, Set.mem_singleton_iff.1 hi]
    · exact Or.inr ⟨h10, hR⟩
  have cells : X.C.cell (Eᶜ ∩ P.absLeAddAndZero) ⊓ X.M P ≤ X.C.cell F ⊓ X.M P ⊔ X.fn272 P := by
    rw [Struct20.M, Struct20.fn272, ← X.C.measurableSetImpMeasurableSet _ _ hF hM, ← X.C.measurableSetImpMeasurableSetImpCell _ _ (hF.inter hM) hK]
    exact inf_le_left.trans
      (X.C.le174 (hE.compl.inter hM) ((hF.inter hM).union hK) sub.eventuallyLE)
  have h14 : Sub.mapEnd (actOnTheoremStructSetDef X P Eᶜ) ⊤ ≤ G.aux36 {i}ᶜ := by
    rw [mapEnd_actOn_top_eq_translate_cell_inter X P hE.compl, hG, NSActOn.unit_le_unit]
    exact cells
  have prOf_empty_eq_zero : G.prOf ∅ = 0 := by simp [Eq6.prOf]
  have h15 : G.π i * actOnTheoremStructSetDef X P Eᶜ = 0 := by
    rw [← NSAux9.top_sub_unit_mapEnd_eq_bot_iff, ← le_bot_iff, Sub.mapEnd_mul_eq_mapEnd]
    refine (NSAux9.mapEnd_le_mapEnd _ h14).trans (le_of_eq ?_)
    rw [Eq6.aux36, ← Sub.mapEnd_mul_eq_mapEnd, ← G.prOf_eq, G.prOf_mul_prOf_eq_prOf_inter, Set.inter_compl_self, prOf_empty_eq_zero,
      NSAux9.top_sub_unit_mapEnd_eq_bot_iff]
  have h16 : G.prOf {i}ᶜ * actOnTheoremStructSetDef X P E = 0 := by
    rw [← NSAux9.top_sub_unit_mapEnd_eq_bot_iff, ← le_bot_iff, Sub.mapEnd_mul_eq_mapEnd]
    refine (NSAux9.mapEnd_le_mapEnd _ h9).trans (le_of_eq ?_)
    rw [Eq6.aux36, ← Sub.mapEnd_mul_eq_mapEnd, G.prOf_mul_prOf_eq_prOf_inter, Set.compl_inter_self, prOf_empty_eq_zero,
      NSAux9.top_sub_unit_mapEnd_eq_bot_iff]
  have split : G.π i + G.prOf {i}ᶜ = 1 := by
    rw [← G.prOf_eq, ← G.prOf_union_eq_prOf disjoint_compl_right, Set.union_compl_self, G.prOf_univ_eq_one]
  have eq : G.π i = actOnTheoremStructSetDef X P E :=
    calc G.π i = G.π i * (actOnTheoremStructSetDef X P E + actOnTheoremStructSetDef X P Eᶜ) := by rw [one, mul_one]
      _ = G.π i * actOnTheoremStructSetDef X P E := by rw [mul_add, h15, add_zero]
      _ = (G.π i + G.prOf {i}ᶜ) * actOnTheoremStructSetDef X P E := by rw [add_mul, h16, add_zero]
      _ = actOnTheoremStructSetDef X P E := by rw [split, one_mul]
  rw [eq]
  exact translate_mapEnd_actOn_le X P hS hE

end Arithmetic2.Assembly
