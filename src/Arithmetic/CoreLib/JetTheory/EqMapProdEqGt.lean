module

public import Arithmetic.CoreLib.JetTheory.ActOnTheoremStruct
public import Arithmetic.CoreLib.JetTheory.MapProdTheorem

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace CoreLib.JetTheory.TransferProp
open CoreLib.ModP

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FinSystem.{0} (Fpbar p)} {κ : ℝ}

namespace Struct20
variable (X : Struct20 p Ω j κ) {E : Set (Def2 B)}

theorem mul_eq11 (hE : MeasurableSet E) : X.e E * X.e E = X.e E := by
  rw [← X.mapEnd_le_of_univ_eq.2.1 E E hE hE, Set.inter_self]

theorem mapEnd_eq_cell (hE : MeasurableSet E) : mapEndTopDef (X.e E) = X.C.cell E := X.mapEnd_le_of_univ_eq.2.2.2.1 E hE

theorem mapEnd_one_sub_eq (hE : MeasurableSet E) : mapEndTopDef (1 - X.e E) = X.C.cell Eᶜ := by
  rw [← X.mapEnd_le_of_univ_eq.1, ← Set.union_compl_self E, X.mapEnd_le_of_univ_eq.2.2.1 E _ hE hE.compl disjoint_compl_right,
    add_sub_cancel_left, X.mapEnd_eq_cell hE.compl]

theorem commute7 (hE : MeasurableSet E) {φ : LabelledNetwork Ω} (h : Stab φ (X.C.cell E)) (h' : Stab φ (X.C.cell Eᶜ)) :
    Commute φ (X.e E) :=
  commute6 (X.mul_eq11 hE) (X.mapEnd_eq_cell hE ▸ h) (X.mapEnd_one_sub_eq hE ▸ h')

theorem eq_variableImp_indicator_one (hE : MeasurableSet E) : X.e E = variableImpTheorem X.C (E.indicator 1) := by
  have h6 : ∀ F : Set (Def2 B), MeasurableSet F → mapEndTopDef (variableImpTheorem X.C (F.indicator 1)) = X.C.cell F := fun F hF => by
    rw [mapEnd_variableImp_eq_cell (.indicator2 hF)]
    exact congrArg _ (Set.ext fun ω => by simp)
  have compl : 1 - variableImpTheorem X.C (E.indicator 1) = variableImpTheorem X.C (Eᶜ.indicator 1) := by
    rw [sub_eq_iff_eq_add, ← variableImp_add_eq_variableImp (.indicator2 hE.compl) (.indicator2 hE), Set.indicator_compl_add_self, variableImp_one_eq_one]
  refine LatticeSystem.eq148 (X.mul_eq11 hE) ?_ ((X.mapEnd_eq_cell hE).trans (h6 E hE).symm) ?_
  · rw [← variableImp_mul_eq_variableImp (.indicator2 hE) (.indicator2 hE), ← Set.inter_indicator_one, Set.inter_self]
  · rw [compl]
    exact (X.mapEnd_one_sub_eq hE).trans (h6 _ hE.compl).symm

theorem abs_mem_eq_map {σ : Type} {F : σ → Set (Def2 B)} (hF : ∀ β, MeasurableSet (F β)) (l : List σ) :
    X.e {ω | ∀ β ∈ l, ω ∈ F β} = (l.map fun β => X.e (F β)).prod := by
  induction l with
  | nil => simpa using X.mapEnd_le_of_univ_eq.1
  | cons β l ih =>
    have field91 : MeasurableSet {ω | ∀ β ∈ l, ω ∈ F β} := by
      convert MeasurableSet.biInter (List.finite_toSet l).countable fun β _ => hF β using 1
      ext ω
      simp
    rw [List.map_cons, List.prod_cons, ← ih, ← X.mapEnd_le_of_univ_eq.2.1 _ _ (hF β) field91]
    exact congrArg _ (Set.ext fun ω => by simp)

theorem measurableMem_eq_gt_one (β : B) : MeasurableMemMemLp X.C fun ω => (ω β).1 where
  field91 := by fun_prop
  mem := by
    rw [X.law, fn61]
    exact (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_fst.comp (measurePreserving_eval _ β))

theorem eq_mapProd_eq_gt {N : B → Struct66 Ω} (up : ∀ β a, X.C.cell {ω | a ≤ (ω β).1} = (N β).up.step a)
    (field98 : ∀ β a, X.C.cell {ω | a ≤ -(ω β).1} = (N β).field98.step a) (D : ℕ) (k : B → ℤ) :
    X.e (eq45 (p := p) D k) = mapProdTheorem fun β => (N β).prOf p D (k β) := by
  have line : ∀ i, MeasurableSet {a | mulPowTheorem p D a = i} := fun i =>
    (measurable_id.mul_const _).floor (measurableSet_singleton i)
  have field91 : ∀ β, MeasurableSet {ω : Def2 B | mulPowTheorem p D (ω β).1 = k β} := fun β => (X.measurableMem_eq_gt_one β).field91 (line _)
  have one : ∀ β, (N β).prOf p D (k β) = X.e {ω | mulPowTheorem p D (ω β).1 = k β} := fun β => by
    rw [← toLp_eq (X.measurableMem_eq_gt_one β) (up β) (field98 β), Struct66.prOf, toLp_aux_eq_variableImp _ (.indicator2 (line _)), X.eq_variableImp_indicator_one (field91 β)]
    rfl
  simp only [one]
  rw [mapProdTheorem, ← X.abs_mem_eq_map field91]
  exact congrArg _ (Set.ext fun ω => by simp [eq45, mulPowTheorem])
end Struct20

end CoreLib.JetTheory.TransferProp
