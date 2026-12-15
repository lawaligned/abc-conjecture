module

public import Arithmetic.CoreLib.FinSystem.Isometry
public import Arithmetic.CoreLib.MeasureFinIsFiniteMeasure.MeasureFinIsFiniteMeasure
import Arithmetic.CoreLib.NSAux.MapEndLeOfPredIff
import Arithmetic.CoreLib.NSAux.PredPullback

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace FinSystem
variable {R : Type} [CommRing R] {M : FinSystem.{u} R} {ι : Type} [Fintype ι]
open MetricCone
theorem mul_eq_and_eq {x x' : M.F} (h : RFiltration.Opposite x x') (a : ℝ) (ha : x.lawOn {a} = 0) :
    ∃ e : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem', e * e = e ∧ LatticeSystem.Sub.mapEnd e ⊤ = x.step a ∧ LatticeSystem.Sub.mapEnd (1 - e) ⊤ = x'.step (-a) :=
  LatticeSystem.mul_eq_and_mapEnd (h.isCompl5 ha)
theorem eq_pred_iff {x x' : M.F} (h : RFiltration.Opposite x x') (_hm : x.average = 0) (S : M.Sub Unit) : RFiltration.Pred37 x x' S ↔
    ∀ a, x.lawOn {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := h.pred_iff2 S
def fn262 (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : ℝ := dimOf (LatticeSystem.Sub.mapEnd f (⊤ : M.Sub Unit))
theorem zero_le38 (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : 0 ≤ fn262 f := ENNReal.toReal_nonneg
theorem eq_zero_iff_eq_zero {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} : fn262 f = 0 ↔ f = 0 :=
  ⟨fun h => NSAux9.top_sub_unit_mapEnd_eq_bot_iff.1 (ValLattice.eq_bot6 (L := M.Sub Unit) h.le),
    fun h => by rw [fn262, NSAux9.top_sub_unit_mapEnd_eq_bot_iff.2 h, dimOf_bot_sub_eq]⟩
theorem add_le_add14 (f g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : fn262 (f + g) ≤ fn262 f + fn262 g :=
  (dimOf_le_dimOf2 (LatticeSystem.Sub.mapEnd_add_le_mapEnd f g ⊤)).trans (NSAux9.dimOf_le_dimOf_add_dimOf _ _)
theorem sub_eq6 (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : fn262 (-f) = fn262 f := by rw [fn262, NSAux9.mapEnd_sub_eq_mapEnd, fn262]
theorem mul_le_and_mul_le (f g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : fn262 (f * g) ≤ fn262 f ∧ fn262 (f * g) ≤ fn262 g :=
  ⟨dimOf_le_dimOf2 (NSAux9.top_sub_mapEnd_mul_le_top_sub f g), by rw [fn262, LatticeSystem.Sub.mapEnd_mul_eq_mapEnd]; exact NSAux9.dimOf_eq_mapEnd_le_dimOf f _⟩
theorem add_eq_add21 {e e' : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (he : e * e = e) (h6 : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : fn262 (e + e') = fn262 e + fn262 e' := by
  obtain ⟨sup, inf⟩ := NSAux9.top_sub_mapEnd_add (ι := Unit) he h6 h h'
  rw [fn262, fn262, fn262, ← dimOf_add_dimOf_eq_dimOf_add_dimOf, ← sup, inf, dimOf_bot_sub_eq, add_zero]
theorem spread_mapEnd_sub_mapEnd_le (f g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (S : M.Sub ι) :
    ModularVal.spread (S.mapEnd f : M.Sub ι) (S.mapEnd g) ≤ 2 * Fintype.card ι * fn262 (f - g) := by
  have h₁ : _ ≤ _ * fn262 (f - g) := NSAux9.rel_mapEnd_sub_mapEnd_le f g S
  have h₂ : _ ≤ _ * fn262 (g - f) := NSAux9.rel_mapEnd_sub_mapEnd_le g f S
  rw [← neg_sub, sub_eq6] at h₂
  rw [ModularVal.spread_eq_rel_add]
  linarith
theorem tendsto_eq_gt_dimOf_mapEnd_sub_top (f : ℕ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem')
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, dimOf (LatticeSystem.Sub.mapEnd (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem', Tendsto (fun n => dimOf (LatticeSystem.Sub.mapEnd (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) :=
  NSAux9.aux363 f h
private def eqMap_zero'Eq (M : FinSystem.{u} R) : AddGroupSeminorm M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' where
  toFun := fn262
  map_zero' := eq_zero_iff_eq_zero.2 rfl
  add_le' := add_le_add14
  neg' := sub_eq6
theorem tendsto_finset_eq_gt_sum_mem_sub {J : Type*} (f : J → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (h : Summable fun j => fn262 (f j)) :
    ∃ g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem', Tendsto (fun s : Finset J => fn262 (∑ j ∈ s, f j - g)) atTop (𝓝 0) := by
  let := (eqMap_zero'Eq M).toSeminormedAddCommGroup
  have : CompleteSpace M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' := Metric.complete_of_cauchySeq_tendsto fun a ha => by
    simp only [Metric.cauchySeq_iff, dist_eq_norm] at ha
    exact (tendsto_eq_gt_dimOf_mapEnd_sub_top a ha).imp fun g hg => tendsto_iff_norm_sub_tendsto_zero.2 hg
  obtain ⟨g, hg⟩ := Summable.of_norm (f := f) h
  exact ⟨g, tendsto_iff_norm_sub_tendsto_zero.1 hg⟩
theorem app_eq_mapEnd_one (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ) :
    ∃ φ : M.toLatticeSystem.Hom M.toLatticeSystem, FintypeSubDimOf φ ∧ ∀ ι [Fintype ι] A, φ.app ι A = A.mapEnd f.1 := by
  obtain ⟨φ, hφ⟩ := LatticeSystem.app_eq_mapEnd_one f
  have inj : Function.Injective f.1.1 :=
    Function.LeftInverse.injective fun w => LinearMap.congr_fun (congrArg Subtype.val f.inv_mul) w
  exact ⟨φ, fun ι _ A => by rw [hφ, NSAux9.dimOf_eq_mapEnd_eq inj], hφ⟩
theorem mapEnd_le_of_exists_set {Ω : Type*} [MeasurableSpace Ω] (C : MeasureFinIsFiniteMeasure Ω (M.Sub Unit)) :
    ∃ e : Set Ω → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem', e Set.univ = 1 ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F) ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → e (E ∪ F) = e E + e F) ∧
      (∀ E, MeasurableSet E → LatticeSystem.Sub.mapEnd (e E) ⊤ = C.cell E) ∧
      ∀ S, C.Pred37 S ↔ ∀ E, MeasurableSet E → LatticeSystem.Sub.mapEnd (e E) S ≤ S := by
  obtain ⟨e, he⟩ := NSAux9.mul_eq_and_mapEnd_of_exists_set C
  exact ⟨e, NSAux9.univ_eq_one2 he, fun _ _ => NSAux9.inter_eq_mul he, fun _ _ => NSAux9.union_eq_add he, fun E hE => (he E hE).2.1,
    NSAux9.mapEnd_le_of_pred_iff he⟩
theorem pred69 {x x' : M.F} (h : RFiltration.Opposite x x') {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, RFiltration.Pred37 x x' U)
    {S : M.Sub ι} (hS : LatticeSystem.Struct70 𝒰 ι S) : RFiltration.Pred37 (eq61 ι x) (eq61 ι x') S := NSAux9.pred69 h h𝒰 hS
theorem unit_eq4 (x : M.F) : eq61 Unit x = x := NSAux9.unit_eq4 x
end FinSystem

end CoreLib
