module

public import Arithmetic.CoreLib.ModP.FrobLimitEqGtEqGtFrobLimitEq
public import Arithmetic.CoreLib.ModP.NonemptyStructZeroAddZero
public import Arithmetic.CoreLib.FinSystem.GtZeroEqGtUnit

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace CoreLib.ModP.NSPred6
open MetricCone ProjLine LatticeSystem FinSystem

section Ultra
universe u
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, ValLattice (L i)] {N : Type u} [ValLattice N]
  (U : ValLattice.Struct29 𝒰 L N) {x y z : ∀ i, RFiltration (L i)} (hx : RFiltration.GtZeroExistsZero 𝒰 x)
include hx

theorem opposite16 (hy : RFiltration.GtZeroExistsZero 𝒰 y) (h : ∀ i, RFiltration.Opposite (x i) (y i)) : RFiltration.Opposite (U.eq25 x) (U.eq25 y) := by
  rw [RFiltration.Opposite, ← (U.eq_gt_eq_gt_eq2 hx hy).2, funext h]
  exact (U.eq_gt9 0).2

theorem pred73 (hy : RFiltration.GtZeroExistsZero 𝒰 y) (hz : RFiltration.GtZeroExistsZero 𝒰 z) (o : ∀ i, RFiltration.Opposite (x i) (y i))
    (h : ∀ i, RFiltration.Pred64 (x i) (y i) (z i)) : RFiltration.Pred64 (U.eq25 x) (U.eq25 y) (U.eq25 z) := by
  have lim := (U.tendsto_eq_gt_inner__inner_ hz hx).add (U.tendsto_eq_gt_inner__inner_ hz hy)
  simp only [fun i => ((o i).eq_pred_iff (z i)).1 (h i)] at lim
  exact ((opposite16 U hx hy o).eq_pred_iff _).2 (tendsto_nhds_unique lim tendsto_const_nhds)

theorem lawOn_le {g : ℝ} (hg : 0 < g) {m : ℝ≥0∞} (hm : m ≠ ∞) (h : ∀ᶠ i in (𝒰 : Filter I), Pred16 (x i).lawOn g m)
    (a : ℝ) : (U.eq25 x).lawOn {a} ≤ m := by
  have up : (U.eq25 x).step a ≤ U.cls fun i => (x i).step (a - g / 2) :=
    (U.stepEq hx a).trans_le (iInf₂_le _ (by simpa using hg))
  have low : (U.cls fun i => (x i).step (a - g / 2 + g)) ≤ (U.eq25 x).step (a - g / 2 + g) := by
    rw [U.stepEq hx]
    exact le_iInf₂ fun b hb => OrderHomClass.mono U.cls fun i => (x i).anti (le_of_lt hb)
  have bound := le_of_tendsto (b := m.toReal) ((U.tendsto_eq_gt4 fun i => (x i).step (a - g / 2)).sub
    (U.tendsto_eq_gt4 fun i => (x i).step (a - g / 2 + g))) (h.mono fun i hi => by
      rw [← real_ico_eq_step (x i) (by linarith)]
      exact ENNReal.toReal_mono hm (hi _))
  have sub : ({a} : Set ℝ) ⊆ Set.Ico a (a - g / 2 + g) := by simp; linarith
  refine (measure_mono sub).trans ((ENNReal.toReal_le_toReal (measure_ne_top _ _) hm).1 ?_)
  rw [← measureReal_def, real_ico_eq_step _ (by linarith)]
  linarith [RFiltration.le79 up, RFiltration.le79 low]
end Ultra

variable {K : Type} [Field K] {M : FinSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K] {L : OnePoint K → bool2 M} {I : Type} {𝒰 : Ultrafilter I} {r : I → ℝ} {ν : I → Measure ℝ}
  (S : ∀ i, Struct62 p L (r i) (ν i)) {ρ : ℝ≥0} (hr : ∀ i, r i ≤ ρ)
include hr

theorem gtZero_eq_gt2 (s : OnePoint K) : RFiltration.GtZeroExistsZero 𝒰 fun i => (S i).T s := fun ε hε => by
  obtain ⟨A, hA⟩ := ((RFiltration.tendsto_eq_gt_dist_aux_atTop_zero (L s)).eventually (ge_mem_nhds (half_pos hε))).exists
  refine ⟨A + ρ, .of_forall fun i => ?_⟩
  obtain ⟨y, hy, imp2⟩ := (S i).tail s A
  have := RFiltration.dist_aux_le_mul_dist (x := (S i).T s) (R := A + ρ) (hy.mono (by push_cast; linarith [hr i]))
  linarith

include S in
theorem aux292 (eq48 : ∀ n : ℕ, ∃ g > 0, ∀ᶠ i in (𝒰 : Filter I), Pred16 (ν i) g (2⁻¹ ^ n))
    [∀ i, SFinite (ν i)] (hM : M.totalOf = 1) : ∃ (M' : FinSystem.{0} K) (φ : M.toLatticeSystem.Hom M'.toLatticeSystem)
      (hφ : ∀ A : M.Sub Unit, dimOf (M := M') (φ.app Unit A) = dimOf A) (L' : OnePoint K → bool2 M'),
      NeImpOpposite p L' ∧ PtEmbLawOnEq p L' ∧ (∀ s, dist (L' s) (fn101 φ hφ (L s)) ≤ ρ) ∧
      ∀ y, ZeroOneAnd L y → ZeroOneAnd L' (fn101 φ hφ y) := by
  have hC : ∀ i, (S i).N.totalOf ≤ 1 := fun i => (S i).mass.le
  obtain ⟨M', ⟨U⟩⟩ := nonempty_struct4 𝒰 (fun i => (S i).N) 1 hC
  have gtZero := gtZero_eq_gt2 (𝒰 := 𝒰) S hr
  have hφ := U.fintypeSub_compApp (.of_forall fun i => dimOf_eq_app_eq_dimOf (S i).φ (S i).subUnitDimOf) Unit
  have h6 : ∀ y, RFiltration.GtZeroExistsZero 𝒰 fun i => fn101 (S i).φ (S i).subUnitDimOf y := fun y =>
    .gtZero15 (.of_forall fun i => RFiltration.pushforward_lawOn_eq_lawOn _ _ _ y)
  have diag : ∀ y, fn101 _ hφ y = U.eq25 fun i => fn101 (S i).φ (S i).subUnitDimOf y := fun y =>
    (U.clsEqEqEqMap_sup'Eq Unit).pushforward_eq_gt_pushforward _ _ _ _ _ _ (fun _ => rfl) y
  refine ⟨M', _, hφ, fun s => U.eq25 fun i => (S i).T s, ⟨fun s s' h => ?_, fun s => ?_⟩,
    fun s a => ?_, fun s => ?_, fun y => zeroOne2 p fun s s' h k => ?_⟩
  · exact opposite16 _ (gtZero _) (gtZero _) fun i => (S i).neImp.opposite2 s s' h
  · rw [frobLimit_eq_gt_eq_gt_frobLimit_eq p _ _ U hC (fun v i => (S i).T v) fun v _ => gtZero v]
    simp only [fun i => (S i).neImp.field124 s]
  · have : IsProbabilityMeasure (L (ptEmb p s)).lawOn := isProbabilityMeasure_iff_real.2 ((RFiltration.real_univ_eq_totalOf _).trans hM)
    refine le_zero_iff.1 (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp))
      fun n => ?_)
    obtain ⟨g, hg, h⟩ := eq48 n
    exact lawOn_le _ (gtZero _) hg (by simp) (h.mono fun i hi => (S i).law _ ▸ hi.pred29 _) a
  · rw [diag]
    exact le_of_tendsto' ((U.clsEqEqEqMap_sup'Eq Unit).tendsto_eq_gt_dist2 (gtZero s) (h6 _)) fun i => ((S i).dist_le s).trans (hr i)
  · rw [diag]
    exact pred73 _ (gtZero _) (gtZero _) (h6 y) (fun i => (S i).neImp.opposite2 s s' h) fun i => (S i).pred5 s s' y h k
end CoreLib.ModP.NSPred6
