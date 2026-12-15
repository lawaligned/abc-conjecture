module

public import Arithmetic.CoreLib.FinSystem.GtZeroEqGtUnit
import Arithmetic.CoreLib.MetricCone.DistEqDist
import Arithmetic.CoreLib.FinSystem.TendstoGeZeroEqGtDistSmul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace FinSystem
variable {R : Type} [CommRing R]
open MetricCone
theorem eq_top_or_eq3 (M : FinSystem.{u} R) (V : M.F) {G : Type} [Group G] (a : SysAction G M)
    (hV : ∀ g, a.unit2 g V = V) : ∃ (C : ℕ → M.FinAddOne) (𝒰 : Ultrafilter ℕ) (N : FinSystem.{u} R)
      (U : Struct29 𝒰 (fun i => (C i).eq53) N) (V' : N.F) (b : SysAction G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      OppositeInner_Eq (U.eq54 fun i => (C i).eq54) V V' ∧ (U.eq54 fun i => (C i).eq54).FintypeSubAppEqApp a b ∧
      (∀ g, b.unit2 g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), RFiltration.Pred37 (eq61 ι ((U.eq54 fun i => (C i).eq54).unit2 V)) (eq61 ι V')
        ((U.eq54 fun i => (C i).eq54).eq53 ι S) := eq_top_or_eq2 M V a hV
theorem Struct29.opposite_unit4 {M N : FinSystem.{u} R} {I : Type} {𝒰 : Ultrafilter I} {P : I → FinSystem.{u} R}
    (U : Struct29 𝒰 P N) (d : ∀ i, FintypeSubImp M (P i)) {n n' : M.F}
    (h : ∀ᶠ i in (𝒰 : Filter I), RFiltration.Opposite ((d i).unit2 n) ((d i).unit2 n')) :
    RFiltration.Opposite ((U.eq54 d).unit2 n) ((U.eq54 d).unit2 n') := by
  rw [RFiltration.Opposite, U.unit_eq_unit6, U.unit_eq_unit6, ← ((U.clsEqEqEqMap_sup'Eq Unit).eq_gt_eq_gt_eq2 (Struct29.gtZero_eq_gt_unit d n) (Struct29.gtZero_eq_gt_unit d n')).2,
    (U.clsEqEqEqMap_sup'Eq Unit).eq470 (y := fun _ => RFiltration.const 0) h, ((U.clsEqEqEqMap_sup'Eq Unit).eq_gt9 0).2, RFiltration.zero_eq_zero15]
theorem oppositeInner_and_fintypeSub_and (M : FinSystem.{u} R) (V : M.F) {G : Type} [Group G] (a : SysAction G M)
    (hV : ∀ g, a.unit2 g V = V) : ∃ (N : FinSystem.{u} R) (d : FintypeSubImp M N) (V' : N.F) (b : SysAction G N),
      OppositeInner_Eq d V V' ∧ d.FintypeSubAppEqApp a b ∧ (∀ g, b.unit2 g V' = V') ∧
      (∀ n n' : M.F, RFiltration.Opposite n n' → RFiltration.Pred64 n n' V → RFiltration.Opposite (d.unit2 n) (d.unit2 n')) ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), RFiltration.Pred37 (eq61 ι (d.unit2 V)) (eq61 ι V') (d.eq53 ι S) := by
  obtain ⟨C, 𝒰, N, U, V', b, hC, -, h₁, h₂, h₃, h₄⟩ := eq_top_or_eq3 M V a hV
  refine ⟨N, _, V', b, h₁, h₂, h₃, fun n n' h hk => U.opposite_unit4 _ (.of_forall fun i => ?_), h₄⟩
  refine (C i).opposite6 h fun j => ?_
  rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [h.pred_bot_and_pred_top_and_supClosed.2.1, h.pred_bot_and_pred_top_and_supClosed.1, hk t]
def SysAction.triv (G : Type) [Group G] (M : FinSystem.{u} R) : SysAction G M :=
  ⟨⟨fun _ => LatticeSystem.Hom.fn177 _, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩
theorem oppositeInner (M : FinSystem.{u} R) (V : M.F) :
    ∃ (N : FinSystem.{u} R) (d : FintypeSubImp M N) (V' : N.F), OppositeInner_Eq d V V' :=
  let ⟨N, d, V', _, h, _⟩ := oppositeInner_and_fintypeSub_and M V (SysAction.triv Unit M) fun _ => rfl
  ⟨N, d, V', h⟩
namespace OppositeInner_Eq
variable {M N : FinSystem.{u} R} {d : FintypeSubImp M N} {V : M.F} {V' : N.F} (h : OppositeInner_Eq d V V')
include h
theorem unit_smul_eq_unit (x : M.F) (t : ℝ≥0) : d.unit2 (x ⊞₂ t • V) = d.unit2 x ⊞₂ t • d.unit2 V := by
  rw [d.unit_eq_unit8, d.unit_smul_eq_smul_unit]
  rw [d.unit_smul_eq_smul_unit, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, h.inner__eq]
theorem dist_unit_eq_iInf (x y : M.F) : dist (d.unit2 x) (d.unit2 y) = ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  tendsto_nhds_unique (h.dist_eq x y) (tendsto_ge_zero_eq_gt_dist_smul V x y)
theorem eq497 {x y : M.F} (e : inner_ V (x ⊞₂ y) = inner_ V x + inner_ V y) : dist (d.unit2 x) (d.unit2 y) = dist x y := by
  have flat : ∀ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := fun t =>
    dist_eq_dist2 (by simp only [inner__smul_eq_mul_inner_, e, mul_add])
  simp only [h.dist_unit_eq_iInf, flat, ciInf_const]
end OppositeInner_Eq
theorem FinAddOne.eq497 {M : FinSystem.{u} R} (C : M.FinAddOne) {V x y : M.F}
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) (e : inner_ V (x ⊞₂ y) = inner_ V x + inner_ V y) :
    inner_ (C.fn239 x) (C.fn239 y) = inner_ x y := by
  have flat : ∀ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := fun t =>
    dist_eq_dist2 (by simp only [inner__smul_eq_mul_inner_, e, mul_add])
  have ge := C.iInf_ge_zero_dist2 hC x y
  simp only [flat, ciInf_const] at ge
  have eq : dist (C.eq54.unit2 x) (C.eq54.unit2 y) = dist x y :=
    le_antisymm (by simpa using C.eq54.lipschitzWith_one_unit.dist_le_mul x y) ge
  rw [← C.unit_eq_unit6, ← C.unit_eq_unit6, inner_, inner_, eq, C.eq54.nrm_unit_eq_nrm4, C.eq54.nrm_unit_eq_nrm4]
theorem dist_smul_eq_dist {M : FinSystem.{u} R} {V x y : M.F} (e : inner_ V (x ⊞₂ y) = inner_ V x + inner_ V y) (t : ℝ≥0) :
    dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y :=
  dist_eq_dist2 (by simp only [inner__smul_eq_mul_inner_, e, mul_add])
end FinSystem

end CoreLib
