module

public import Arithmetic.CoreLib.ModP.InnerSubInnerLeDistPowAdd
public import Arithmetic.CoreLib.FinSystem.OppositeInner

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSDistEq
open MetricCone Convexity
variable {K : Type} [Field K] {M N : FinSystem.{0} K}

section Sec60
variable {d : FinSystem.FintypeSubImp M N} {V : M.F} {V' : N.F} (h : FinSystem.OppositeInner_Eq d V V')
include h

theorem unit_lawOn_eq_jointMap (x : M.F) : (d.unit2 x ⊞₂ V').lawOn = jointMapEq x V := by
  have pair : RFiltration.joint (d.unit2 x) (d.unit2 V) = RFiltration.joint x V := RFiltration.joint_pushforward_eq_joint _ _ _ (h.inner__eq x).le
  have back : d.unit2 V ⊞₂ (d.unit2 x ⊞₂ V') = d.unit2 x := by
    rw [eq70]; exact h.opposite2.symm.eq528 (h.pred5 x).symm
  have sum := RFiltration.joint_eq_joint_joint_map_eq (d.unit2 V) (d.unit2 x ⊞₂ V')
  rw [back] at sum
  rw [jointMapEq, ← pair, RFiltration.joint_eq_joint_map, sum, ← RFiltration.joint_map_eq_lawOn (d.unit2 V), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext q
  simp

theorem dist_eq2 (x y : M.F) : dist (d.unit2 x ⊞₂ V') (d.unit2 y ⊞₂ V') = iInfGeZero V x y := by
  rw [h.opposite2.symm.dist_dist2 (h.pred5 x).symm (h.pred5 y).symm, iInf_eq_iInf6 h]

theorem eq280 (u : M.F) : d.unit2 (u ⊞₂ V) ⊞₂ V' = d.unit2 u := by
  rw [d.unit_eq_unit8 (h.inner__eq u), h.opposite2.eq528 (h.pred5 u)]

theorem dist_unit_aux_toNNReal (x : M.F) (A : ℝ) :
    dist (d.unit2 x ⊞₂ V') ((d.unit2 x ⊞₂ V').aux11 A.toNNReal) ^ 2 ≤ ∫ t, (max (|t| - A) 0) ^ 2 ∂jointMapEq x V := by
  rw [RFiltration.dist_aux_pow_eq_integral_max_abs, unit_lawOn_eq_jointMap h]
  refine integral_mono (integrable_eq_gt_sub_zero (memLp_eq_gt_jointMap x V) _) (integrable_eq_gt_sub_zero (memLp_eq_gt_jointMap x V) _) fun t => ?_
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ (by linarith [Real.le_coe_toNNReal A])) 2
end Sec60

theorem filter_eq_and_fintype_app_eqEq_eq {I : Type} {𝒰 : Ultrafilter I} {P : I → FinSystem.{0} K} (U : FinSystem.Struct29 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, FinSystem.SysAction (H i) (P i)) : ∃ (B : FinSystem.SysAction Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.eqEq6 S) = U.eqEq6 fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨B, hB⟩ := U.app_eq7 b
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g => (hH g).mono fun i hi => by simp [π, hi]
  have germ : ∀ {σ τ : ∀ i, H i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := U.surjective_eqEq S
    rw [hB, hB]
    exact U.eq405 (e.mono fun i hi => by rw [hi])
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.dimOf (π g)⟩, π, hπ,
    fun g => hB (π g)⟩
  · exact (germ ((hπ 1).mono fun i hi => Subtype.ext hi) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hπ g, hπ g', hπ (g * g')] with i h₁ h₂ h₃
    exact Subtype.ext (by rw [h₃, Pi.mul_apply, Subgroup.coe_mul, h₁, h₂])

end CoreLib.ModP.NSDistEq
