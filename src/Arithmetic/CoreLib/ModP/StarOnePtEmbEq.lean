module

public import Arithmetic.CoreLib.ModP.SubInnerOne
import Arithmetic.CoreLib.ModP.VecImpGeZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N}
namespace VecImpCovec
variable [IsAlgClosed K] (hM : M.totalOf = 1) {X G L P R T T' W : VecImpCovec a}
include hM
theorem star_one_ptEmb_eq (hL : L.NrmStarOne) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {C : ℝ≥0} (hT : Le T (C • L))
    (hT' : Le T' (C • L)) (hc : ZeroAndZero T T') (h0 : eq63 T T' = 0) (hW : Eq4 (((p : ℝ≥0) + 1) • G) T' W)
    (hW' : Eq4 ((2 : ℝ≥0) • L) T W) (s) : G.star 1 (ptEmb p s) = T.fn203 s ⊞₂ T'.fn203 s :=
  AbcSetup.star_one_ptEmb_eq hM hL h₁ h₂ hT hT' hc h0 hW hW' s
theorem aux188 (hR : R.NrmStarOne) (hP : P.NrmStarOne) (h : ZeroAndZero P R)
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : VecImpCovec a, Eq4 ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ CompatEqSection Y Q ∧
      ZeroAndZero P Q ∧ ZeroAndZero R Q)
    {θ : ℝ≥0} (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R :=
  AbcSetup.aux188 hM hR hP h sat hθ hle
end VecImpCovec

end CoreLib.ModP
