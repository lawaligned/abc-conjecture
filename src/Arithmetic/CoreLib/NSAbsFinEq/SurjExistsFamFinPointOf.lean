module

public import Arithmetic.CoreLib.NSAbsFinEq.CoordOfEqOne
public import Arithmetic.CoreLib.NSAbsFinEq.LamPowLeMul

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq

open MetricCone
namespace ImpImp5
variable {R : UltrafilterFilterLeAtTopImp} (S : ImpImp5 R)
def fam : fn3 → S.MetricSpaceConvexityMulAction
  | .fin u => (S.struct_and_surjExists u).choose
  | .inf u => (S.struct_and_impGe u).choose
def pointOf (u : ℕ → ℕ) : S.impDefSumMem → (S.fam (.fin u)).B := (S.struct_and_surjExists u).choose_spec.choose
theorem surjExists_fam_fin_pointOf {u} (h : (fn3.fin u).IsValid R) : SurjExistsAnd u (S.fam (.fin u)) (S.pointOf u) :=
  ((S.struct_and_surjExists u).choose_spec.choose_spec h).2
theorem impGe_fam_inf {u} (h : (fn3.inf u).IsValid R) : ImpGeZeroStructOne u (S.fam (.inf u)) := ((S.struct_and_impGe u).choose_spec h).2
theorem field133 : ∀ {𝔭 : fn3}, 𝔭.IsValid R → (S.fam 𝔭).Struct52
  | .fin u, h => ((S.struct_and_surjExists u).choose_spec.choose_spec h).1
  | .inf u, h => ((S.struct_and_impGe u).choose_spec h).1
def u₀ (R : UltrafilterFilterLeAtTopImp) (i : ℕ) : ℕ := ⌈Real.exp (R.J i)⌉₊
def fn208 (a c : ℕ → ℕ) (y z : S.X) : ℝ := (S.fam (.inf (u₀ R))).field5 y
  ((S.fam (.inf (u₀ R))).ν ((R.fn65 fun i => Real.log (c i / a i)).toNNReal • z))
end ImpImp5

end CoreLib.NSAbsFinEq
