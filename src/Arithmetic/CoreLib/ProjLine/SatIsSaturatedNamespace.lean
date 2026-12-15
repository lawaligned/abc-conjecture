module

public import Arithmetic.CoreLib.ProjLine.MapEqAddLe
import Arithmetic.CoreLib.ProjLine.DimOfPullEqSum
import Arithmetic.CoreLib.ProjLine.LeISup

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

theorem fn2.MapEqAddLe.isSaturated {a : fn2 M} (h : a.MapEqAddLe) : a.iSupFinImp.IsSaturated := NSAbsOneZero.isSaturated h
theorem fn2.IsSaturated.mul {a : fn2 M} (h : a.IsSaturated) : a.MapEqAddLe := NSDegNatDegree.mapEq2 h
theorem fn2.MapEqAddLe.aux20 {a a' : fn2 M} (h : a.MapEqAddLe) (h' : a'.MapEqAddLe) : fn2.MapEqAddLe fun e => a e ⊔ a' e :=
  fun α β e => (LatticeSystem.Sub.map3 ..).trans_le (sup_le_sup (h α β e) (h' α β e))
theorem fn2.IsSaturated.aux41 {a a' : fn2 M} (h : a.IsSaturated) (h' : a'.IsSaturated) : fn2.IsSaturated fun e => a e ⊓ a' e :=
  fun α β e h₀ => by rw [LatticeSystem.Sub.pullback_eq_pullback, h α β e h₀, h' α β e h₀]
theorem fn2.isSaturated_eq_gt_boxProd_fin_eq_gt (S : M.Sub Unit) : fn2.IsSaturated fun e => boxProd fun _ : Fin e => S := NSAbsOneZero.isSaturated_eq_gt_boxProd_fin_eq_gt S
theorem fn2.MapEqAddLe.eq54 {N : FinSystem.{0} K} (d : FinSystem.FintypeSubImp M N) {a : fn2 M} (h : a.MapEqAddLe) :
    fn2.MapEqAddLe fun e => d.eq53 (Fin e) (a e) :=
  fun α β e => (d.map_le _ _).trans ((d.eq53 _).monotone (h α β e))
theorem fn2.IsSaturated.hom {N : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom N.toLatticeSystem) {a : fn2 M} (h : a.IsSaturated) :
    fn2.IsSaturated (M := N) fun e => φ.app (Fin e) (a e) :=
  fun α β e h₀ => by rw [← φ.fintypeMatrix3, h α β e h₀]
theorem fn2.IsSaturated.fn217 (γ : GL (Fin 2) K) {a : fn2 M} (h : a.IsSaturated) :
    fn2.IsSaturated fun e => (a e).map (linFactorZeroPow (γ : Matrix (Fin 2) (Fin 2) K) e) := NSAbsOneZero.isSaturated_eq_gt_map γ h
theorem fn2.IsSaturated.pull (Λ : Struct34 K) {a : fn2 M} (h : a.IsSaturated) : (a.pull Λ.q).IsSaturated := NSDegNatDegree.pull_isSaturated Λ h

@[ext] structure SatIsSaturatedNamespace (M : FinSystem.{0} K) where
  b : fn2 M
  sat : b.IsSaturated

namespace SatIsSaturatedNamespace
instance : PartialOrder (SatIsSaturatedNamespace M) := PartialOrder.lift SatIsSaturatedNamespace.b fun _ _ => SatIsSaturatedNamespace.ext
theorem le_iff_le7 {𝔟 h6 : SatIsSaturatedNamespace M} : 𝔟 ≤ h6 ↔ ∀ e, 𝔟.b e ≤ h6.b e := Iff.rfl
def const (S : M.Sub Unit) : SatIsSaturatedNamespace M := ⟨_, fn2.isSaturated_eq_gt_boxProd_fin_eq_gt S⟩
def aux41 (𝔟 h6 : SatIsSaturatedNamespace M) : SatIsSaturatedNamespace M := ⟨_, 𝔟.sat.aux41 h6.sat⟩
def gen (a : fn2 M) (h : a.MapEqAddLe) : SatIsSaturatedNamespace M := ⟨_, h.isSaturated⟩
def fn251 (𝔟 h6 : SatIsSaturatedNamespace M) : SatIsSaturatedNamespace M := gen _ (𝔟.sat.mul.aux20 h6.sat.mul)
def pull (Λ : Struct34 K) (𝔟 : SatIsSaturatedNamespace M) : SatIsSaturatedNamespace M := ⟨_, 𝔟.sat.pull Λ⟩
def hom {N : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom N.toLatticeSystem) (𝔟 : SatIsSaturatedNamespace M) : SatIsSaturatedNamespace N := ⟨_, 𝔟.sat.hom φ⟩
def fn217 (γ : GL (Fin 2) K) (𝔟 : SatIsSaturatedNamespace M) : SatIsSaturatedNamespace M := ⟨_, 𝔟.sat.fn217 γ⟩
def eq54 {N : FinSystem.{0} K} (d : FinSystem.FintypeSubImp M N) (𝔟 : SatIsSaturatedNamespace M) : SatIsSaturatedNamespace N := gen _ (𝔟.sat.mul.eq54 d)

variable (𝔟 h6 : SatIsSaturatedNamespace M)
def eq20 (p : K × K) : M.Sub Unit := ⨆ e, (𝔟.b e).map (binaryMonomials p e)
def fn262 : ℝ := ⨆ e, (FinSystem.dimOf (𝔟.b (e + 1)) - FinSystem.dimOf (𝔟.b e))
def BddAboveRangeEq : Prop := BddAbove (Set.range fun e : ℕ => e * 𝔟.fn262 - FinSystem.dimOf (𝔟.b e))
def fn179 : ℝ := ⨆ e : ℕ, (e * 𝔟.fn262 - FinSystem.dimOf (𝔟.b e))
def fn125 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : M.Sub (Fin q) :=
  ⨆ e, ((𝔟.b e).pullback (linFactorZeroPow g e)).map (trunc K q e)

end SatIsSaturatedNamespace
end ProjLine
end CoreLib
