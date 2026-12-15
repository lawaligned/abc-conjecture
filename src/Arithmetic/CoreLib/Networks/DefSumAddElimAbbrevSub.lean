module

public import Arithmetic.CoreLib.Networks.ElimAbbrevDefOne
import Arithmetic.CoreLib.Networks.Lemmas4
import Arithmetic.CoreLib.Networks.ConvexOnUnivEqGt
import Arithmetic.CoreLib.Networks.DefSumSomeOnePowerOfFin

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSEq12
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]

private theorem continuous_eq_gt_defSum (F : Flat) {Y : Type} [Fintype Y] (S : (Option V → Y) → ℚ) (y : V → Plane) :
    Continuous fun q => F.val (defSumLogStruct S (elimAbbrevDefOne q y)) :=
  continuousOn_univ.1 ((convexOn_univ_eq_gt F S y).continuousOn isOpen_univ)

private theorem lineMap_mem_segment_lineMap (o b : Plane) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) :
    AffineMap.lineMap o b s ∈ segment ℝ o (AffineMap.lineMap o b t) := by
  rw [segment_eq_image_lineMap]
  refine ⟨s / t, ⟨by positivity, (div_le_one ht).2 hst⟩, ?_⟩
  rw [AffineMap.lineMap_lineMap_right]
  congr 1
  field_simp

theorem defSum_add_elimAbbrev_sub (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I] [MulAction G I]
    [MulAction.IsPretransitive G I] {T : (V → X) → ℚ} (h0 : T ≠ 0) {u : V} {c : X → I} (hG : Eq10 G T u c)
    (y : V → Plane) (b : Plane) :
    F.val (defSumLogStruct T y) + (F.g (elimAbbrevDefOne b y) - F.g y) * Real.log (Fintype.card I) ≤
      F.val (defSumLogStruct (someOneEq T u c) (elimAbbrevDefOne b y)) := by
  let pt : ℝ → Plane := AffineMap.lineMap (y u) b
  have h6 : Continuous pt := AffineMap.lineMap_continuous
  have total := aux119 (𝔲 := fun t => F.val (defSumLogStruct (someOneEq T u c) (elimAbbrevDefOne (pt t) y)))
    (h := fun t => F.g (elimAbbrevDefOne (pt t) y) * Real.log (Fintype.card I)) ((continuous_eq_gt_defSum F _ y).comp h6)
    ((((continuous_eq_gt_defSum F _ y).comp h6).div_const _).mul_const _) fun η r hη hr h1 => by
      rw [← sub_mul]
      refine aux29 F hG h0 (lineMap_mem_segment_lineMap _ _ (by linarith) (by linarith) (by linarith))
        (lineMap_mem_segment_lineMap _ _ (by linarith) (by linarith) (by linarith)) ?_
      simp only [pt, AffineMap.lineMap_apply_module]
      module
  have start : F.g (elimAbbrevDefOne (y u) y) = F.g y := F.eq265 <| by
    ext q
    simpa [Option.exists] using fun h => ⟨u, h⟩
  have fn203 := defSum_le_defSum_someOne T u c F.toImpZeroImp y
  simp only [pt, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, start] at total
  rw [sub_mul]
  linarith

end CoreLib.Networks.NSEq12
