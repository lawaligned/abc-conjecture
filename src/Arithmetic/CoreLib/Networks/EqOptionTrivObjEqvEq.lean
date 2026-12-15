module

public import Arithmetic.CoreLib.Networks.ExistsFintypeImpFintypeImp
public import Arithmetic.CoreLib.Networks.FintypeImp
public import Arithmetic.CoreLib.Networks.LogImageUnionLeLogImage
public import Arithmetic.CoreLib.Networks.TameAnd
import Arithmetic.CoreLib.Networks.LimFintypeImp

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks

variable {I I' : Finset BitIdx} {x : VarPath BitIdx} {j : ℕ}

theorem memZero_existsMem (hx : x.IsTame) : MemZeroLt x (existsMemZeroFilter x) := NSEq4.memZero_existsMem hx
theorem existsMem_subset {E : Finset ℝ} (h : MemZeroLt x E) : existsMemZeroFilter x ⊆ E := NSEq4.existsMem_subset h
theorem eqOption_trivObj_eqvEq : (eqOptionExistsMemAbbrev I j VarPath.trivObj).EqvEqEqLabelledNetwork := NSEq4.eqOption_trivObj_eqvEq
theorem eqOption_aux_eqv_eqOption_rescaleBy (hx : x.IsTame) {y : ℝ} (hy : 0 ≤ y) : (eqOptionExistsMemAbbrev I j (aux48 x y)).Eqv ((eqOptionExistsMemAbbrev I j x).rescaleBy y) :=
  NSEq4.eqOption_aux_eqv_eqOption_rescaleBy hx hy
theorem eqOption_eqv_eqOption : (eqOptionExistsMemAbbrev I j x).aux27.Eqv (eqOptionExistsMemAbbrev I j x) := NSEq4.eqOption_eqv_eqOption
theorem tendsto_eq_gt_eqOption_field_atTop_zero (I : Finset BitIdx) (x : VarPath BitIdx) : Tendsto (fun j => (eqOptionExistsMemAbbrev I j x).field23) atTop (𝓝 0) :=
  NSEq4.tendsto_eq_gt_eqOption_field_atTop_zero I x
theorem paired_eqOption_le (F : Flat) {x y : VarPath BitIdx} (hx : field45 I x) (hy : field45 I y) {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (paired s (eqOptionExistsMemAbbrev I j y) (eqOptionExistsMemAbbrev I j x)).ex F s ≤ B := NSEq4.paired_eqOption_le F hx hy hs

theorem aux225 (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (VarPath BitIdx × VarPath BitIdx)) (a : ι → Tag (VarPath BitIdx × VarPath BitIdx)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, field45 I (b k).c.1 ∧ field45 I' (b k).c.2) (ha : ∀ i, field45 I (a i).c.1 ∧ field45 I' (a i).c.2) {η : ℝ}
    (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (eqGt20 1 (fun k => (eqOptionExistsMemAbbrev (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (eqOptionExistsMemAbbrev (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (eqGt20 1 (fun k => ((eqOptionExistsMemAbbrev I j (b k).c.1).mul (eqOptionExistsMemAbbrev I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((eqOptionExistsMemAbbrev I j (a i).c.1).mul (eqOptionExistsMemAbbrev I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := NSEq4.aux225 F hd b a m hb ha hη

theorem finsetBit_and_struct (F : Flat) : ∃ r, FinsetBitIdxFintype F r ∧ r.Struct55 := NSEq4.finsetBit_and_struct F

theorem FinsetBitIdxFintype.aux27 {F F' : Flat} (hm : StructPlaneEq F F') {r} (h : FinsetBitIdxFintype F r) : FinsetBitIdxFintype F' r.aux27 :=
  NSEq4.finsetBit_aux hm h

end CoreLib.Networks
