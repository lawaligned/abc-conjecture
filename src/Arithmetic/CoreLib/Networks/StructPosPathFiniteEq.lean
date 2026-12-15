module

public import Arithmetic.CoreLib.Networks.FintypeDecidable
public import Arithmetic.CoreLib.Networks.FintypeDecidable2
public import Arithmetic.CoreLib.Networks.PrimeEqGt
public import Arithmetic.CoreLib.Networks.Lemmas3
public import Arithmetic.CoreLib.Networks.StructPosPath
public import Arithmetic.CoreLib.Networks.NonemptyFinSystem

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks

theorem struct_posPath_finiteEq (C : SetFlatClosed) (Z : FinSystemZeroMassTotalOfEq C.F) : ∃ Δ, Struct16 VarPath.PosPath (finiteEqOfFinite Z.F) Δ := by
  refine struct_posPath _ fun I E P hP => ?_
  refine aux330 I E _ (Z.finiteEq_finiteEq_finiteEq I E) (Z.fintypeDecidable_finiteEq I E) P hP (primeEqGt C Z I E) (fun ℓ hℓ => ?_)
    (fintypeDecidable_finiteEq_primeEq C Z P hP)
  have hp := hP ℓ hℓ
  rw [primeEq_eq_eqBdd C hp Z]
  set Φ := eqBddEq C hp Z I E
  exact ⟨⟨Φ.fintypeDecidable13, Φ.fintypeDecidable22, Φ.fintypeDecidable38 hp.ne_zero (zeroLt_smul_eq_zeroLt C hp), Φ.fintypeDecidable43, Φ.fintypeDecidable5, Φ.fintypeDecidable21,
    Φ.field141 Z⟩, Φ.fintypeDecidable9, Φ.fintypeDecidable14⟩

theorem pred57 (C : SetFlatClosed) (Z : FinSystemZeroMassTotalOfEq C.F) : Pred17 :=
  let ⟨Δ, hΔ⟩ := struct_posPath_finiteEq C Z
  ⟨⟨Z.M, Z.mass, Z.F, Z.move, Z.normal, Z.add, Z.prod, Δ, hΔ⟩⟩

theorem eqEq22 (C : SetFlatClosed) : Pred17 :=
  let ⟨Z⟩ := nonempty_finSystem C.F (C.fn14 _ C.mem)
  pred57 C Z

end CoreLib.Networks
