module

public import Arithmetic.CoreLib.FinSystemZeroMass.Lemmas2
public import Arithmetic.CoreLib.CoordIdxImpCoordIdx.NonemptyFull
public import Arithmetic.CoreLib.Full.NonnegZeroFromColsOneMatrix
public import Arithmetic.CoreLib.Full.NonemptyFintypeEqMassInclOf

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

theorem InclOfFintypeSub.of_exists_rFiltration {M : FinSystem.{0} ℚ} {T : Closed2} (b : InclOfFintypeSub M T) (hm : M.totalOf = 1) :
    ∃ rFiltrationImp : M.F → T.X, Continuous rFiltrationImp ∧ ∀ y : M.F, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.powerOf (-β) (b.inclOf (y.step β))) (rFiltrationImp y).pt.1 :=
  T.of_exists_rFiltration (𝔏 := M.Sub Unit) hm b.inclOf (fun S => (b.pure S).1) fun S => (b.pure S).2

def InclOfFintypeSub.fam {M : FinSystem.{0} ℚ} {T : Closed2} (b : InclOfFintypeSub M T) (hm : M.totalOf = 1) : Place2 (M.Sub Unit) where
  T := T
  totalOf_eq_one := hm
  inclOf := b.inclOf
  pure S := (b.pure S).1
  inclOfEq S := (b.pure S).2
  B := Set.univ
  isClosedConvex := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨PosPath.o, trivial⟩⟩
  rFiltrationImp := (b.of_exists_rFiltration hm).choose
  mem5 _ := trivial
  continuous2 := (b.of_exists_rFiltration hm).choose_spec.1
  rFiltrationRangeStep := (b.of_exists_rFiltration hm).choose_spec.2

theorem Full.nonempty_globalSystem2 (Z : Full) : Nonempty GlobalSystem := by
  have D : ∀ ℓ : Nat.Primes, Z.Local2 ℓ := fun ℓ => (Z.nonempty_local2 ℓ.2).some
  have r : ∀ P : Nat.Primes, Fintype2 Z.eqMassEq (D P).inclOf2 (AlgebraicClosureZModOne P) :=
    fun P => ((D P).nonempty_fintype_eqMass_inclOf P).some
  exact ⟨{
    toFieldSystem := Z.eqMassEq
    prod := Z.prod
    dense := fun ι _ S => (Z.gen ι).ge (Set.mem_univ S)
    pl := fun ℓ => (D ℓ).inclOf2.fam Z.rep.mass
    eqUniv := fun _ => rfl
    fn87 := fun ℓ => (D ℓ).fintypeDecidable49 ℓ.2
    inclOf := fun ℓ => (D ℓ).inclOf2.inclOf
    inclOfEqInclOf := fun _ _ => rfl
    fintypeSubMemAnd := fun ℓ => (D ℓ).inclOf2.pure
    fintypeSub2 := fun ℓ => (D ℓ).inclOf2.oplus
    field68 := fun ℓ => (D ℓ).inclOf2.comap
    field76 := fun ℓ => (D ℓ).inclOf2.map
    sysActionRenamingGroupCoordIdx := fun ℓ => (D ℓ).act
    fintypeSubSysAction := fun ℓ g _ _ S => (D ℓ).app_inclOf_eq_inclOf_app ℓ.2 g S
    fintypeDecidableEqImp := Z.nonnegZero_fromCols_one_matrix D
    res := fun P => (r P).res
    red := fun P => (r P).red
    fintypeSubDimOfEq := fun P => (r P).fintypeSubDimOfEq
    varPathCoordIdxIsTameImpRed := fun P => (r P).varPathCoordIdxIsTameImpRed
    fintypeSub := fun P => (r P).fintypeSub
    sub7 := fun P => (r P).sub7
    field87 := fun P => (r P).field87 }⟩

theorem nonempty_globalSystem (m : Struct30) : Nonempty GlobalSystem :=
  let ⟨m'⟩ := m.massMoveNormal.aux498
  let ⟨P⟩ := m'.nonempty_coordIdx
  let ⟨Z⟩ := P.nonempty_full
  Z.nonempty_globalSystem2

end CoreLib
