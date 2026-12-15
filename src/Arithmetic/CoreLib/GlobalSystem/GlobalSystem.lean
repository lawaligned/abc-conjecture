module

public import Arithmetic.CoreLib.Place.OfDistLe
public import Arithmetic.CoreLib.InclOfFintypeSub.InclOfFintypeSub
public import Arithmetic.CoreLib.ProjLine.Lemmas4Imports
import Arithmetic.CoreLib.Closed.EqApp

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

abbrev AlgebraicClosureZModOne (P : Nat.Primes) : Type := @AlgebraicClosure (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
instance (P : Nat.Primes) : Field (AlgebraicClosureZModOne P) :=
  @AlgebraicClosure.instField (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
instance (P : Nat.Primes) : Infinite (AlgebraicClosureZModOne P) := IsAlgClosed.instInfinite
instance (P : Nat.Primes) : CharP (AlgebraicClosureZModOne P) P.1 :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  (inferInstance : CharP (AlgebraicClosure (ZMod P.1)) P.1)

structure GlobalSystem extends FieldSystem ℚ where
  prod : FinsetDisjointImp VarPath.IsTame F
  dense : ∀ ι [Fintype ι] (S : M.Sub ι), ∀ ε > 0, ∃ S', toFieldSystem.Struct70 S' ∧ ModularVal.spread S S' < ε
  pl : Nat.Primes → Place2 (M.Sub Unit)
  eqUniv : ∀ ℓ, (pl ℓ).B = Set.univ
  fn87 : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q : ℤ, q ≠ 0 →
    LatticeSystem.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (pl ℓ).T.powerOf (padicValInt ℓ q) S
  inclOf : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.toLatticeSystem.Sub ι
  inclOfEqInclOf : ∀ ℓ S, inclOf ℓ S = (pl ℓ).inclOf S
  fintypeSubMemAnd : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι), (pl ℓ).T.MemAndLe (inclOf ℓ S) ∧ (pl ℓ).T.fn262 (inclOf ℓ S) = FinSystem.dimOf S
  fintypeSub2 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    inclOf ℓ (S.oplus S' : M.Sub (ι ⊕ κ)) = (inclOf ℓ S).oplus (inclOf ℓ S')
  field68 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    inclOf ℓ (S ⊓ S'.pullback (castMat ℚ t)) = inclOf ℓ S ⊓ (inclOf ℓ S').pullback t
  field76 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (inclOf ℓ S).map t ≤ inclOf ℓ (S.map (castMat ℚ t))
  sysActionRenamingGroupCoordIdx : ∀ ℓ, (pl ℓ).T.SysAction (RenamingGroup CoordIdx)
  fintypeSubSysAction : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι), (sysActionRenamingGroupCoordIdx ℓ).app g (inclOf ℓ S) = inclOf ℓ ((act.hom g).app ι S)
  fintypeDecidableEqImp : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ) (U : ρ → M.Sub Unit) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ), (∀ j, U j ∈ toFieldSystem.fn143) → S 0 = ProjLine.boxProd U →
    (∀ i : Fin n, S (i + 1) = S i ⊔ LatticeSystem.Sub.along (fun j => (v j i : ℚ)) ⊤) → S n = ⊤ →
    ∃ w, NonnegZeroLe2 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => FinSystem.dimOf (U j)) fun i : Fin n => FinSystem.dimOf (S (i + 1)) - FinSystem.dimOf (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n, (pl ℓ).T.rel (inclOf ℓ (S (i + 1)))
        (inclOf ℓ (S i) ⊔ LatticeSystem.Sub.along (fun j => v j i) (pl ℓ).T.o) ≤
      ENNReal.ofReal (sumMulLog (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w)
  res : ∀ P : Nat.Primes, FieldSystem (AlgebraicClosureZModOne P)
  red : ∀ P {ι : Type} [Fintype ι], M.Sub ι →o (res P).M.Sub ι
  fintypeSubDimOfEq : ∀ P {ι} [Fintype ι] (S : M.Sub ι), FinSystem.dimOf (M := (res P).M) (red P S) = FinSystem.dimOf S
  varPathCoordIdxIsTameImpRed : ∀ P (x : VarPath CoordIdx) a, x.IsTame → red P ((F x).step a) = ((res P).F x).step a
  fintypeSub : ∀ P g ι [Fintype ι] (S : M.Sub ι),
    red P ((act.hom g).app ι S) = ((res P).act.hom g).app ι (red P S)
  sub7 : ∀ P {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    red P (S.oplus S' : M.Sub (ι ⊕ κ)) = (red P S).oplus (red P S')
  field87 : ∀ P {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (red P S).map (castMat _ t) ≤ red P (S.map (castMat ℚ t)) ∧
    (res P).M.rel (red P (S.map (castMat ℚ t))) ((red P S).map (castMat _ t)) ≤
      (pl P).T.rel (inclOf P (S.map (castMat ℚ t))) ((inclOf P S).map t)

namespace GlobalSystem
variable (A : GlobalSystem) {ι κ : Type} [Fintype ι] [Fintype κ]
def relInclOfMapCastMatInclOf (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.inclOf ℓ (S.map (castMat ℚ t))) ((A.inclOf ℓ S).map t)).toReal
def fn119 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.relInclOfMapCastMatInclOf ℓ t S
theorem red_top_sub_unit (P : Nat.Primes) : A.red P (⊤ : A.M.Sub Unit) = ⊤ :=
  ValLattice.eq_top6 (L := (A.res P).M.Sub Unit) (((A.fintypeSubDimOfEq P ⊤).trans A.mass).trans (A.res P).mass.symm).ge
def pushforwardEqRes (P : Nat.Primes) (y : A.M.F) : (A.res P).M.F :=
  RFiltration.pushforward (L' := (A.res P).M.Sub Unit) (A.red P) (A.fintypeSubDimOfEq P) (A.red_top_sub_unit P) y
def RangeStepFinite (y : A.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, A.toFieldSystem.Struct70 (y.step a)
abbrev X (ℓ : Nat.Primes) := (A.pl ℓ).T.toSubUnitFintype.X
instance (ℓ : Nat.Primes) : MulAction (RenamingGroup CoordIdx) (A.X ℓ) := (A.sysActionRenamingGroupCoordIdx ℓ).smulEqOne_smulEqMul_smul
instance (ℓ : Nat.Primes) : IsIsometricSMul (RenamingGroup CoordIdx) (A.X ℓ) := ⟨(A.sysActionRenamingGroupCoordIdx ℓ).isometry_appOne⟩
theorem smul_eq_smul_eq (ℓ) (g : RenamingGroup CoordIdx) (n : A.X ℓ) :
    (A.pl ℓ).fn269 (g • n) = (A.pl ℓ).fn269 n ∧ g • (PosPath.o : A.X ℓ) = PosPath.o :=
  ⟨(A.sysActionRenamingGroupCoordIdx ℓ).fn269 g n.pt.2, (A.sysActionRenamingGroupCoordIdx ℓ).appOne_eq2 g⟩
theorem fintypeDecidable49 (ℓ : Nat.Primes) : (A.pl ℓ).T.FintypeDecidableEqMem ℓ := A.fn87 ℓ
theorem average_eq_zero3 (y : A.M.F) (h : ∀ g : RenamingGroup CoordIdx, A.toFieldSystem.eqEq9 g y = y) : y.average2 = 0 :=
  A.toFieldSystem.average_eq_zero3 A.prod (A.dense Unit) y h
def inclOf2 (ℓ : Nat.Primes) : InclOfFintypeSub A.M (A.pl ℓ).T :=
  ⟨A.inclOf ℓ, A.fintypeSubMemAnd ℓ, A.fintypeSub2 ℓ, A.field68 ℓ, A.field76 ℓ⟩
theorem pushforwardEq_eq_res (P : Nat.Primes) {x : VarPath CoordIdx} (h : x.IsTame) : A.pushforwardEqRes P (A.F x) = (A.res P).F x :=
  RFiltration.ext (funext fun a => A.varPathCoordIdxIsTameImpRed P x a h)
private theorem rFiltration_eqEq_eq_sysAction (ℓ) (g : RenamingGroup CoordIdx) {y : A.M.F} (hy : (Set.range y.step).Finite) :
    (A.pl ℓ).rFiltrationImp (A.toFieldSystem.eqEq9 g y) = (A.sysActionRenamingGroupCoordIdx ℓ).appOneTheoremOne g ((A.pl ℓ).rFiltrationImp y) := by
  have hy' : (Set.range (A.toFieldSystem.eqEq9 g y).step).Finite :=
    (hy.image ((A.act.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  have hC : ∀ S, (A.pl ℓ).inclOf S ∈ (A.pl ℓ).T.C Unit := fun S => ((A.pl ℓ).pure S).1
  refine PosPath.ext (Subtype.ext ((A.sysActionRenamingGroupCoordIdx ℓ).eq_app g (fun β => (A.pl ℓ).T.fintypeMemPowerOf _ _ (hC _))
    ((A.pl ℓ).T.fintypeLe _ ((A.pl ℓ).rFiltrationImp y).pt.2) ((A.pl ℓ).T.fintypeLe _ ((A.pl ℓ).rFiltrationImp _).pt.2) ((A.pl ℓ).rFiltrationRangeStep y hy) ?_))
  simp only [(A.sysActionRenamingGroupCoordIdx ℓ).powerOf g _ _ (hC _)]
  simpa only [← A.inclOfEqInclOf, A.fintypeSubSysAction, FieldSystem.eqEq_step_eq_app] using (A.pl ℓ).rFiltrationRangeStep _ hy'
theorem smul_eq_smul39 (ℓ) (g : RenamingGroup CoordIdx) (y z : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).eq55 (A.toFieldSystem.eqEq9 g y) = g • (A.pl ℓ).eq55 y ∧
    (A.pl ℓ).b (A.toFieldSystem.eqEq9 g z) (g • n) = (A.pl ℓ).b z n := by
  have key := (A.pl ℓ).eq_and_eq12 _ ((A.sysActionRenamingGroupCoordIdx ℓ).isometry_appOne g) (A.toFieldSystem.eqEq9 g)
    (A.toFieldSystem.isometry_eqEq g).continuous (A.toFieldSystem.eqEq_smul_eq_smul g)
    (fun y => by rw [RFiltration.average2, RFiltration.average2, A.toFieldSystem.eqEq_average_eq_average, A.toFieldSystem.eqEq_aux_eq_eqEq_aux])
    fun _ hy => A.rFiltration_eqEq_eq_sysAction ℓ g hy
  exact ⟨(key y n).1, (key z n).2⟩
end GlobalSystem

end CoreLib
