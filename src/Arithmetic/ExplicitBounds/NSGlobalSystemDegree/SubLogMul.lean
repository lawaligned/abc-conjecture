import Arithmetic.CoreLib.DegreeFn.SubSumTrivEq
import Arithmetic.CoreLib.GlobalSystem.StepEqOneIffIntegralIn
import Arithmetic.CoreLib.DegreeFn.DataFin2
import Arithmetic.CoreLib.DegreeFn.SumMemPadicValInt
import Arithmetic.CoreLib.ProjLine.StepLeBoxProdFin
import Arithmetic.CoreLib.ModP.DependsOnRV
import Arithmetic.CoreLib.NSAbsFinEq.PredStepEqLe
import Arithmetic.CoreLib.SubUnitFintype.SubUnitFintype
import Arithmetic.ExplicitBounds.NSFinsetPrimesImp.AbsAtomEqGtOne

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSGlobalSystemDegree
open CoreLib CoreLib.GlobalSystem MetricCone

variable {A : GlobalSystem} (d : DegreeFn A)

def def3 (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ :=
  d.deg T + Real.log q * A.inclOfOneDef q T n

def subLogMul (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ :=
  d.D y - Real.log q * (A.pl q).b y n

def subLogMulRelInclDef (A : GlobalSystem) (q : Nat.Primes) (U U' : A.M.Sub Unit) : ℝ :=
  NSFinsetPrimesImp.sumPrimesLog A U U' - Real.log q * A.relInclOfToReal q U U'

def sumSubZero {k : ℕ} (E : Data2FinImpMatrixFin A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.eq20 (0, 1)) + 186 * (E.eq_add : ℝ) ^ 2 * Real.log (2 * E.H * E.eq_add)

abbrev appUnitDef (A : GlobalSystem) (g : RenamingGroup CoordIdx) (T : A.M.Sub Unit) : A.M.Sub Unit :=
  (A.act.hom g).app Unit T

def fn223 {A : GlobalSystem} (q : Nat.Primes) (z x : A.M.F) : ℝ :=
  (A.pl q).b z ((A.pl q).eq55 x) - inner_ x.average2 z.average2

def GlobalSystemDegreeFnDataFin : Prop :=
  ∀ (A : GlobalSystem) (d : DegreeFn A) (k : ℕ) (E : Data2FinImpMatrixFin A k) (s : ℤ) (u G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 →
    (u : ℤ) ∣ s → E.Pred49 (0, 1) → E.Pred49 ((s : ℚ), 1) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * NSFinsetPrimesImp.fn209 A u G ((E.eq20 (0, 1)).step a) ((E.eq20 ((s : ℚ), 1)).step ((a : ℝ) -
          G * k)) ≤
        sumSubZero d E

def GlobalSystemDegreeFnPrimesRenamingGroup : Prop :=
  ∀ (A : GlobalSystem) (d : DegreeFn A) (q : Nat.Primes) (g : RenamingGroup CoordIdx) (n : A.X q),
    (∀ T, A.inclOfOneDef q (appUnitDef A g T) (g • n) = A.inclOfOneDef q T n) ∧
    (∀ T, A.Struct70 T → def3 d q (g • n) (appUnitDef A g T) = def3 d q n T) ∧
    (∀ y, A.RangeStepFinite y → subLogMul d q (g • n) (A.toFieldSystem.eqEq9 g y) = subLogMul d q n y) ∧
    ∀ y z, A.along q (A.toFieldSystem.eqEq9 g y) (A.toFieldSystem.eqEq9 g z) = A.along q y z

def GlobalSystemDegreeFnPrimesEqZero : Prop :=
  ∀ (A : GlobalSystem) (d : DegreeFn A) (q : Nat.Primes) (n n' : A.X q), (A.pl q).fn269 n = 0 →
    (A.pl q).fn269 n' = 0 →
    (∀ T, |def3 d q n T - def3 d q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |subLogMul d q n y - subLogMul d q n' y| ≤ Real.log q * (nrm y.average2 * dist n n')) ∧
    (∀ S T : A.M.Sub Unit, |A.inclOfOneDef q S n - A.inclOfOneDef q T n| ≤ √(ModularVal.spread S T) * dist n PosPath.o) ∧
    (∀ y, A.RangeStepFinite y → -subLogMul d q n y ≤ Real.log q * dist n PosPath.o * nrm y.average2) ∧
    ∀ y w : A.M.F, subLogMul d q ((A.pl q).eq55 w) y ≤ d.D y - Real.log q * inner_ y.average2 w.average2

def GlobalSystemDegreeFnPrimes2 : Prop :=
  ∀ (A : GlobalSystem) (d : DegreeFn A) (q : Nat.Primes) (n : A.X q), (A.pl q).fn269 n = 0 →
    (∀ (T : A.M.Sub Unit) (c : ℝ≥0),
      subLogMul d q n (c • RFiltration.indic T) = -(c * def3 d q n T)) ∧
    ∀ (C : ℝ) (y z : A.M.F) (R : ℕ), d.ZeroLtImp14 C → 1 ≤ R → A.RangeStepFinite y → A.RangeStepFinite z → ProjLine.IntegralIn y R →
      ProjLine.IntegralIn z R →
      subLogMul d q n (y ⊞₂ z) ≤
        subLogMul d q n y + subLogMul d q n z + C * R * Real.log (2 * R)

def GlobalSystemDegreeFnPrimes4 : Prop :=
  ∀ (A : GlobalSystem) (d : DegreeFn A) (q : Nat.Primes) (n : A.X q)
    (S T : A.M.Sub Unit), A.Struct70 S → A.Struct70 T → 0 ≤ subLogMulRelInclDef A q S T ∧
    def3 d q n S + def3 d q n T + subLogMulRelInclDef A q S T ≤
      def3 d q n (S ⊔ T) + def3 d q n (S ⊓ T) + 4

def GlobalSystemDegreeFnPrimes5 : Prop :=
  ∀ (A : GlobalSystem) (d : DegreeFn A) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ),
    (A.pl q).fn269 n = 0 → A.RangeStepFinite y → ProjLine.IntegralIn y R → 0 < L →
    A.RangeStepFinite (NSAbsFinEq.zero2.Pred41 (a : ℝ) (L : ℝ≥0) y) ∧
    ProjLine.IntegralIn (NSAbsFinEq.zero2.Pred41 (a : ℝ) (L : ℝ≥0) y) (R + L) ∧
    d.D (NSAbsFinEq.zero2.Pred41 (a : ℝ) (L : ℝ≥0) y) ≤ d.D y ∧
    nrm (NSAbsFinEq.zero2.Pred41 (a : ℝ) (L : ℝ≥0) y).average2 ≤ nrm y.average2 ∧
    (∀ P, A.pushforwardEqRes P (NSAbsFinEq.zero2.Pred41 (a : ℝ) (L : ℝ≥0) y) =
      NSAbsFinEq.zero2.Pred41 (a : ℝ) (L : ℝ≥0) (A.pushforwardEqRes P y)) ∧ ∃ c : ℤ, a < c ∧ c ≤ a + L ∧
      subLogMul d q n (NSAbsFinEq.zero2.Pred41 (a : ℝ) (L : ℝ≥0) y) - subLogMul d q n y ≤
        L * def3 d q n (y.step c)

def GlobalSystemDegreeFnPrimes3 : Prop :=
  ∀ (A : GlobalSystem) (_ : DegreeFn A) (q : Nat.Primes) (U U' : A.M.Sub Unit), A.Struct70 U → A.Struct70 U' →
    (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → NSFinsetPrimesImp.fn209 A m φ U U' ≤ NSFinsetPrimesImp.fn209
        A m φ' U U') ∧
    (∀ (m : ℕ) (φ : ℝ) (V : A.M.Sub Unit), 0 ≤ φ → ¬ (q : ℕ) ∣ m → NSFinsetPrimesImp.fn209 A m φ (U ⊔
        U') V ≤
          NSFinsetPrimesImp.fn209 A m φ U V + NSFinsetPrimesImp.fn209 A m φ U' V + subLogMulRelInclDef A q U
              U' ∧
        NSFinsetPrimesImp.fn209 A m φ V (U ⊓ U') ≤
          NSFinsetPrimesImp.fn209 A m φ V U + NSFinsetPrimesImp.fn209 A m φ V U' + subLogMulRelInclDef A q U
              U') ∧
    ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) →
      Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
      ∑ f, (Real.log (m f) * φ f * ModularVal.rel U U' - NSFinsetPrimesImp.fn209 A (m f) (φ f) U U') ≤
        subLogMulRelInclDef A q U U'

def GlobalSystemRenamingGroupCoordIdx : Prop :=
  ∀ (A : GlobalSystem) (g : RenamingGroup CoordIdx) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit),
    NSFinsetPrimesImp.fn209 A m φ (appUnitDef A g U) (appUnitDef A g U') = NSFinsetPrimesImp.fn209
        A m φ U U'

def GlobalSystemPrimesAdd : Prop :=
  ∀ (A : GlobalSystem) (q : Nat.Primes) (x Θ T : A.M.F),
    (A.pl q).b T ((A.pl q).eq55 x) + inner_ T.average2 Θ.average2 - nrm T.average2 * √(2 * fn223 q Θ x) ≤
      (A.pl q).b T ((A.pl q).eq55 (x ⊞₂ Θ))

def GlobalSystemDegreeFnPrimesGeZero : Prop :=
  ∀ (A : GlobalSystem) (_ : DegreeFn A) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ)
    (m : ℝ≥0), A.RangeStepFinite w → A.RangeStepFinite Θ → ProjLine.IntegralIn w R → ProjLine.IntegralIn Θ R → 0 < N →
    fn223 q (m • Θ) (m • w) ≤ m * (A.along q ((N : ℝ≥0) • w) Θ + m * nrm Θ.average2 ^ 2 / (2 * N))

structure Lipschitz : Prop where
  globalSystem3 : GlobalSystemDegreeFnDataFin
  field115 : GlobalSystemDegreeFnPrimesRenamingGroup
  lipschitz : GlobalSystemDegreeFnPrimesEqZero
  aux14 : GlobalSystemDegreeFnPrimes2
  globalSystem4 : GlobalSystemDegreeFnPrimes4
  globalSystem2 : GlobalSystemDegreeFnPrimes5
  fn209 : GlobalSystemDegreeFnPrimes3
  globalSystem : GlobalSystemRenamingGroupCoordIdx
  fn201 : GlobalSystemPrimesAdd
  fn223 : GlobalSystemDegreeFnPrimesGeZero

end ExplicitBounds2.NSGlobalSystemDegree
