module

public import Arithmetic.CoreLib.ModP.ISupGeDef
public import Arithmetic.CoreLib.ModP.OneZeroOneDetFinTwoDef
public import Arithmetic.CoreLib.ModP.MaxNatDegreeDef

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity ProjLine Matrix
variable {K : Type} [Field K] {M : FinSystem.{0} K}

structure ImpIdem (M : FinSystem.{0} K) extends ImpIdemMulEqNe M where
  U : ℕ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'
  V : ℕ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'
  u : K → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'
  v : K → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'
  U_zero : U 0 = 1
  zeroEqOne2 : V 0 = 1
  mulEqMul : ∀ i (l : ℕ), π i * U l = U l * π (i + l)
  addMulEqMul : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  mulAddEq : ∀ α i (l : ℕ), π i * u α * π (i + l) = α ^ l • (U l * π (i + l))
  ltImpMulEqZero : ∀ α i j, j < i → π i * u α * π j = 0
  addMulEq : ∀ β i (l : ℕ), π (i + l) * v β * π i = β ^ l • (V l * π i)
  ltImpMul : ∀ β i j, i < j → π i * v β * π j = 0
  addEqMul3 : ∀ α β, u (α + β) = u α * u β
  addEqMul2 : ∀ α β, v (α + β) = v α * v β
  join : ∀ i, (toImpIdemMulEqNe.iSupGeDef i).mapEnd (u 1) = (toImpIdemMulEqNe.ltLt (-i)).mapEnd (v 1)
def ImpIdem.Pred (S : ImpIdem M) (T : M.Sub Unit) : Prop := (∀ i, Stab (S.π i) T) ∧ ∀ l, Stab (S.U l) T ∧ Stab (S.V l) T
structure SpecialLinearGroupFinImp (M : FinSystem.{0} K) extends ImpIdem M where
  ρ : SpecialLinearGroup (Fin 2) K →* M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ
  oneZeroOneEq2 : ∀ α, (ρ (oneZeroOne α)).1 = u α
  oneZeroOneEq : ∀ β, (ρ (oneZeroOneDet_fin_twoDef β)).1 = v β
  invZeroOneEq : ∀ t : Kˣ, (ρ (invZeroDet_fin_two t)).1 = toImpIdemMulEqNe.aux43 fun i => (t : K) ^ (-2 * i - 1)
def elimZeroSub (s : OnePoint K) : SpecialLinearGroup (Fin 2) K := s.elim ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩ oneZeroOne
def SpecialLinearGroupFinImp.defMulAddField (S : SpecialLinearGroupFinImp M) (s : OnePoint K) : M.F := theoremCarrierTheoremCarrierEq (S.ρ (elimZeroSub s)) S.toImpIdemMulEqNe.eqEq14
def mulAddModP (K : Type) [Field K] (a b : ℤ) (n : ℕ) : ℤ → K := fun i => ((Ring.choose (a * i + b) n : ℤ) : K)
end CoreLib.ModP
