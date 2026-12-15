module

public import Arithmetic.CoreLib.CastMat

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

structure Closed2 extends SubUnitFintype.{0} ℤ where
  C : ∀ (ι : Type) [Fintype ι], Sublattice (toLatticeSystem.Sub ι)
  fintypeLe : ∀ ι [Fintype ι], L ι ≤ C ι
  bot_mem' : ∀ ι [Fintype ι], ⊥ ∈ C ι
  fintypeMatrixMemMapMem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, S.map t ∈ C κ
  field52 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, ∀ T ∈ C κ, S ⊓ T.pullback t ∈ C ι
  fintypeMemOplus : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ C ι, ∀ T ∈ C κ, S.oplus T ∈ C (ι ⊕ κ)
  powerOf : ℝ → ∀ {ι : Type} [Fintype ι], toLatticeSystem.Sub ι → toLatticeSystem.Sub ι
  fintypeMemPowerOf : ∀ t {ι} [Fintype ι], ∀ S ∈ C ι, powerOf t S ∈ C ι
  fintypePowerOfOne : ∀ t {ι} [Fintype ι] (A : L ι), powerOf t A.1 = (shift (-t) ι A).1
  zeroLeImpFintypeMem : ∀ t, 0 ≤ t → ∀ {ι} [Fintype ι], ∀ S ∈ C ι, powerOf t S ≤ S
  powerOfEq : ∀ t φ {ι} [Fintype ι], ∀ S ∈ C ι, powerOf t S ⊔ powerOf φ (o.pow ι) = powerOf t (S ⊔ powerOf (φ - t) (o.pow ι))
  fintypeMemPowerOfPowMem : ∀ φ {ι} [Fintype ι], ∀ S ∈ C ι, S ⊔ powerOf φ (o.pow ι) ∈ L ι
  field63 : ∀ {ι} [Fintype ι], ∀ S ∈ C ι, ∀ T ∈ C ι,
    rel S T = ⨆ φ : ℕ, rel (S ⊔ T ⊔ powerOf φ (o.pow ι)) (T ⊔ powerOf φ (o.pow ι))
  limit : ∀ {ι} [Fintype ι] (S : ℕ → toLatticeSystem.Sub ι), (∀ n, S n ∈ L ι) →
    (∀ n, S n = S (n + 1) ⊔ powerOf n (o.pow ι)) → ∃ T ∈ C ι, ∀ n : ℕ, T ⊔ powerOf n (o.pow ι) = S n
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, Tendsto (fun φ : ℝ =>
    rel A (powerOf (-φ) (o.pow ι)) + rel (powerOf φ (o.pow ι)) A) atTop (𝓝 0)

namespace Closed2
variable (T : Closed2) {ι κ : Type} [Fintype ι] [Fintype κ]
abbrev Sub (ι : Type) := T.toLatticeSystem.Sub ι
abbrev X := T.toSubUnitFintype.X
def MemAndLe (S : T.toLatticeSystem.Sub ι) : Prop :=
  S ∈ T.C ι ∧ S ≤ T.o.pow ι ∧ ∀ t, 0 ≤ t → S ⊓ T.powerOf t (T.o.pow ι) = T.powerOf t S
def fn262 (S : T.toLatticeSystem.Sub ι) : ℝ := (T.rel S (T.powerOf 1 (T.o.pow ι))).toReal
def fn248 (S S' : T.toLatticeSystem.Sub ι) : ℝ := (T.rel S S').toReal - (T.rel S' S).toReal
def window (φ : ℝ) (S : T.Sub ι) : T.Sub ι := S ⊔ T.powerOf φ (T.o.pow ι)
def fn87 (S : T.Sub ι) (φ : ℝ) : ℝ := (T.rel S (T.powerOf φ (T.o.pow ι))).toReal
def MemAndMemLeAnd (s : Set (T.Sub ι)) (S : T.Sub ι) : Prop :=
  S ∈ T.C ι ∧ (∀ A ∈ s, S ≤ A) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, B ≤ A) → B ≤ S
def MemAndMem2 (s : Set (T.Sub ι)) (S : T.Sub ι) : Prop :=
  S ∈ T.C ι ∧ (∀ A ∈ s, A ≤ S) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, A ≤ B) → S ≤ B
open Classical in
def existsMemAndBot (s : Set (T.Sub ι)) : T.Sub ι := if h : ∃ S, T.MemAndMemLeAnd s S then h.choose else ⊥
open Classical in
def existsMemAndBotDefSub (s : Set (T.Sub ι)) : T.Sub ι := if h : ∃ S, T.MemAndMem2 s S then h.choose else ⊥
def eq2 (S : T.Sub ι) : T.Sub ι := T.existsMemAndBotDefSub (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.powerOf (-t) S)
def FintypeDecidableEqMem (ℓ : ℕ) : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  LatticeSystem.Sub.map (q • (1 : Matrix ι ι ℤ)) S = T.powerOf (padicValInt ℓ q) S
def FintypeDecidableEqMemNeZero : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  LatticeSystem.Sub.map (q • (1 : Matrix ι ι ℤ)) S = S

end Closed2

end CoreLib
