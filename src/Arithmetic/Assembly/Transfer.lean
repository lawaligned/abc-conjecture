import Arithmetic.AbcSetup.Parameters
import Arithmetic.CriterionConclusion
import Arithmetic.E.NSAbsSomeEq.ValLatticePredImp

namespace Arithmetic2.Assembly
def mulSqrtLog (b : ℕ) : ℕ := 2 * Nat.sqrt (Nat.log 2 (6 * b) + 1) + 3
def transferBound (c n E : ℕ) : ℕ := 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * mulSqrtLog (c * n) ^ 2) *
  (128 * n ^ 3 * mulSqrtLog (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n)
def addOneMulTransferBoundPow (L : ℕ → ℕ → ℕ) (c n E k : ℕ) : ℕ := L n ((k + 1) * transferBound c n E ^ 2)
def mulAddPow2 (s k : ℕ) : ℕ := (2 * k + 2) ^ (4 * s + 12)
def mulAddMulMulAddInnerBound (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a) n (mulAddPow2 s k) (AbcSetup.innerBound a s n k) + 1) * AbcSetup.innerBound a s n k
def criterionBound (L : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ := AbcSetup.ratToIntBound (mulAddMulMulAddInnerBound (addOneMulTransferBoundPow L))
end Arithmetic2.Assembly

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.Assembly
open CoreLib CoreLib.NSAbsFinEq E
open CoreLib.JetTheory (Term ZeroZero2)
open CoreLib.JetTheory.TransferProp (numAtoms)
open CoreLib.JetTheory.Jet (Alg TruncJets wtLT vanishAt indWt intPt ev)
open CoreLib.ModP (Fbar)

section CMFieldProperties
variable {ι V : Type}
def atomMapEq (w : V) (ws : List V) (T : Finset ι) (x : ℝ) : Term (Constraint ι V) :=
  .foldrSupDef (.atom (.t w T x)) (ws.map fun v => .atom (.t v T x))
def absEqGtOneSub (e : ℝ) : Constraint ι V → Constraint ι V
  | .t z T θ => .t z T ((1 - e) * θ - e)
  | .c ω γ => .c ω ((1 - e) * γ + e)
def AbsEqGt (x : ℝ) : Constraint ι V → Prop
  | .t _ _ θ => x ≤ θ
  | .c _ _ => True
def fn184 (eq45 : V → ℝ) (r : Rule ι V) : Term (Constraint ι V) := .atom (.t r.z r.T (eq45 r.z))

structure NonnegZeroLe [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N e : ℝ) (k : ℕ)
    (y : V → ι → ℤ) (len : Term (Constraint ι V) → Term (Constraint ι V) → ℝ) : Prop where
  nonneg : ∀ x x', 0 ≤ len x x'
  triangle : ∀ x x' x'', len x x'' ≤ len x x' + len x' x''
  inf_le : ∀ x x' x'', len x (x' ⊓ x'') ≤ len x x' + len x x''
  upper : ∀ (z w : V) (ws : List V) (T T' : Finset ι) (a c : ℝ), T.Nonempty → T ⊆ T' →
    (∀ F ∈ wtLT p dep (Fbar p) 1 ((1 + 3 * e) * N),
      (∀ v ∈ w :: ws, F ∈ vanishAt dep (Fbar p) (intPt p (Fbar p) (y v)) (indWt T) ((c - a - 2 * e) * N)) →
      ev (Fbar p) dep (intPt p (Fbar p) (y z)) F = 0) →
    len (.atom (.t z T' a)) (atomMapEq w ws T c) ≤ 1 / k
  lower : ∀ (z : V) (T : Finset ι) (a : ℝ) (K : Term (Constraint ι V)) (F : Alg (Fbar p) dep), T.Nonempty → 3 * e ≤ a →
    K.AllAtoms (Constraint.IsValid k) → numAtoms K ≤ k → ev (Fbar p) dep (intPt p (Fbar p) (y z)) F ≠ 0 →
    (∀ G ∈ wtLT p dep (Fbar p) 1 (3 * e * N), ∃ h : F * G ∈ TruncJets p dep (Fbar p) N,
      (⟨F * G, h⟩ : TruncJets p dep (Fbar p) N) ∈ ConstantTuple.absAtomEqGtAbsEq p dep N y K) →
    1 ≤ len (.atom (.t z T a)) K
end CMFieldProperties

def TransferProp (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n c E : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ c → 4 ≤ E → ∃ s : ZeroZero2, s.A ≤ F c n E ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F c n E * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ModP.ModPSystem p) (ζ : Struct71 W n) (σ : ℝ)
      (X : G.bool dep → ModP.Omega → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ) (k : ℕ), 0 < k →
      JetTheory.Struct18 ζ (σ ^ 2) → ModP.IsUniform (fun ω α => X α ω) → ((k + 1) * F c n E ^ 2 : ℕ) ≤ σ → σ ^ 3 ≤ p →
      NonnegZeroLe p dep ((1 - 1 / E) * (s.N * σ)) (1 / E) k y fun x x' => F c n E *
        ModularVal.rel (G.eqGtDep s ζ X σ y (x.map (absEqGtOneSub (1 / E)))) (G.eqGtDep s ζ X σ y (x'.map (absEqGtOneSub (1 / E))))

section Sec154
variable (T : Problem) (eq45 : T.V → ℝ)
def MemRulesMap (len : Term (Constraint T.ι T.V) → Term (Constraint T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (u η : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ - u) * len (fn184 eq45 r) (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (len (fn184 eq45 r) f.P + len (fn184 eq45 r) (.atom (.t r.z {f.ϖ} r.θ)))).sum + η
def NeZeroImpLogPlusLe (s : ZeroZero2) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → logPlus M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, ZeroEqZero T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : ModP.ModPSystem p) (ζ : Struct71 W T.n)
      (σ : ℝ) (X : G.bool T.dep → ModP.Omega → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ JetTheory.Struct18 ζ (σ ^ 2) ∧
      ModP.IsUniform (fun ω α => X α ω) ∧ m ≤ σ ∧ σ ^ 3 ≤ p ∧
      ∀ y', (∀ v, PowMulModEq q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
        MemRulesMap T eq45 (fun x x' => ModularVal.rel (G.eqGtDep s ζ X σ y' x) (G.eqGtDep s ζ X σ y' x'))
          (fun v l => logPlus (y v l) / J) 0 (1 / m)
def LeImpNe (e : ℝ) (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ M : ℤ, M ≠ 0 → logPlus M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y a, ZeroEqZero T Q J q y a → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ T.k < p ∧ T.k ≤ N ∧
      N ^ 3 ≤ p ∧ ∀ y', (∀ v, PowMulModEq q ((p : ℤ) ^ T.n) (y v) (a v) (y' v)) → ∃ len,
        NonnegZeroLe p T.dep N e T.k y' len ∧ MemRulesMap T eq45 len (fun v l => logPlus (y v l) / J) (2 * e) (1 / T.k)
def MemRulesMul (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, 2 * e ≤ eq45 r.z ∧ eq45 r.z ≤ T.k ∧ 2 * e ≤ r.θ ∧ (r.K T.o).AllAtoms (AbsEqGt (2 * e))
end Sec154

def ProblemImpZeroZero (L : ℕ → ℕ → ℕ) : Prop := ∀ (T : Problem) (eq45 : T.V → ℝ) (s : ZeroZero2) (m : ℕ) (J : ℝ),
  NSAbsSomeEq.LeLe T s m → (∀ r ∈ T.rules, 0 ≤ eq45 r.z ∧ eq45 r.z ≤ T.k) → L T.n m ≤ J → NeZeroImpLogPlusLe T eq45 s m (L T.n m) J
def ProblemImpWellFormed (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (T : Problem) (eq45 : T.V → ℝ) (c E : ℕ), T.WellFormed →
  (∀ l, T.τ l ≤ 1) → Fintype.card T.ι ≤ c → 4 ≤ E → MemRulesMul T eq45 (1 / E) →
  LeImpNe T eq45 (1 / E) (F c T.n E T.k) (F c T.n E T.k)

def TransferPropTransferBoundImp : Prop := TransferProp transferBound → ∀ L, ProblemImpZeroZero L → ProblemImpWellFormed (addOneMulTransferBoundPow L)
def FactPrimeImpProblemImp : Prop :=
  AuxPoly.FactPrimeLt AuxPoly.fn259 → ∀ F, ProblemImpWellFormed F → AbcSetup.HoldsWithBound RatCriterion (mulAddMulMulAddInnerBound F)
def SizeBoundImpLe : Prop := AbcSetup.SizeBound → ∀ (L : ℕ → ℕ → ℕ) (K j : ℕ), 2 ≤ j → 1 ≤ K →
  (∀ m, 2 ^ (AbcSetup.depth j + 1) ^ 2 ≤ m → L (AbcSetup.depth j + 1) m ≤ m ^ K) →
  AbcSetup.threshold (criterionBound L) j ≤ 2 ^ (2 ^ 28 * j ^ 2 * (j + 300) * (AbcSetup.depth j + 1) ^ 2 * K)

end Arithmetic2.Assembly
