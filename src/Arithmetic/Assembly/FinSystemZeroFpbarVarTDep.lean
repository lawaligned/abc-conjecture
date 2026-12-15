import Arithmetic.Assembly.Transfer
import Arithmetic.CoreLib.JetTheory.ActOnTheoremStruct
import Arithmetic.CoreLib.JetTheory.DimOfAddMulBasisVec
import Arithmetic.CoreLib.JetTheory.DefVarTDep
import Arithmetic.Criterion
import Arithmetic.CoreLib.JetTheory.FinrankSubFinrank
import Arithmetic.CoreLib.JetTheory.NumAtoms
import Arithmetic.CoreLib.JetTheory.InclOfDepMemWtEq

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.Assembly
open CoreLib CoreLib.FinSystem CoreLib.LatticeSystem
open CoreLib.JetTheory (Term)
open CoreLib.JetTheory.TransferProp (Fpbar Def2 fn126 Eq6 Zero3 ImpMonImp Struct20 Struct39 fn219 one11 fn216)
open CoreLib.JetTheory.Jet (Mon VarT Alg intPt weightEqGt SurjLeImp wtLT vanishAt indWt)

section Blocks
variable (p : ℕ) [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
structure ImpSubUnit (Ω : FinSystem.{0} (Fpbar p)) (j : B → ℕ) (κ : ℝ) extends Struct20 p Ω j κ where
  Ξ : B → ℝ → Ω.Sub Unit
  pred5 : ∀ β c, C.Pred37 (Ξ β c)
  inf_le : ∀ β a a', C.cell {ω | a ≤ (ω β).1} ⊓ Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 a' ≤ Ξ β (a + a')
  tail : ∀ β (E : Set (Def2 B)) (c s : ℝ), MeasurableSet E → 0 ≤ s →
    (∀ ω ∈ E, (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ c) →
    dimOf (C.cell E ⊓ Ξ β c) ≤ Real.exp (-s ^ 2 / (4 * κ)) * C.ν.real E

variable {p} {j : B → ℕ} {Ω : FinSystem.{0} (Fpbar p)} {κ : ℝ}
structure FinSystemZeroFpbarLiftSub {M : FinSystem.{0} (Fpbar p)} {c : ℕ} (w : Zero3 M j c) (s : ℕ) (η : ℝ) where
  N : FinSystem.{0} (Fpbar p)
  a : ImpMonImp N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  length : ∀ S, dimOf S ≤ dimOf (lift S) ∧ dimOf (lift S) ≤ (1 + η) * dimOf S
  field17 : ∀ S, w.G.Pred3 S → a.G.Pred3 (lift S)
  le_lift : ∀ d, a.G.aux36 {d} ≤ lift (w.G.aux36 {h | ∀ β, h β * p ^ j β ≤ d β + s ∧ d β ≤ h β * p ^ j β + s})
  lift_le : ∀ H, lift (w.G.aux36 H) ≤ a.G.aux36 {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β + s ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.aux36 {d}).mapEnd (fn219 a.T ε) ≤ lift ((w.G.aux36 {h | ∀ β, h β * p ^ j β ≤ d β + s}).mapEnd (w.U ε).1)

structure LiftSubUnit (X : Struct20 p Ω j κ) (P : Struct39) (η : ℝ) {N : FinSystem.{0} (Fpbar p)} (G : Eq6 N (B → ℕ))
    (τ : (B → ℕ) → B → ℝ) (r : ℝ) where
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.fn272 P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  liftEqLift2 : ∀ S, lift (S ⊓ X.M P ⊔ X.fn272 P) = lift S
  length : ∀ S, dimOf (lift S) - (dimOf (S ⊓ X.M P) - dimOf (S ⊓ X.fn272 P)) ∈ Set.Icc 0 η
  field17 : ∀ S, X.C.Pred37 S → G.Pred3 (lift S)
  top : ∀ d, G.π d ≠ 0 → ∀ β, τ d β ≤ P.R + P.Δ + r
  le_lift : ∀ d, G.aux36 {d} ≤ lift (X.C.cell (P.interAbsZero ∩ {ω | ∀ β, |P.y ω β - τ d β| ≤ r}))
  lift_le : ∀ E, MeasurableSet E → lift (X.C.cell E) ≤ G.aux36 {d | ∃ ω ∈ E ∩ P.interAbsZero, ∀ β, |P.y ω β - τ d β| ≤ r}

structure FinSystemZeroFpbarLiftSubRelDim (X : Struct20 p Ω j κ) (P : Struct39) (D : ℕ) (η : ℝ) where
  N : FinSystem.{0} (Fpbar p)
  a : ImpMonImp N j
  L : LiftSubUnit X P η a.G (JetTheory.TransferProp.relDim p j D) 2
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - JetTheory.TransferProp.relDim p j D d β) →
    (a.G.aux36 {d}).mapEnd (fn219 a.T (intPt p (Fpbar p) z)) ≤ L.lift (X.Y z (fn126 T) 0 c)
end Blocks

section Struct16
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
def divPowOne (p : ℕ) (t : VarT dep → ℕ) (β : VarT dep) : ℝ := t β / (p : ℝ) ^ β.1.2
def sumOneMul (p : ℕ) (ω : ι → ℝ) (t : VarT dep → ℕ) : ℝ := ∑ β, ω β.1.1 * divPowOne p t β

structure FinSystemZeroFpbarVarTDep (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) where
  N : FinSystem.{0} (Fpbar p)
  G : Eq6 N (VarT dep → ℕ)
  ϱ : Alg (Fpbar p) dep →ₐ[Fpbar p] N.toLatticeSystem.carrierEqAbsExistsMemMul_mem'
  ν : VarT dep → N.toLatticeSystem.carrierEqAbsExistsMemMul_mem'
  r : VarT dep → Mon dep →₀ N.toLatticeSystem.carrierEqAbsExistsMemMul_mem'
  generator : ∀ β, ϱ (MvPolynomial.X β) = ν β + (r β).sum fun _ f => f
  eq71 : ∀ β t, ν β * G.π t = G.π (t + Pi.single β 1) * ν β
  mulEqAdd : ∀ β s t, r β s * G.π t = G.π (t + s) * r β s
  memSupport : ∀ β, ∀ s ∈ (r β).support,
    (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ weightEqGt p 1 s = 1 / (p : ℝ) ^ β.1.2
  commute : ∀ β β' s s', Commute (ν β) (ν β') ∧ Commute (ν β) (r β' s') ∧ Commute (r β s) (r β' s')

namespace FinSystemZeroFpbarVarTDep
variable (Z : FinSystemZeroFpbarVarTDep p dep)
def box (a a' : ℝ) : Z.N.Sub Unit := Z.G.aux36 {t | ∀ β, a ≤ divPowOne p t β ∧ divPowOne p t β < a'}
def kernel (h : ℕ) : Z.N.Sub Unit :=
  Sub.oneComapCompLeft ((Finset.univ : Finset (VarT dep)).toList.map fun β => Z.ν β ^ (p ^ β.1.2 * h)).prod ⊥
structure Struct54 (h : ℕ) where
  π : Mon dep →₀ Z.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem'
  degree : ∀ a t, π a * Z.G.π t ≠ 0 → ∀ l, weightEqGt p (indWt {l}) a = ∑ β ∈ fn216 dep {l}, divPowOne p t β
  linear : ∀ β a, weightEqGt p 1 a ≤ h →
    π a * Z.ϱ (MvPolynomial.X β) = if a β = 0 then 0 else π (a - Finsupp.single β 1)
  short : ∀ (H : Set (VarT dep → ℕ)) (S : Z.N.Sub Unit), (∀ t ∈ H, ∀ β, divPowOne p t β ≤ h) → S ≤ Z.G.aux36 H →
    (∀ t ∈ H, S.mapEnd (π (Finsupp.equivFunOnFinite.symm t)) = ⊥) → dimOf S ≤ dimOf (Z.G.aux36 H ⊓ Z.kernel h)
end FinSystemZeroFpbarVarTDep

variable {Ω : FinSystem.{0} (Fpbar p)} {κ : ℝ}
structure Dep (X : Struct20 p Ω (one11 dep) κ) (P : Struct39) (η : ℝ) (e : (ι → ℤ) → Alg (Fpbar p) dep)
    extends FinSystemZeroFpbarVarTDep p dep where
  L : LiftSubUnit X P η G (divPowOne p) 3
  point : ∀ (z : ι → ℤ) (T : Finset (VarT dep)) t (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 6 - divPowOne p t β) →
    (G.aux36 {t}).mapEnd (ϱ (e z)) ≤ L.lift (X.Y (fun β => z β.1.1) (fn126 T) 0 c)
  last : ∀ β, ∃ f : Polynomial (Fpbar p), f.coeff 0 = 1 ∧ ∀ t (c : ℝ), c ≤ P.A + P.Δ - 6 - divPowOne p t β →
    (G.aux36 {t}).mapEnd (Polynomial.aeval (ν β ^ p ^ β.1.2) f) ≤ L.lift (X.Y (Pi.single β (p ^ β.1.2)) (Pi.single β 1) 0 c)

def fn158 (X : Struct20 p Ω (one11 dep) κ) (P : Struct39) : Constraint ι (ι → ℤ) → Ω.Sub Unit
  | .t z T θ => X.M P ⊓ X.Y (fun β => z β.1.1) (fn126 (fn216 dep T)) 0 ((fn216 dep T).card * P.A - θ * P.N) ⊔ X.Alg P
  | .c ω γ => X.M P ⊓ X.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ X.Alg P
def Dep.eqEq22 {X : Struct20 p Ω (one11 dep) κ} {P : Struct39} {η : ℝ} {e : (ι → ℤ) → Alg (Fpbar p) dep}
    (Z : Dep X P η e) : Constraint ι (ι → ℤ) → Z.N.Sub Unit
  | .t z T θ => (Z.G.aux36 {t | ∑ β ∈ fn216 dep T, (divPowOne p t β - P.Δ + 6) ≤ θ * P.N}).mapEnd (Z.ϱ (e z)) ⊔
      Z.L.lift (X.Alg P)
  | .c ω γ => Z.L.lift (fn158 X P (.c ω γ))
def Pred6 : Constraint ι (ι → ℤ) → Prop
  | .t _ T _ => T.Nonempty
  | .c ω _ => ∀ l, ω l ≤ 1
def fn51 (e : ℝ) : Constraint ι (ι → ℤ) → Constraint ι (ι → ℤ)
  | .t z T θ => .t z T (θ + e)
  | .c ω γ => .c ω (γ - e)
def absAtomEqGtVanishAt (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N N' : ℝ) :
    Term (Constraint ι (ι → ℤ)) → Submodule (Fpbar p) (Alg (Fpbar p) dep)
  | .atom (.t z T θ) => vanishAt dep (Fpbar p) (intPt p (Fpbar p) z) (indWt T) (θ * N) ⊓ wtLT p dep (Fpbar p) 1 N'
  | .atom (.c ω γ) => wtLT p dep (Fpbar p) (fun l => (ω l : ℝ)) (γ * N) ⊓ wtLT p dep (Fpbar p) 1 N'
  | .sup x y => absAtomEqGtVanishAt p dep N N' x ⊓ absAtomEqGtVanishAt p dep N N' y
  | .inf x y => absAtomEqGtVanishAt p dep N N' x ⊔ absAtomEqGtVanishAt p dep N N' y
end Struct16

def fn110 (b n : ℕ) (a e σ : ℝ) : Struct39 :=
  ⟨n * a * σ, e / (2 * b) / (n * a) * σ, e / (2 * b) * (e / (2 * b) / (n * a) * σ), σ ^ 2, e / (2 * b), 1, (a - 1) * σ⟩
def prodVarTExp {ι : Type} [Fintype ι] (dep : ι → ℕ) (n : ℕ) (a e : ℝ) : ℝ :=
  (∏ β : VarT dep, Real.exp (-(n * a) ^ 2 / (2 * (β.1.2 + 1))) *
    ((e / (2 * Fintype.card (VarT dep))) ^ 2 / (n * a)) ^ 2 / (8 * (β.1.2 + 1))) / 2

structure Struct23 (b n : ℕ) (a e σ : ℝ) : Prop where
  blocks : 1 ≤ b
  order : 1 ≤ n
  field32 : 0 < e ∧ e ≤ 1 / 4
  tail : 3 ≤ a ∧ 6 * (b : ℝ) ≤ Real.exp ((a - 1) ^ 2 / 4)
  field167 : 320 * (b : ℝ) ^ 3 * n * a / e ^ 2 ≤ σ

structure DepthZeroLt (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (a e σ : ℝ) where
  depth : ∀ l, 0 < dep l ∧ dep l ≤ n
  sizes : Struct23 (Fintype.card (VarT dep)) n a e σ
  prime : σ ^ 3 ≤ p
  Ω : FinSystem.{0} (Fpbar p)
  X : ImpSubUnit p Ω (one11 dep) (σ ^ 2)
  E : (ι → ℤ) → Alg (Fpbar p) dep
  dist : ∃ π, SurjLeImp p dep (Fpbar p) π E
  Z : Dep X.toStruct20 (fn110 (Fintype.card (VarT dep)) n a e σ) (1 / (4 * σ)) E

def FactPrimeFintype5 (Q : ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (a e σ : ℝ), DepthZeroLt p dep n a e σ → ℝ → Struct39 → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ)
    (S : DepthZeroLt p dep n a e σ), Q p ι dep n a e σ S (Fintype.card (VarT dep)) (fn110 (Fintype.card (VarT dep)) n a e σ)

end Arithmetic2.Assembly
