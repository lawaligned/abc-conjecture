module

public import Arithmetic.CoreLib.JetTheory.Fpbar
public import Arithmetic.CoreLib.JetTheory.WeightEqGt
import Arithmetic.CoreLib.JetTheory.WeightEqMapDomainOneOneEq

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp
open FinSystem LatticeSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

abbrev one11 : Jet.VarT dep → ℕ := fun β => β.1.2
variable {dep}
def fn216 (dep : ι → ℕ) (T : Finset ι) : Finset (Jet.VarT dep) := Finset.univ.filter fun β => β.1.1 ∈ T
def One3 (p : ℕ) (dep : ι → ℕ) (N : ℝ) : Type := {a : Jet.Mon dep // Jet.weightEqGt p 1 a < N}
theorem finite_one_dep (p : ℕ) [Fact p.Prime] (N : ℝ) : Finite (One3 p dep N) :=
  ((Jet.imp_abs_weight_le_finite (w := fun β : Jet.VarT dep => (1 : ι → ℝ) β.1.1 / (p : ℝ) ^ β.1.2)
    (fun _ => div_pos one_pos (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)) N).subset
    fun a (ha : Jet.weightEqGt p 1 a < N) => ha.le).to_subtype
instance (p : ℕ) [Fact p.Prime] (N : ℝ) : Fintype (One3 p dep N) := @Fintype.ofFinite _ (finite_one_dep p N)

structure AlgFpbarDep (p : ℕ) [Fact p.Prime] {A : Type} [Ring A] [Algebra (Fpbar p) A] (T : Jet.Mon (Jet.oneAddOne dep) →₀ A) (D : ℕ)
    (N : ℝ) where
  π : ∀ N : ℝ, Jet.Alg (Fpbar p) dep →ₗ[Fpbar p] Jet.TruncDual p dep (Fpbar p) N
  e : (ι → ℤ) → Jet.Alg (Fpbar p) dep
  ϱ : Jet.Alg (Fpbar p) dep →ₐ[Fpbar p] A
  μ : Jet.Alg (Fpbar p) dep →ₐ[Fpbar p] A
  dist : Jet.SurjLeImp p dep (Fpbar p) π e
  lift : Jet.Lift p (Fpbar p) D T e ϱ fun β => μ (MvPolynomial.X β)
  bas : Module.Basis (One3 p dep N) (Fpbar p) (Jet.TruncDual p dep (Fpbar p) N)
  basEqMonomial : ∀ a, bas a = π N (MvPolynomial.monomial a.1 1)

structure Struct47 (dep : ι → ℕ) where
  p : ℕ
  [hp : Fact p.Prime]
  Ω : FinSystem.{0} (Fpbar p)
  κ : ℝ
  X : Struct20 p Ω (one11 dep) κ
  P : Struct39
  ok : P.IsValid (one11 dep) κ
  field71 : ℕ
  m : Struct19 X P field71
  cut : P.R + P.Δ + 3 ≤ p
  h : AlgFpbarDep p (dep := dep) m.a.T field71 P.N
attribute [instance] Struct47.hp

namespace Struct47
variable (S : Struct47 dep)
def prodVarTDepPowOne : ℝ := ∏ β : Jet.VarT dep, (S.p : ℝ) ^ β.1.2
def defVarTDep : ℕ := ⌈S.P.N⌉₊
def def6 (t : Jet.VarT dep → ℕ) : Set (Jet.VarT dep → ℕ) := {d | ∀ β, d β / S.p ^ S.field71 = t β}
def fn237 (t : Jet.VarT dep → ℕ) : S.m.N.Sub Unit := S.m.a.G.aux36 (S.def6 t)
def Eq10 (s : Jet.VarT dep → ℕ) (f : S.m.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : Prop :=
  ∀ d, f * S.m.a.G.π d = S.m.a.G.π (d + S.p ^ S.field71 • s) * f
def powOneDef (β : Jet.VarT dep) : S.m.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem' := S.h.μ (MvPolynomial.X β) ^ S.p ^ β.1.2
def botEq : S.m.N.Sub Unit := Sub.oneComapCompLeft (S.h.μ (∏ β, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.defVarTDep))) ⊥
structure GeneralPosition (t : Jet.VarT dep → ℕ) (C : ℝ) : Prop where
  low : ∀ β, 2 * S.P.Δ ≤ t β / (S.p : ℝ) ^ β.1.2
  high : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ
  mass : |S.prodVarTDepPowOne * dimOf (S.fn237 t) - S.P.r| ≤ C * S.P.ε * S.P.r
  ker : S.prodVarTDepPowOne * dimOf (S.fn237 t ⊓ S.botEq) ≤ C * S.P.ε * S.P.r
def fn247 : Matrix Unit (One3 S.p dep S.P.N) S.m.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem' := fun _ a => S.h.ϱ (MvPolynomial.monomial a.1 1)
def powOneComapLift (t : Jet.VarT dep → ℕ) (Z : S.Ω.Sub Unit) : S.m.N.Sub (One3 S.p dep S.P.N) :=
  (S.fn237 t).pow _ ⊓ Sub.oneComapEqGtDefCarrierEq S.fn247 (S.m.lift Z)
def defImp (t : Jet.VarT dep → ℕ) (b : Submodule (Fpbar S.p) (Jet.TruncDual S.p dep (Fpbar S.p) S.P.N)) : S.m.N.Sub (One3 S.p dep S.P.N) :=
  fn169 (b.map S.h.bas.equivFun.toLinearMap) (S.fn237 t)
def eqGtOneDepZero (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.Ω.Sub Unit :=
  S.X.M S.P ⊓ S.X.Y (fun β => z β.1.1) (fn126 (fn216 dep T)) 0 ((fn216 dep T).card * S.P.A - θ) ⊔ S.X.Alg S.P
def annihDepFpbarVanishAtDep (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : Submodule (Fpbar S.p) (Jet.TruncDual S.p dep (Fpbar S.p) S.P.N) :=
  Jet.annih S.p dep (Fpbar S.p) S.P.N (Jet.vanishAt dep (Fpbar S.p) (Jet.intPt S.p (Fpbar S.p) z) (Jet.indWt T) θ)
def zeroEqGtOneAlg (ω : ι → ℝ≥0) (γ : ℝ) : S.Ω.Sub Unit := S.X.M S.P ⊓ S.X.Y 0 0 (fun β => ω β.1.1) γ ⊔ S.X.Alg S.P
def annihDepFpbar (ω : ι → ℝ≥0) (γ : ℝ) : Submodule (Fpbar S.p) (Jet.TruncDual S.p dep (Fpbar S.p) S.P.N) :=
  Jet.annih S.p dep (Fpbar S.p) S.P.N (Jet.wtLT S.p dep (Fpbar S.p) (fun l => ω l) γ)
end Struct47

def ExistsZeroLeAndZero (dep : ι → ℕ) (Q : Struct47 dep → ℝ → Prop) : Prop :=
  ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ S : Struct47 dep, S.P.ε ≤ ε₀ → Q S C

end CoreLib.JetTheory.TransferProp
