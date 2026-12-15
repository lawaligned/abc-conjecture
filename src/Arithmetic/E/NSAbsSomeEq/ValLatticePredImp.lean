import Arithmetic.E.RatCriterion

noncomputable section
namespace Arithmetic2.E.NSAbsSomeEq
open CoreLib
open CoreLib.JetTheory (Term ZeroZero2)
open CoreLib.JetTheory.TransferProp (numAtoms)

variable (T : Arithmetic2.Problem)

def WittPt : Type := T.V × Bool
instance : Zero (WittPt T) := ⟨(T.o, false)⟩
abbrev Pred7 : Type := G.StructImpGeZero T.dep (WittPt T)
def Pred7.IsValid (m : ℕ) (a : Pred7 T) : Prop := (∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) ∧ (∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β) ∧
  |a.β| ≤ 2 * (m : ℝ) ^ 3 ∧ (a.y.2 = false → a.y.1 ∈ T.small)
def Pred7.Le4 (a : Pred7 T) : Prop := a.y = 0 ∧ a.s ≤ a.t
def Pred7.AbsSomeEq : Option T.V → Pred7 T → Prop
  | some z, a => a.y = (z, true) ∨ Pred7.Le4 T a
  | none, a => a.y.2 = false
def up (s : ZeroZero2) (b : Bool) (x : Term (Arithmetic2.Constraint T.ι T.V)) : Term (Pred7 T) :=
  x.aux35 fun a => G.ZeroZero2.S T.dep s (G.absEqGtAbsEq (fun v => ((v, b) : WittPt T)) a)

structure ValLatticePredImp (s : ZeroZero2) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ) : Type 1 where
  𝔏 : Type
  [rk : ValLattice 𝔏]
  val : Pred7 T → 𝔏
  Ψ : Option T.V → 𝔏 → ℝ
  io : 𝔏 → 𝔏 → ℝ
  field14 : Arithmetic2.Rule T.ι T.V → Arithmetic2.Factor T.ι T.V → 𝔏 → 𝔏 → ℝ
  termPredZero : ∀ x x' : Term (Pred7 T), 0 ≤ io (x.eval val) (x'.eval val)
  le27 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S', field14 r f S S' ≤ dp r.z f.ϖ * (f.g * s.N) * ModularVal.rel S S'
  s''2 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'', field14 r f S S'' ≤ field14 r f S S' + field14 r f S' S''
  field159 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : Term (Pred7 T)) S, field14 r f (x.eval val ⊔ x'.eval val) S ≤
    field14 r f (x.eval val) S + field14 r f (x'.eval val) S + io (x.eval val) (x'.eval val)
  field155 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : Term (Pred7 T)) S, field14 r f S (x.eval val ⊓ x'.eval val) ≤
    field14 r f S (x.eval val) + field14 r f S (x'.eval val) + io (x.eval val) (x'.eval val)
  top : ∀ v (x : Term (Pred7 T)), x.AllAtoms (Pred7.IsValid T m) → numAtoms x ≤ w → Ψ v (x.eval val) ≤ ε
  termPredEval : ∀ v (x x' : Term (Pred7 T)), Ψ v (x.eval val) + Ψ v (x'.eval val) + io (x.eval val) (x'.eval val) ≤
    Ψ v (x.eval val ⊔ x'.eval val) + Ψ v (x.eval val ⊓ x'.eval val) + ε
  isValidImpAbsSome : ∀ v a, Pred7.IsValid T m a → Pred7.AbsSomeEq T v a → -ε ≤ Ψ v (val a)
  con : ∀ r ∈ T.rules, ∀ f ∈ r.pl, field14 r f (val (G.ZeroZero2.imp2 T.dep s ((r.z, true) : WittPt T) {f.ϖ} r.θ))
    (val (G.ZeroZero2.imp2 T.dep s (0 : WittPt T) {f.ϖ} (f.g + r.θ))) ≤ ε
  memRulesTerm : ∀ r ∈ T.rules, ∀ x x' : Term (Pred7 T), x.AllAtoms (Pred7.IsValid T m) → x'.AllAtoms (Pred7.IsValid T m) → x.AllAtoms (Pred7.AbsSomeEq T (some r.z)) →
    x'.AllAtoms (Pred7.AbsSomeEq T none) → numAtoms x + numAtoms x' ≤ w →
    (∀ β, x.eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval val ⊔ x'.eval val) ⊓ val (G.ZeroZero2.zero3 T.dep s r.ω r.γ) ≤ x'.eval val →
    ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) * ModularVal.rel (x.eval val) (x'.eval val) ≤
      (r.pl.map fun f => field14 r f (x.eval val) (x'.eval val)).sum - Ψ (some r.z) (x.eval val) - Ψ none (x'.eval val) + ε
attribute [instance] ValLatticePredImp.rk

def ValLatticePredImp.MemAbsEval {s : ZeroZero2} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : ValLatticePredImp T s m dp w ε)
    (𝒲 : List (Term (Pred7 T))) {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : ModP.ModPSystem p} (ζ : NSAbsFinEq.Struct71 W T.n) (σ : ℝ) (E : G.bool T.dep → ModP.Omega → ZMod (p ^ T.n))
    (P1 : T.V → T.ι → ZMod (p ^ T.n)) : Prop :=
  ∀ x ∈ 𝒲, |ModularVal.val (x.eval L.val) -
    ModularVal.val ((x.map (G.StructImpGeZero.map fun v : WittPt T => P1 v.1)).eval (G.absEqStepMul ζ E σ))| ≤ numAtoms x * ε

variable {T}
structure LeLe (T : Arithmetic2.Problem) (s : ZeroZero2) (m : ℕ) : Prop where
  wf : T.WellFormed
  tau : ∀ l, T.τ l ≤ 1
  k : T.k ≤ m
  A : s.A ≤ m
  e : s.ε ≤ 1
  N : s.N ≤ 1
  oneLeMul : 1 ≤ m * s.N

variable (T)
def ValLatticePredImp.ev {s : ZeroZero2} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : ValLatticePredImp T s m dp w ε) (b : Bool)
    (x : Term (Arithmetic2.Constraint T.ι T.V)) : L.𝔏 :=
  (up T s b x).eval L.val

end Arithmetic2.E.NSAbsSomeEq
