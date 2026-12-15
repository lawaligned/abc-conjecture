import Arithmetic.E.RatCriterion

noncomputable section

namespace ExplicitBounds2.NSNumAtomsFoldr
open CoreLib Arithmetic2
open CoreLib.JetTheory (Term ZeroZero2)
open CoreLib.JetTheory.TransferProp (numAtoms)

variable (T : Arithmetic2.Problem)

def BoolZeroEq : Type := T.V × Bool

instance : Zero (BoolZeroEq T) := ⟨(T.o, false)⟩

abbrev StructImpDepBoolZero : Type := G.StructImpGeZero T.dep (BoolZeroEq T)

def StructImpDepBoolZero.Pred6 (m : ℕ) (a : StructImpDepBoolZero T) : Prop :=
  (∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) ∧ (∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β) ∧
    |a.β| ≤ 2 * (m : ℝ) ^ 3 ∧ (a.y.2 = false → a.y.1 ∈ T.small)

def StructImpDepBoolZero.Le4 (a : StructImpDepBoolZero T) : Prop := a.y = 0 ∧ a.s ≤ a.t

def StructImpDepBoolZero.AbsSomeEqGtEq : Option T.V → StructImpDepBoolZero T → Prop
  | some z, a => a.y = (z, true) ∨ StructImpDepBoolZero.Le4 T a
  | none, a => a.y.2 = false

def eqGtDepAbsEqEq (s : ZeroZero2) (b : Bool) (x : Term (Arithmetic2.Constraint T.ι T.V)) : Term (StructImpDepBoolZero T) :=
  x.aux35 fun a => G.ZeroZero2.S T.dep s (G.absEqGtAbsEq (fun v => ((v, b) : BoolZeroEq T)) a)

structure Imp3 (s : ZeroZero2) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ) : Type 1 where
  carrier : Type
  [arg60 : ValLattice carrier]
  value : StructImpDepBoolZero T → carrier
  slope : Option T.V → carrier → ℝ
  field66 : carrier → carrier → ℝ
  field164 : Arithmetic2.Rule T.ι T.V → Arithmetic2.Factor T.ι T.V → carrier → carrier → ℝ
  termStructImpZero : ∀ x x' : Term (StructImpDepBoolZero T), 0 ≤ field66 (x.eval value) (x'.eval value)
  memRulesMem3 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S',
    field164 r f S S' ≤ dp r.z f.ϖ * (f.g * s.N) * ModularVal.rel S S'
  memRulesMem : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'',
    field164 r f S S'' ≤ field164 r f S S' + field164 r f S' S''
  memRulesMem4 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : Term (StructImpDepBoolZero T)) S,
    field164 r f (x.eval value ⊔ x'.eval value) S ≤
      field164 r f (x.eval value) S + field164 r f (x'.eval value) S +
        field66 (x.eval value) (x'.eval value)
  memRulesMemTermStructImp : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : Term (StructImpDepBoolZero T)) S,
    field164 r f S (x.eval value ⊓ x'.eval value) ≤
      field164 r f S (x.eval value) + field164 r f S (x'.eval value) +
        field66 (x.eval value) (x'.eval value)
  termStructImpAllAtoms : ∀ v (x : Term (StructImpDepBoolZero T)), x.AllAtoms (StructImpDepBoolZero.Pred6 T m) → numAtoms x ≤ w →
    slope v (x.eval value) ≤ ε
  termStructImp : ∀ v (x x' : Term (StructImpDepBoolZero T)),
    slope v (x.eval value) + slope v (x'.eval value) + field66 (x.eval value) (x'.eval value) ≤
      slope v (x.eval value ⊔ x'.eval value) + slope v (x.eval value ⊓ x'.eval value) + ε
  predImpAbsSome : ∀ v a, StructImpDepBoolZero.Pred6 T m a → StructImpDepBoolZero.AbsSomeEqGtEq T v a → -ε ≤ slope v (value a)
  memRulesMem2 : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
    field164 r f (value (G.ZeroZero2.imp2 T.dep s ((r.z, true) : BoolZeroEq T) {f.ϖ}
        r.θ))
      (value (G.ZeroZero2.imp2 T.dep s (0 : BoolZeroEq T) {f.ϖ} (f.g + r.θ))) ≤ ε
  liouville : ∀ r ∈ T.rules, ∀ x x' : Term (StructImpDepBoolZero T), x.AllAtoms (StructImpDepBoolZero.Pred6 T m) →
    x'.AllAtoms (StructImpDepBoolZero.Pred6 T m) → x.AllAtoms (StructImpDepBoolZero.AbsSomeEqGtEq T (some r.z)) →
    x'.AllAtoms (StructImpDepBoolZero.AbsSomeEqGtEq T none) → numAtoms x + numAtoms x' ≤ w →
    (∀ β, x.eval value ≤ value ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval value ⊔ x'.eval value) ⊓ value (G.ZeroZero2.zero3 T.dep s r.ω r.γ) ≤ x'.eval value
        →
    ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
        ModularVal.rel (x.eval value) (x'.eval value) ≤
      (r.pl.map fun f => field164 r f (x.eval value) (x'.eval value)).sum -
        slope (some r.z) (x.eval value) - slope none (x'.eval value) + ε

attribute [instance] Imp3.arg60

def Imp3.MemAbsEvalValueSub {s : ZeroZero2} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : Imp3 T s m dp w ε) (𝒲 : List (Term (StructImpDepBoolZero T))) {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : ModP.ModPSystem p} (ζ : NSAbsFinEq.Struct71 W T.n) (σ : ℝ)
    (E : G.bool T.dep → ModP.Omega → ZMod (p ^ T.n)) (P1 : T.V → T.ι → ZMod (p ^
        T.n)) : Prop :=
  ∀ x ∈ 𝒲, |ModularVal.val (x.eval L.value) -
    ModularVal.val ((x.map (G.StructImpGeZero.map fun v : BoolZeroEq T => P1 v.1)).eval (G.absEqStepMul ζ E σ))| ≤ numAtoms x * ε

def flatMapEqGt (s : ZeroZero2) : List (Term (StructImpDepBoolZero T)) := T.rules.flatMap fun r =>
  eqGtDepAbsEqEq T s true r.S :: (eqGtDepAbsEqEq T s true r.S ⊓ eqGtDepAbsEqEq T s false (r.K
      T.o)) ::
    r.pl.flatMap fun f =>
      [eqGtDepAbsEqEq T s true r.S ⊓ eqGtDepAbsEqEq T s false f.P,
        eqGtDepAbsEqEq T s true r.S ⊓ eqGtDepAbsEqEq T s true (.atom (.t r.z {f.ϖ}
            r.θ))]

def NeZeroImp2 (s : ZeroZero2) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → logPlus M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, Arithmetic2.E.ZeroEqZero T Q J q y e →
    ∃ L : Imp3 T s m (fun v l => logPlus (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : ModP.ModPSystem p)
        (ζ : NSAbsFinEq.Struct71 W T.n) (σ : ℝ) (E : G.bool T.dep → ModP.Omega → ZMod (p ^
            T.n)),
        ¬ (p : ℤ) ∣ q * M ∧ JetTheory.Struct18 ζ (σ ^ 2) ∧ ModP.IsUniform (fun ω α => E α ω) ∧
          (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, Arithmetic2.E.PowMulModEq q ((p : ℤ) ^ T.n) (y v) (e v) (y'
              v)) →
            L.MemAbsEvalValueSub T (flatMapEqGt T s) ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

structure WellFormedLeOne (T : Arithmetic2.Problem) (s : ZeroZero2) (m : ℕ) : Prop where
  wellFormed : T.WellFormed
  leOne2 : ∀ l, T.τ l ≤ 1
  le17 : T.k ≤ m
  le13 : s.A ≤ m
  one12 : s.ε ≤ 1
  le21 : s.N ≤ 1
  oneLeMul2 : 1 ≤ m * s.N

def Imp3.evalValueDef {s : ZeroZero2} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : Imp3 T s m dp w ε) (b : Bool) (x : Term (Arithmetic2.Constraint T.ι T.V)) : L.carrier :=
  (eqGtDepAbsEqEq T s b x).eval L.value

def ProblemZeroZeroWellFormed (F : ℕ → ℕ) : Prop := ∀ (T : Arithmetic2.Problem) (s : ZeroZero2) (m : ℕ), T.WellFormed →
  (∀ l, T.τ l ≤ 1) → T.k ≤ m → s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N →
  ∀ J : ℝ, F m ≤ J → NeZeroImp2 T s m (F m) J

def ProblemWellFormedImpLeImp : Prop := ∀ (T : Arithmetic2.Problem), T.WellFormed → ∀ k' : ℕ, T.k ≤ k' →
  ∀ r ∈ T.rules,
  r.S.AllAtoms (Constraint.IsValid k') ∧ (r.K T.o).AllAtoms (Constraint.IsValid k') ∧ numAtoms (r.K
      T.o) ≤ T.k ∧
  0 ≤ r.γ ∧ r.γ ≤ T.k ∧ r.pl.length ≤ T.k ∧
  ∀ f ∈ r.pl, 0 ≤ f.g ∧ f.g ≤ T.k ∧ f.P.AllAtoms (Constraint.IsValid k') ∧ numAtoms f.P ≤
      T.k ∧
    (Term.atom (Constraint.t r.z {f.ϖ} r.θ) : Term (Arithmetic2.Constraint T.ι T.V)).AllAtoms
        (Constraint.IsValid k')

def ProblemZeroZeroWellFormedImpBool : Prop := ∀ (T : Arithmetic2.Problem) (s : ZeroZero2) (m : ℕ), WellFormedLeOne T s m →
  ∀ (b : Bool) (x : Term (Arithmetic2.Constraint T.ι T.V)), numAtoms (eqGtDepAbsEqEq T s b x) ≤ 7 * m ^ 2 * numAtoms x

def ProblemWellFormedImp : Prop := ∀ (T : Arithmetic2.Problem), T.WellFormed → ∀ r ∈ T.rules,
  numAtoms (r.K T.o) = 1 + (r.pl.map fun f => numAtoms f.P + 1).sum ∧
  ∀ f ∈ r.pl, f.P.AllAtoms (fun a => a.IsValid T.k ∧ a.Within T.small) ∧
    (Constraint.t T.o {f.ϖ} (f.g + r.θ) : Arithmetic2.Constraint T.ι
        T.V).IsValid T.k

def ProblemZeroZeroWellFormedImpTerm : Prop := ∀ (T : Arithmetic2.Problem) (s : ZeroZero2) (m : ℕ), WellFormedLeOne T s m →
  ∀ x : Term (Arithmetic2.Constraint T.ι T.V), x.AllAtoms
      (fun a => a.IsValid T.k ∧ a.Within T.small) →
    (eqGtDepAbsEqEq T s false x).AllAtoms (fun a => StructImpDepBoolZero.Pred6 T m a ∧ StructImpDepBoolZero.AbsSomeEqGtEq T none a)

def ProblemZeroZeroWellFormedImpFinset : Prop := ∀ (T : Arithmetic2.Problem) (s : ZeroZero2) (m : ℕ), WellFormedLeOne T s m →
  ∀ (z : T.V) (U : Finset T.ι) (θ : ℝ), (Constraint.t z U θ : Arithmetic2.Constraint T.ι
      T.V).IsValid T.k →
    (eqGtDepAbsEqEq T s true (.atom (.t z U θ))).AllAtoms
      (fun a => StructImpDepBoolZero.Pred6 T m a ∧ StructImpDepBoolZero.AbsSomeEqGtEq T (some z) a)

def ProblemZeroZeroWellFormedImpMem : Prop := ∀ (T : Arithmetic2.Problem) (s : ZeroZero2) (m : ℕ), WellFormedLeOne T s m →
  (∀ x ∈ flatMapEqGt T s, x.AllAtoms (StructImpDepBoolZero.Pred6 T m) ∧ numAtoms x ≤ 35 * m ^ 3) ∧
  ((flatMapEqGt T s).map numAtoms).sum ≤ 35 * m ^ 3 ∧
  ∀ r ∈ T.rules, eqGtDepAbsEqEq T s true r.S ∈ flatMapEqGt T s ∧
    (eqGtDepAbsEqEq T s true r.S ⊓ eqGtDepAbsEqEq T s false (r.K T.o)) ∈ flatMapEqGt T s ∧
    ∀ f ∈ r.pl, (eqGtDepAbsEqEq T s true r.S ⊓ eqGtDepAbsEqEq T s false f.P) ∈ flatMapEqGt T s ∧
      (eqGtDepAbsEqEq T s true r.S ⊓ eqGtDepAbsEqEq T s true (.atom (.t r.z {f.ϖ}
          r.θ))) ∈ flatMapEqGt T s

def ImpProblemWellImp : Prop := ProblemZeroZeroWellFormedImpBool → ProblemZeroZeroWellFormedImpTerm → ProblemZeroZeroWellFormedImpFinset →
  ProblemWellFormedImp → ProblemWellFormedImpLeImp → ProblemZeroZeroWellFormedImpMem

end ExplicitBounds2.NSNumAtomsFoldr
