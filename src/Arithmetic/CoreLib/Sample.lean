module

public import Mathlib

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators
set_option warn.classDefReducibility false

namespace CoreLib

class Alphabet (N : Type) where
  size : N → ℕ
  two_le : ∀ n, 2 ≤ size n

def BitIdx : Type := ℕ
instance : DecidableEq BitIdx := inferInstanceAs (DecidableEq ℕ)
instance : Alphabet BitIdx := ⟨fun _ => 2, fun _ => le_rfl⟩

def CoordIdx : Type := ℕ × ℕ
instance : DecidableEq CoordIdx := inferInstanceAs (DecidableEq (ℕ × ℕ))
instance : Alphabet CoordIdx := ⟨fun n => n.1 + 2, fun _ => Nat.le_add_left _ _⟩

variable (N : Type) [Alphabet N] [DecidableEq N]

abbrev Sample : Type := (n : N) → Fin (Alphabet.size n)

abbrev VarT : Type := Setoid (Sample N)

variable {N}

instance (n : N) : NeZero (Alphabet.size n) := ⟨by have := Alphabet.two_le n; omega⟩

def ofCoords (I : Finset N) : VarT N := Setoid.ker fun (ω : Sample N) (n : I) => ω n

def offPart (I : Finset N) : VarT N := Setoid.ker fun (ω : Sample N) (n : {n // n ∉ I}) => ω n

def VarT.Supported (Y : VarT N) (I : Finset N) : Prop := ofCoords I ≤ Y

def Renaming (g : Equiv.Perm (Sample N)) (I : Finset N) : Prop :=
  (∀ ω, (offPart I) (g ω) ω) ∧ ∀ ω ω', (ofCoords I) ω ω' → (ofCoords I) (g ω) (g ω')

def IsRenaming (g : Equiv.Perm (Sample N)) : Prop := ∃ I, Renaming g I

def VarT.move (g : Equiv.Perm (Sample N)) (Y : VarT N) : VarT N := Setoid.comap g.symm Y

def extend2 (I : Finset N) (a : (n : I) → Fin (Alphabet.size (n : N))) : Sample N :=
  fun n => if h : n ∈ I then a ⟨n, h⟩ else 0

open Classical in
noncomputable def entropy (I : Finset N) (Y : VarT N) : ℝ :=
  𝔼 a : (n : I) → Fin (Alphabet.size (n : N)),
    -Real.log (dens (univ.filter fun b : (n : I) → Fin (Alphabet.size (n : N)) =>
      Y (extend2 I a) (extend2 I b)) : ℝ)

abbrev VarPath (N : Type) [Alphabet N] : Type := ℝ → Setoid ((n : N) → Fin (Alphabet.size n))

namespace VarPath

def fn70 (x : VarPath N) (I : Finset N) (t : ℝ) : VarT N := x t ⊔ ofCoords I

structure Tame (x : VarPath N) (I : Finset N) : Prop where
  mono : Monotone x
  finite : (Set.range x).Finite
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t
  low : ∃ t, x t = ⊥
  high : ∃ t, x t = ⊤
  pos : ∀ t, 0 < t → VarT.Supported (x t) I
  neg : ∀ t, t ≤ 0 → x t = x.fn70 I t ⊓ offPart I

def IsTame (x : VarPath N) : Prop := ∃ I, x.Tame I
def PosPath (x : VarPath N) : Prop := x.IsTame ∧ ∀ t ≤ 0, x t = ⊥

noncomputable def F (Y : VarT N) : VarPath N := fun t => if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤
noncomputable def leSubOne (Y : VarT N) (I : Finset N) : VarPath N :=
  fun t => if t ≤ -1 then ⊥ else if t ≤ 0 then Y ⊓ offPart I else ⊤
noncomputable def trivObj : VarPath N := F ⊤
noncomputable def rescaleBy (ξ : ℝ) (x : VarPath N) : VarPath N := fun t => x (t / ξ)
noncomputable def add (x x' : VarPath N) : VarPath N :=
  fun t => if t ≤ 0 then x t ⊔ x' t else x t ⊓ x' t
def move (g : Equiv.Perm (Sample N)) (x : VarPath N) : VarPath N := fun t => VarT.move g (x t)
noncomputable def lift (ϱ : ℝ) (I : Finset N) (x : VarPath N) : VarPath N :=
  fun t => if t ≤ 0 then x.fn70 I (t - ϱ) ⊓ offPart I else x.fn70 I (t - ϱ)

def TameAndTame (I : Finset N) (x x' : VarPath N) : Prop :=
  x.Tame I ∧ x'.Tame I ∧ ∀ s t, x.fn70 I s ≤ x'.fn70 I t ∨ x'.fn70 I t ≤ x.fn70 I s

noncomputable def heightFn (x : VarPath N) (I : Finset N) (h : ℝ) : ℝ :=
  sSup {t | h ≤ entropy I (x.fn70 I t)}

noncomputable def innerOn (I : Finset N) (x x' : VarPath N) : ℝ :=
  ∫ h in (0 : ℝ)..entropy I (ofCoords I), x.heightFn I h * x'.heightFn I h

noncomputable def distOn (I : Finset N) (x x' : VarPath N) : ℝ :=
  √(∫ h in (0 : ℝ)..entropy I (ofCoords I), (x.heightFn I h - x'.heightFn I h) ^ 2)

end VarPath

structure ImpImp4 (N : Type) [Alphabet N] (ρ κ : Type) where
  v : Matrix ρ κ ℤ
  x : κ → VarPath N
  β : κ → ℝ

namespace ImpImp4
variable {ρ κ ρ' κ' : Type}

def AndAnd [DecidableEq ρ] (Q : VarPath N → Prop) (s : ImpImp4 N ρ κ) : Prop :=
  (∀ i, Q (s.x i)) ∧ ∀ j, ∃ i, ∀ j', s.v j' i = if j' = j then 1 else 0

def Supported (s : ImpImp4 N ρ κ) (I : Finset N) : Prop := ∀ i, (s.x i).Tame I

def fn246 (s : ImpImp4 N ρ κ) (u : Matrix ρ κ' ℤ) (s' : ImpImp4 N ρ' κ') : ImpImp4 N (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks s.v u 0 s'.v, Sum.elim s.x s'.x, Sum.elim s.β s'.β⟩

def aux16 (s : ImpImp4 N ρ κ) (s' : ImpImp4 N ρ' κ') : ImpImp4 N (ρ ⊕ ρ') (κ ⊕ κ') := s.fn246 0 s'

def fn264 [DecidableEq ρ] (x : ρ → VarPath N) (β : ρ → ℝ) : ImpImp4 N ρ ρ := ⟨1, x, β⟩

def eqGtDefDefRescaleImpImp (f : VarPath N → VarPath N) (s : ImpImp4 N ρ κ) : ImpImp4 N ρ κ := ⟨s.v, fun i => f (s.x i), s.β⟩

def defRescaleByImpImp (s : ImpImp4 N ρ κ) (β : κ → ℝ) : ImpImp4 N ρ κ := ⟨s.v, s.x, β⟩

noncomputable def rescaleBy (ξ : ℝ) (s : ImpImp4 N ρ κ) : ImpImp4 N ρ κ :=
  ⟨s.v, fun i => (s.x i).rescaleBy ξ, fun i => ξ * s.β i⟩

def eqEqEq2 [DecidableEq κ] (s : ImpImp4 N ρ κ) (i : κ) (q : ℤ) (c : ℝ) : ImpImp4 N ρ κ :=
  ⟨fun j i' => if i' = i then q * s.v j i' else s.v j i', s.x,
    fun i' => if i' = i then s.β i' + c else s.β i'⟩

def paired (x x' : VarPath N) (ϑ : ℝ) : ImpImp4 N Unit Bool :=
  ⟨fun _ _ => 1, fun b => if b then x' else x, fun b => if b then ϑ else 0⟩

end ImpImp4

abbrev ImpImpImpStructure (N : Type) [Alphabet N] : Type 1 := ∀ {ρ κ : Type}, ImpImp4 N ρ κ → ℝ

structure NonnegZeroLe2 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (sh : κ → ℝ)
    (w : Matrix ρ κ ℝ) : Prop where
  nonneg : ∀ j i, 0 ≤ w j i
  supp : ∀ j i, v j i = 0 → w j i = 0
  row : ∀ j, ∑ i, w j i = 1
  col : ∀ i, ∑ j, w j i = sh i

noncomputable def sumMulLog {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (w : Matrix ρ κ ℝ) : ℝ :=
  ∑ j, ∑ i, (w j i * Real.log |(v j i : ℝ)| + Real.negMulLog (w j i))

def AddSumMul {ρ κ : Type} [Fintype κ] (J : ImpImpImpStructure N) (s : ImpImp4 N ρ κ) (sh : κ → ℝ) : Prop :=
  ∀ β, J s + ∑ i, sh i * (β i - s.β i) ≤ J (s.defRescaleByImpImp β)

structure Struct52 (Q : VarPath N → Prop) (f : ImpImpImpStructure N) : Prop where
  add : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : ImpImp4 N ρ κ) (s' : ImpImp4 N ρ' κ'), s.AndAnd Q → s'.AndAnd Q →
    f (s.aux16 s') = f s + f s'
  diag : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → VarPath N) (β : ρ → ℝ), (∀ j, Q (x j)) →
    f (ImpImp4.fn264 x β) = ∑ j, β j
  mono : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : ImpImp4 N ρ κ) (s' : ImpImp4 N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ)
    (q : Matrix κ κ' ℤ), s.AndAnd Q → s'.AndAnd Q → p * p' = 1 → p' * p = 1 → s'.v = p * s.v * q →
    (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s
  fn103 : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : ImpImp4 N ρ κ) (u : Matrix ρ κ' ℤ) (s' : ImpImp4 N ρ' κ'), s.AndAnd Q → s'.AndAnd Q →
    (s.fn246 u s').AndAnd Q → f (s.aux16 s') ≤ f (s.fn246 u s')
  move : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 N ρ κ)
    (g : Equiv.Perm (Sample N)), s.AndAnd Q → IsRenaming g → f (s.eqGtDefDefRescaleImpImp (VarPath.move g)) = f s
  context : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 N ρ κ) (I I' : Finset N)
    (x' : VarPath N), s.AndAnd Q → s.Supported I → Q x' → x'.Tame I' → Disjoint I I' →
    f (s.eqGtDefDefRescaleImpImp fun x => x.add x') = f s
  raise : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 N ρ κ) (c : ℝ),
    s.AndAnd Q → f (s.defRescaleByImpImp fun i => s.β i + c) = f s + Fintype.card ρ * c

structure Struct16 (Q : VarPath N → Prop) (J : ImpImpImpStructure N) (Δ : ℕ → ImpImpImpStructure N) : Prop where
  field133 : ∀ ℓ, ℓ.Prime → Struct52 Q (Δ ℓ)
  prime : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    (s : ImpImp4 N ρ κ) (i : κ), s.AndAnd Q → (s.eqEqEq2 i ℓ 1).AndAnd Q → Δ ℓ (s.eqEqEq2 i ℓ 1) = Δ ℓ s
  le : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 N ρ κ),
    s.AndAnd Q → Δ ℓ s ≤ J s
  star : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 N ρ κ), s.AndAnd Q →
    ∀ (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∀ ε > 0, ∃ sh w, AddSumMul J s sh ∧ NonnegZeroLe2 s.v sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) ≤ sumMulLog s.v w + ε

noncomputable def integralMaxMul (d ϑ : ℝ) : ℝ :=
  ∫ z, max (d * z - ϑ) 0 ∂ProbabilityTheory.gaussianReal 0 1

structure StructUnitFintype (Q : VarPath N → Prop) (J : ImpImpImpStructure N) (Δ : ℕ → ImpImpImpStructure N) : Prop where
  field133 : Struct52 Q J
  struct4 : Struct16 Q J Δ
  unit : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (s : ImpImp4 N ρ κ)
    (i : κ) (q : ℤ), q ≠ 0 → s.AndAnd Q → (s.eqEqEq2 i q 0).AndAnd Q → J (s.eqEqEq2 i q 0) = J s
  scale : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 N ρ κ) (ξ : ℝ), 0 < ξ →
    s.AndAnd Q → J (s.rescaleBy ξ) = ξ * J s
  convex : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 N ρ κ), s.AndAnd Q →
    ConvexOn ℝ Set.univ fun β => J (s.defRescaleByImpImp β)
  pair : ∀ (I : Finset N) (x x' : VarPath N) (ϑ : ℝ), Q x → Q x' → VarPath.TameAndTame I x x' →
    J (ImpImp4.paired x x' ϑ) = ϑ + integralMaxMul (VarPath.distOn I x x') ϑ

noncomputable def gaussianRealZeroOne (p q r a b : ℝ) : ℝ :=
  ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).real
    {z | a ≤ p * z.1 ∧ b ≤ q * z.1 + r * z.2}

end CoreLib
