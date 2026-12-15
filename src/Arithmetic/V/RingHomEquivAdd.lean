module
public import Mathlib

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace NS287.V

section
variable (k F : Type) [Field k] [Field F] [Algebra k F]

class Struct69 : Prop where
  ex : ∃ t : F, Transcendental k t ∧ FiniteDimensional k⟮t⟯ F

def fn3 := {v : Valuation F ℤᵐ⁰ //
  Function.Surjective v ∧ ∀ a : k, a ≠ 0 → v (algebraMap k F a) = 1}

abbrev impVariableDef := fn3 k F →₀ ℤ

variable {k F}

def fn3.fn66 (P : fn3 k F) (f : F) : ℤ := -WithZero.log (P.1 f)

abbrev pointOf (P : fn3 k F) : impVariableDef k F := Finsupp.single P 1

open Classical in
def fn3.ev (P : fn3 k F) (f : F) : k :=
  if h : ∃ a : k, P.1 (f - algebraMap k F a) < 1 then h.choose else 0

def fn3.u (P : fn3 k F) : F := (P.2.1 (WithZero.exp (-1))).choose

variable (k) in
open Classical in
def varWt (f : F) : impVariableDef k F :=
  if h : (Function.support fun P : fn3 k F => P.fn66 f).Finite then
    Finsupp.ofSupportFinite _ h else 0

variable (k F) in
def spanRangeVarWt : Submodule ℤ (impVariableDef k F) := .span ℤ (Set.range (varWt k : F → impVariableDef k F))

def firstCoords (D : impVariableDef k F) : Submodule k (fn3 k F → F) where
  carrier := {α | ∀ P, P.1 (α P) ≤ WithZero.exp (D P)}
  add_mem' ha hb P := Valuation.map_add_le _ (ha P) (hb P)
  zero_mem' P := by simp
  smul_mem' c α ha P := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simpa [Algebra.smul_def, P.2.2 c hc] using ha P

def eqGtEq4 (D : impVariableDef k F) : Submodule k F := (firstCoords D).comap (LinearMap.pi fun _ => LinearMap.id)

def finrankVariableDef (D : impVariableDef k F) : ℕ := finrank k (eqGtEq4 D)

variable (k F) in
def Genus2 (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : impVariableDef k F, N ≤ D.degree → (finrankVariableDef D : ℤ) + g = D.degree + 1

variable (k F) in
open Classical in
def existsGenus2Zero : ℕ := if h : ∃ g, Genus2 k F g then h.choose else 0

structure ConstEqGt (ω : (fn3 k F → F) →ₗ[k] k) (W : impVariableDef k F) : Prop where
  const : ∀ f : F, ω (fun _ => f) = 0
  kill : ∀ D : impVariableDef k F, (∀ α ∈ firstCoords D, ω α = 0) ↔ D ≤ W

def FinrankVariableAddExistsGenus (W : impVariableDef k F) : Prop :=
  ∀ D : impVariableDef k F, (finrankVariableDef D : ℤ) + existsGenus2Zero k F = D.degree + 1 + finrankVariableDef (W - D)

def EqSubExt (d : Derivation k F F) (W : impVariableDef k F) : Prop := ∀ P : fn3 k F, W P = -P.fn66 (d P.u)

end

@[ext] structure RingHomEquivAdd (k F k' E : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field E]
    [Algebra k' E] where
  φ : F →+* E
  σ : k ≃+* k'
  comm : ∀ a, φ (algebraMap k F a) = algebraMap k' E (σ a)

section
variable {k F k' E k'' G : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field E] [Algebra k' E]
  [Field k''] [Field G] [Algebra k'' G]

def RingHomEquivAdd.comp (n : RingHomEquivAdd k' E k'' G) (m : RingHomEquivAdd k F k' E) : RingHomEquivAdd k F k'' G :=
  ⟨n.φ.comp m.φ, m.σ.trans n.σ, fun a => by simp [m.comm, n.comm]⟩

instance : Monoid (RingHomEquivAdd k F k F) where
  mul := RingHomEquivAdd.comp
  one := ⟨RingHom.id F, RingEquiv.refl k, fun _ => rfl⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

def RingHomEquivAdd.mulSum {E : Type} [Field E] [Algebra k E] (φ : F →ₐ[k] E) : RingHomEquivAdd k F k E :=
  ⟨φ, RingEquiv.refl k, φ.commutes⟩

def RingHomEquivAdd.wdeg (m : RingHomEquivAdd k F k' E) : ℕ := finrank m.φ.fieldRange E

def RingHomEquivAdd.Over (m : RingHomEquivAdd k F k' E) (Q : fn3 k' E) (P : fn3 k F) : Prop :=
  ∀ f, Q.1 (m.φ f) ≤ 1 ↔ P.1 f ≤ 1

def RingHomEquivAdd.eq52 [Nonempty (fn3 k F)] (m : RingHomEquivAdd k F k' E) (Q : fn3 k' E) : fn3 k F :=
  Classical.epsilon (m.Over Q)

def RingHomEquivAdd.e [Nonempty (fn3 k F)] (m : RingHomEquivAdd k F k' E) (Q : fn3 k' E) : ℤ := Q.fn66 (m.φ (m.eq52 Q).u)

def RingHomEquivAdd.Pred22 [Nonempty (fn3 k F)] (m : RingHomEquivAdd k F k' E) : Prop := ∀ Q, m.e Q = 1

def RingHomEquivAdd.push [Nonempty (fn3 k F)] (m : RingHomEquivAdd k F k' E) : impVariableDef k' E →ₗ[ℤ] impVariableDef k F :=
  Finsupp.lmapDomain ℤ ℤ m.eq52

def RingHomEquivAdd.pull [Nonempty (fn3 k F)] (m : RingHomEquivAdd k F k' E) : impVariableDef k F →ₗ[ℤ] impVariableDef k' E :=
  Finsupp.linearCombination ℤ fun P => ∑ᶠ (Q) (_ : m.eq52 Q = P), m.e Q • pointOf Q

def RingHomEquivAdd.coordIdx (m : RingHomEquivAdd k F k' E) (f : E) : F :=
  letI := m.φ.toAlgebra
  Algebra.norm F f

end

end NS287.V

end
