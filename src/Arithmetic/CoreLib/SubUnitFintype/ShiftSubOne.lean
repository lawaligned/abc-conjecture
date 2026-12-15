module

public import Arithmetic.CoreLib.Closed.AppOneTheoremOne

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

structure ImpMonotoneLe (T : Type) [Preorder T] where
  o : T
  sh : ℝ → T → T
  monotone2 : ∀ ϑ, Monotone (sh ϑ)
  add_add : ∀ ϑ x2 l, sh x2 (sh ϑ l) ≤ sh (ϑ + x2) l ∧ sh (ϑ + x2) l ≤ sh x2 (sh ϑ l)
  zero8 : ∀ l, sh 0 l ≤ l
  leLe : ∀ ϑ, 0 ≤ ϑ → ∀ l, l ≤ sh ϑ l
  r : ℝ → ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ], Matrix ρ κ ℤ → (κ → T) → ℝ
  eq_zero2 : ∀ φ {ρ κ} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) l, r φ v l = 0
  aux64 : ∀ φ φ', φ ≤ φ' → ∀ {ρ κ} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => sh (-φ) o) = r φ v l + Fintype.card ρ * (φ' - φ)
  aux58 : ∀ φ ϑ {ρ κ} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r (φ - ϑ) v (fun i => sh ϑ (l i)) = r φ v l
  aux62 : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (v' : Matrix ρ' κ' ℤ) l', r φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r φ v l + r φ v' l'
  aux60 : ∀ φ {ρ κ κ'} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) l (q : Matrix κ κ' ℤ) l',
    (∀ i i', q i i' ≠ 0 → l' i' ≤ l i) → r φ (v * q) l' ≤ r φ v l
  aux59 : ∀ φ {ρ ρ' κ} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) l,
    r φ (p * v) l ≤ r φ v l
  aux61 : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) l',
    r φ v l + r φ v' l' ≤ r φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')
  tendsto_eq_gt_unit_eq_gt : ∀ l, Tendsto (fun φ => r φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0)

def SubUnitFintype.shiftSubOne {R : Type} [CommRing R] (N : SubUnitFintype.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.toLatticeSystem.Sub ι :=
  (N.shift (-φ) ι ⟨_, N.mem_unit ι⟩).1
structure SubUnitFintype.Struct8 {R : Type} [CommRing R] (N : SubUnitFintype.{u} R) : Prop where
  chain : ∀ s, 0 ≤ s → ∀ ι [Fintype ι] (A : N.L ι), A ≤ N.shift s ι A
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ N.L ι,
    Tendsto (fun φ : ℝ => N.rel A (N.shiftSubOne (-φ) ι) + N.rel (N.shiftSubOne φ ι) A) atTop (𝓝 0)

structure SubUnitFintype.Eq2 {R : Type} [CommRing R] (N N' : SubUnitFintype.{u} R) where
  e : ∀ (ι : Type) [Fintype ι], N.L ι ≃o N'.L ι
  rel : ∀ ι [Fintype ι] (A B : N.L ι), N'.rel (e ι A).1 (e ι B).1 = N.rel A.1 B.1
  o : ∀ ι [Fintype ι], e ι ⟨_, N.mem_unit ι⟩ = ⟨_, N'.mem_unit ι⟩
  shift : ∀ s ι [Fintype ι] A, e ι (N.shift s ι A) = N'.shift s ι (e ι A)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (h : A.1.map t ∈ N.L κ), ExistsEq t →
    (e κ ⟨_, h⟩).1 = (e ι A).1.map t
  field52 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (B : N.L κ),
    (e ι ⟨_, N.field135 t A.1 A.2 B.1 B.2⟩).1 = (e ι A).1 ⊓ (e κ B).1.pullback t
  oplus : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : N.L ι) (B : N.L κ),
    (e (ι ⊕ κ) ⟨_, N.field127 A.1 A.2 B.1 B.2⟩).1 = (e ι A).1.oplus (e κ B).1

namespace ImpMonotoneLe
variable {T : Type} [Preorder T] (τ : ImpMonotoneLe T)

structure ZeroImpSub where
  N : LatticeSystemStrictFintypeSubRel.{0} ℤ
  U : T → N.toLatticeSystem.Sub Unit
  mono : Monotone U
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.rel (LatticeSystem.Sub.fn46 v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l)

structure SubUnitZeroStruct where
  N : SubUnitFintype.{0} ℤ
  struct2 : N.Struct8
  U : T → N.toLatticeSystem.Sub Unit
  mono : Monotone U
  eq72 : ∀ φ, U (τ.sh (-φ) τ.o) = N.shiftSubOne φ Unit
  gen : N.GeneralPosition fun p : T × ℝ => U p.1 ⊔ N.shiftSubOne p.2 Unit
  shift : ∀ ϑ φ l, (N.shift ϑ Unit ⟨_, gen.1 (l, φ)⟩).1 = U (τ.sh ϑ l) ⊔ N.shiftSubOne (φ - ϑ) Unit
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.fn269 (LatticeSystem.Sub.fn46 v (fun i => U (l i)) ⊔ N.shiftSubOne φ ρ) = τ.r φ v l - Fintype.card ρ * φ

structure Real where
  C : Closed2
  U : T → C.Sub Unit
  mem : ∀ l, U l ∈ C.C Unit
  mono : Monotone U
  eq72 : U τ.o = C.o
  eqPowerOfSub : ∀ ϑ l, U (τ.sh ϑ l) = C.powerOf (-ϑ) (U l)
  gen : C.toSubUnitFintype.GeneralPosition fun p : T × ℝ => C.window p.2 (U p.1)
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    C.toSubUnitFintype.fn269 (C.window φ (LatticeSystem.Sub.fn46 v fun i => U (l i))) = τ.r φ v l - Fintype.card ρ * φ

end ImpMonotoneLe

end CoreLib
