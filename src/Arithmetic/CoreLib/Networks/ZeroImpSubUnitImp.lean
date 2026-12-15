module

public import Arithmetic.CoreLib.ConvexityImports

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks

structure FintypeImpMatrix (C R : Type) [Preorder C] [Preorder R] where
  N : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → R) → (ι → C) → Matrix κ ι ℚ → ℝ≥0
  zero : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C), N b a 0 = 0
  col : ∀ {ι ι' κ} [Fintype ι] [Fintype ι'] [Fintype κ] (b : κ → R) (a : ι → C) (a' : ι' → C)
    (t : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ), (∀ i i', q i i' ≠ 0 → a' i' ≤ a i) → N b a' (t * q) ≤ N b a t
  row : ∀ {ι κ κ'} [Fintype ι] [Fintype κ] [Fintype κ'] (b : κ → R) (b' : κ' → R) (a : ι → C)
    (t : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ), (∀ k' k, p k' k ≠ 0 → b k ≤ b' k') → N b' a (p * t) ≤ N b a t
  block : ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (b : κ → R) (b' : κ' → R)
    (a : ι → C) (a' : ι' → C) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ),
    N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 0 t') = N b a t + N b' a' t' ∧
    N b a t + N b' a' t' ≤ N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t w 0 t')

@[ext] structure Tag (C : Type) where
  c : C
  h : ℝ

instance (C : Type) : Preorder (Tag C) where
  le a b := a.c = b.c ∧ a.h ≤ b.h
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

def Tag.up {C : Type} (c : ℝ) (a : Tag C) : Tag C := ⟨a.c, a.h + c⟩
def Tag.sub6 {C : Type} (a : Tag C) : Tag C := ⟨a.c, -a.h⟩
def Tag.map {C C' : Type} (f : C → C') (a : Tag C) : Tag C' := ⟨f a.c, a.h⟩
def Tag.mul {C C' : Type} (a : Tag C) (a' : Tag C') : Tag (C × C') := ⟨(a.c, a'.c), a.h + a'.h⟩

abbrev FintypeImpTagNamespace (C R : Type) : Type 1 := FintypeImpMatrix (Tag C) (Tag R)

namespace FintypeImpMatrix
variable {C R C' R' : Type}

def pull [Preorder C] [Preorder R] [Preorder C'] [Preorder R'] (r : FintypeImpMatrix C R) (f : C' →o C) (g : R' →o R) :
    FintypeImpMatrix C' R' where
  N b a := r.N (g ∘ b) (f ∘ a)
  zero _ _ := r.zero _ _
  col _ _ _ t q h := r.col _ _ _ t q fun i i' e => f.mono (h i i' e)
  row _ _ _ t p h := r.row _ _ _ t p fun k k' e => g.mono (h k k' e)
  block b b' a a' t t' w := by
    rw [Sum.comp_elim, Sum.comp_elim]; exact r.block _ _ _ _ t t' w

def one_one [Preorder C] [Preorder R] (r : FintypeImpMatrix C R) (b : R) (a : C) : ℝ :=
  r.N (fun _ : Unit => b) (fun _ : Unit => a) 1

def fn47 [Preorder C] [Preorder R] (r : FintypeImpMatrix C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) :
    ℝ := r.N b a fun _ _ => 1

private theorem elim_fromBlocks_zero_le [Preorder C] [Preorder R] (r : FintypeImpMatrix C R) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ'] (b : κ → R) (b' : κ' → R) (a : ι → C) (a' : ι' → C) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ' ι ℚ) :
    r.N (Sum.elim b' b) (Sum.elim a' a) (Matrix.fromBlocks t' w 0 t) ≤
      r.N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 w t') := by
  classical
  have e : Matrix.fromBlocks t' w 0 t =
      (Matrix.fromBlocks 0 1 1 0 : Matrix (κ' ⊕ κ) (κ ⊕ κ') ℚ) *
        (Matrix.fromBlocks t 0 w t' * (Matrix.fromBlocks 0 1 1 0 : Matrix (ι ⊕ ι') (ι' ⊕ ι) ℚ)) := by
    simp [Matrix.fromBlocks_multiply]
  rw [e]
  refine (r.row (Sum.elim b b') _ _ _ _ ?_).trans (r.col _ _ _ _ _ ?_)
  · rintro (k | k) (k' | k') h <;> simp_all [Matrix.one_apply]
  · rintro (k | k) (k' | k') h <;> simp_all [Matrix.one_apply]

private theorem sub_le_sub2 {a b : Tag C} (h : a ≤ b) : b.sub6 ≤ a.sub6 := ⟨h.1.symm, _root_.neg_le_neg h.2⟩

theorem eq_sub_comp_sub (r : FintypeImpTagNamespace C R) : ∃ r' : FintypeImpTagNamespace R C, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag C)
    (a : ι → Tag R) (m : Matrix κ ι ℚ), r'.N b a m = r.N (Tag.sub6 ∘ a) (Tag.sub6 ∘ b) m.transpose := by
  refine ⟨{ N b a m := r.N (Tag.sub6 ∘ a) (Tag.sub6 ∘ b) m.transpose
            zero _ _ := r.zero _ _
            col b a a' t q h := ?_
            row b b' a t p h := ?_
            block b b' a a' t t' w := ?_ }, fun _ _ _ => rfl⟩
  · rw [Matrix.transpose_mul]
    exact r.row _ _ _ _ _ fun i' i e => sub_le_sub2 (h i i' e)
  · rw [Matrix.transpose_mul]
    exact r.col _ _ _ _ _ fun k k' e => sub_le_sub2 (h k' k e)
  · simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Sum.comp_elim]
    refine ⟨(r.block _ _ _ _ _ _ 0).1, ?_⟩
    rw [add_comm]
    exact (r.block _ _ _ _ _ _ w.transpose).2.trans (r.elim_fromBlocks_zero_le _ _ _ _ _ _ _)

def aux27 (r : FintypeImpTagNamespace C R) : FintypeImpTagNamespace R C := r.eq_sub_comp_sub.choose

theorem eq_sub_comp_sub_comp_transpose (r : FintypeImpTagNamespace C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag C) (a : ι → Tag R)
    (m : Matrix κ ι ℚ) : r.aux27.N b a m = r.N (Tag.sub6 ∘ a) (Tag.sub6 ∘ b) m.transpose :=
  r.eq_sub_comp_sub.choose_spec b a m

structure Struct55 (r : FintypeImpTagNamespace C R) : Prop where
  col : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (c : ℝ),
    (r.N b (Tag.up c ∘ a) m : ℝ) = Real.exp c * r.N b a m
  row : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (c : ℝ),
    (r.N (Tag.up c ∘ b) a m : ℝ) = Real.exp (-c) * r.N b a m

def FintypeImpTag3 (r : FintypeImpTagNamespace C R) (u u₀ : C) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ (Option ι) ℚ) (h : ℝ),
    r.N b (fun o => o.elim ⟨u, h⟩ a) m ≤ r.N b (fun o => o.elim ⟨u₀, h⟩ a) m

def FintypeImpTag4 (r : FintypeImpTagNamespace C R) (τ t₀ : R) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix (Option κ) ι ℚ) (h : ℝ),
    r.N (fun o => o.elim ⟨τ, h⟩ b) a m ≤ r.N (fun o => o.elim ⟨t₀, h⟩ b) a m

end FintypeImpMatrix

section Sec16
variable {M : LatticeSystem.{0} ℚ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
def fn86 (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : M.Sub μ := univ.sup fun i => LatticeSystem.Sub.along (fun m => q m i) (U i)
def eqGt15 (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : M.Sub μ := univ.inf fun k => (K k).pullback fun _ m => p k m
end Sec16

structure ZeroImpSubUnitImp {C R : Type} [Preorder C] [Preorder R] (r : FintypeImpMatrix C R) where
  M : LatticeSystemStrictFintypeSubRel.{0} ℚ
  U : C → M.toLatticeSystem.Sub Unit
  K : R → M.toLatticeSystem.Sub Unit
  monotone10 : Monotone U
  monotone4 : Monotone K
  rel_eq : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
    (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), M.rel (fn86 q (U ∘ a)) (eqGt15 p (K ∘ b)) = r.N b a (p * q)

namespace ZeroImpSubUnitImp
variable {C R C' R' : Type} [Preorder C] [Preorder R] [Preorder C'] [Preorder R'] {r r' : FintypeImpMatrix C R}

abbrev Sub (ρ : ZeroImpSubUnitImp r) (ι : Type) := ρ.M.toLatticeSystem.Sub ι

def pull (ρ : ZeroImpSubUnitImp r) (f : C' →o C) (g : R' →o R) : ZeroImpSubUnitImp (r.pull f g) where
  M := ρ.M
  U := ρ.U ∘ f
  K := ρ.K ∘ g
  monotone10 := ρ.monotone10.comp f.mono
  monotone4 := ρ.monotone4.comp g.mono
  rel_eq a b p q := ρ.rel_eq (f ∘ a) (g ∘ b) p q

def low (ρ : ZeroImpSubUnitImp r) {κ : Type} [Fintype κ] (b : κ → R) : ρ.Sub Unit := univ.inf (ρ.K ∘ b)
def high (ρ : ZeroImpSubUnitImp r) {ι : Type} [Fintype ι] (a : ι → C) : ρ.Sub Unit := univ.sup (ρ.U ∘ a)

inductive Struct58 (ρ : ZeroImpSubUnitImp r) (ρ' : ZeroImpSubUnitImp r') {arg48 : Type} [Fintype arg48] (b₀ : arg48 → R) :
    ∀ (ι : Type) [Fintype ι], ρ.Sub ι → ρ'.Sub ι → Prop
  | basic {ι κ ν μ : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ] (a : ι → C) (b : κ → R)
      (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) (m : Matrix μ ν ℚ) :
      Struct58 ρ ρ' b₀ μ ((fn86 q (ρ.U ∘ a) ⊓ eqGt15 p (ρ.K ∘ b)).map m ⊔ (ρ.low b₀).pow μ)
        ((fn86 q (ρ'.U ∘ a) ⊓ eqGt15 p (ρ'.K ∘ b)).map m ⊔ (ρ'.low b₀).pow μ)
  | sup {ι : Type} [Fintype ι] {A B A' B'} : Struct58 ρ ρ' b₀ ι A A' → Struct58 ρ ρ' b₀ ι B B' →
      Struct58 ρ ρ' b₀ ι (A ⊔ B) (A' ⊔ B')
  | inf {ι : Type} [Fintype ι] {A B A' B'} : Struct58 ρ ρ' b₀ ι A A' → Struct58 ρ ρ' b₀ ι B B' →
      Struct58 ρ ρ' b₀ ι (A ⊓ B) (A' ⊓ B')
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) {A A'} : Struct58 ρ ρ' b₀ ι A A' →
      Struct58 ρ ρ' b₀ κ (A.map t ⊔ (ρ.low b₀).pow κ) (A'.map t ⊔ (ρ'.low b₀).pow κ)
  | comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) {A A' B B'} : Struct58 ρ ρ' b₀ ι A A' →
      Struct58 ρ ρ' b₀ κ B B' → Struct58 ρ ρ' b₀ ι (A ⊓ B.pullback t) (A' ⊓ B'.pullback t)
  | lim {ι : Type} [Fintype ι] {A : ℕ → ρ.Sub ι} {A' : ℕ → ρ'.Sub ι} {B B'} : (∀ n, Struct58 ρ ρ' b₀ ι (A n) (A' n)) →
      Tendsto (fun n => ρ.M.rel (A n) B + ρ.M.rel B (A n)) atTop (𝓝 0) →
      Tendsto (fun n => ρ'.M.rel (A' n) B' + ρ'.M.rel B' (A' n)) atTop (𝓝 0) → Struct58 ρ ρ' b₀ ι B B'

open Classical in
def zero3 {C R : Type} {r : FintypeImpTagNamespace C R} (ρ : ZeroImpSubUnitImp r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) : ρ.Sub Unit :=
  if h : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G then h.choose else ⊤

end ZeroImpSubUnitImp
end CoreLib.Networks
