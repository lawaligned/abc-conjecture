module

public import Arithmetic.CoreLib.ConvexityImports
import Arithmetic.CoreLib.LatticeSystem.MapLeIffLe

@[expose] public section

open Matrix
noncomputable section
namespace CoreLib.NSFintypeImpMatrix
open LatticeSystem LatticeSystem.Sub
universe u

structure FintypeImpMatrix2 (R A ι : Type) : Type 1 where
  {ν μ : Type}
  [arg34 : Fintype ν]
  [arg20 : Fintype μ]
  a : ν → A
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] FintypeImpMatrix2.arg34 FintypeImpMatrix2.arg20

namespace FintypeImpMatrix2
variable {R : Type} [CommRing R] {A ι κ : Type} [Fintype ι] [Fintype κ] {M : LatticeSystem.{u} R}

def eval (d : FintypeImpMatrix2 R A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  ((Sub.piProd fun j => U (d.a j)).pullback (selMat R Prod.snd) ⊓ pullback d.k ⊥).map d.p

def ExistsEq (d : FintypeImpMatrix2 R A ι) : Prop := ∀ y z, ∃ x, actOn R d.k x = y ∧ actOn R d.p x = z

def gen (a : A) : FintypeImpMatrix2 R A Unit := ⟨fun _ : Unit => a, (0 : Matrix Empty Unit R), 1⟩
def bot_bot (ι : Type) : FintypeImpMatrix2 R A ι := ⟨(Empty.elim : Empty → A), (0 : Matrix Empty Empty R), 0⟩
open Classical in
def pow (a : A) (ι : Type) [Fintype ι] : FintypeImpMatrix2 R A ι := ⟨fun _ : ι => a, (0 : Matrix Empty ι R), 1⟩
def map (t : Matrix κ ι R) (d : FintypeImpMatrix2 R A ι) : FintypeImpMatrix2 R A κ := ⟨d.a, d.k, t * d.p⟩
def aux20 (d d' : FintypeImpMatrix2 R A ι) : FintypeImpMatrix2 R A ι := ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromCols d.p d'.p⟩
def oplus (d : FintypeImpMatrix2 R A ι) (d' : FintypeImpMatrix2 R A κ) : FintypeImpMatrix2 R A (ι ⊕ κ) :=
  ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromBlocks d.p 0 0 d'.p⟩
def fn60 (t : Matrix κ ι R) (d : FintypeImpMatrix2 R A ι) (d' : FintypeImpMatrix2 R A κ) : FintypeImpMatrix2 R A ι :=
  ⟨Sum.elim d.a d'.a, fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p)), fromCols d.p 0⟩

section Eval
variable (U : A → M.Sub Unit)

theorem mem_eval_one_iff {d : FintypeImpMatrix2 R A ι} {y} : y ∈ (d.eval U).1 ↔
    ∃ x, (∀ j, (fun _ => x j) ∈ (U (d.a j)).1) ∧ actOn M.W d.k x = 0 ∧ actOn M.W d.p x = y := by
  simp only [eval, mem_map_one_iff_exists_mem_one, mem_one_iff_mem_one_and_mem, mem_piProd_one_iff_eq_gt, mem_pullback_one_iff_actOn_mem_one, actOn_selMat_eq_comp, mem_bot_sub_one_iff_eq_zero, and_assoc]
  rfl

private theorem elim_eq_zero_iff_eq_zero_and {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  simp [funext_iff]

theorem gen_eval_eq (a : A) : (gen a).eval U = U a := Sub.ext fun y => by
  simp only [mem_eval_one_iff, gen, actOn_zero_eq_zero, actOn_one_matrix_eq2]
  exact ⟨fun ⟨x, hx, _, e⟩ => e ▸ hx (), fun hy => ⟨y, fun _ => hy, trivial, rfl⟩⟩

theorem botBot_eval_eq_bot : (bot_bot ι).eval U = ⊥ := map_zero_matrix_eq _

theorem pow_eval_eq_pow (a : A) : (pow a ι).eval U = (U a).pow ι := Sub.ext fun y => by
  simp only [mem_eval_one_iff, pow, actOn_zero_eq_zero, actOn_one_matrix_eq2, mem_one_iff_eq_gt_mem]
  exact ⟨fun ⟨x, hx, _, e⟩ => e ▸ hx, fun hy => ⟨y, hy, trivial, rfl⟩⟩

theorem map_eval_eq_eval_map (t : Matrix κ ι R) (d : FintypeImpMatrix2 R A ι) : (d.map t).eval U = (d.eval U).map t :=
  (Sub.map_eq_map_mul ..).symm

theorem eval_eq_eval3 (d d' : FintypeImpMatrix2 R A ι) : (d.aux20 d').eval U = d.eval U ⊔ d'.eval U := Sub.ext fun y => by
  simp only [mem_one_iff_exists_mem_one_exists, mem_eval_one_iff, aux20, actOn_fromBlocks_eq_elim_actOn_eq, actOn_fromCols_eq_actOn, actOn_zero_eq_zero, zero_add, add_zero, elim_eq_zero_iff_eq_zero_and]
  constructor
  · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨_, fun j => hx (.inl j), hk, rfl⟩, _, ⟨_, fun j => hx (.inr j), hk', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, rfl⟩

theorem oplus_eval_eq_eval (d : FintypeImpMatrix2 R A ι) (d' : FintypeImpMatrix2 R A κ) : (d.oplus d').eval U = (d.eval U).oplus (d'.eval U) :=
  Sub.ext fun y => by
    simp only [mem_oplus_one_iff_eq_gt_inl, mem_eval_one_iff, oplus, actOn_fromBlocks_eq_elim_actOn_eq, actOn_zero_eq_zero, zero_add, add_zero, elim_eq_zero_iff_eq_zero_and]
    constructor
    · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
      exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', rfl⟩
    · rintro ⟨⟨x, hx, hk, e⟩, x', hx', hk', e'⟩
      exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, funext (Sum.forall.2 ⟨congrFun e, congrFun e'⟩)⟩

theorem eval_eq_eval_pullback (t : Matrix κ ι R) (d : FintypeImpMatrix2 R A ι) (d' : FintypeImpMatrix2 R A κ) :
    (d.fn60 t d').eval U = d.eval U ⊓ (d'.eval U).pullback t := Sub.ext fun y => by
  simp only [mem_one_iff_mem_one_and_mem, mem_pullback_one_iff_actOn_mem_one, mem_eval_one_iff, fn60, actOn_fromRows_eq_elim, actOn_fromBlocks_eq_elim_actOn_eq, actOn_fromCols_eq_actOn, actOn_zero_eq_zero, actOn_sub_eq_sub_actOn,
    actOn_mul_eq_actOn2, zero_add, add_zero, elim_eq_zero_iff_eq_zero_and, add_neg_eq_zero]
  constructor
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', e.symm⟩
  · rintro ⟨⟨x, hx, hk, rfl⟩, x', hx', hk', e⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Eval

section ExistsEq
theorem gen_fintypeImp_unit_existsEq (a : A) : (gen a : FintypeImpMatrix2 R A Unit).ExistsEq := fun _ z => ⟨z, funext Empty.rec, actOn_one_matrix_eq2 z⟩

omit [Fintype κ] in
theorem ExistsEq.map {t : Matrix κ ι R} (ht : Function.Surjective (actOn R t)) {d : FintypeImpMatrix2 R A ι} (h : d.ExistsEq) :
    (d.map t).ExistsEq := fun y z => by
  obtain ⟨z, rfl⟩ := ht z
  obtain ⟨x, hk, rfl⟩ := h y z
  exact ⟨x, hk, actOn_mul_eq_actOn2 ..⟩

omit [Fintype ι] [Fintype κ] in
theorem ExistsEq.oplus {d : FintypeImpMatrix2 R A ι} {d' : FintypeImpMatrix2 R A κ} (h : d.ExistsEq) (h' : d'.ExistsEq) : (d.oplus d').ExistsEq := by
  change ∀ y z, ∃ x, actOn R (fromBlocks d.k 0 0 d'.k) x = y ∧ actOn R (fromBlocks d.p 0 0 d'.p) x = z
  simp only [actOn_fromBlocks_eq_elim_actOn_eq, actOn_zero_eq_zero, zero_add, add_zero]
  intro y z
  obtain ⟨x, hk, hp⟩ := h (y ∘ .inl) (z ∘ .inl)
  obtain ⟨x', hk', hp'⟩ := h' (y ∘ .inr) (z ∘ .inr)
  refine ⟨Sum.elim x x', ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, hk, hk', hp, hp', Sum.elim_comp_inl_inr, and_self]

theorem ExistsEq.fn60 (t : Matrix κ ι R) {d : FintypeImpMatrix2 R A ι} {d' : FintypeImpMatrix2 R A κ} (h : d.ExistsEq) (h' : d'.ExistsEq) :
    (d.fn60 t d').ExistsEq := by
  change ∀ y z, ∃ x, actOn R (fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p))) x = y ∧
    actOn R (fromCols d.p (0 : Matrix ι d'.ν R)) x = z
  simp only [actOn_fromRows_eq_elim, actOn_fromBlocks_eq_elim_actOn_eq, actOn_fromCols_eq_actOn, actOn_zero_eq_zero, actOn_sub_eq_sub_actOn, actOn_mul_eq_actOn2, zero_add, add_zero]
  intro y z
  obtain ⟨x, hk, hp⟩ := h ((y ∘ .inl) ∘ .inl) z
  obtain ⟨x', hk', hp'⟩ := h' ((y ∘ .inl) ∘ .inr) (actOn R t z - y ∘ .inr)
  refine ⟨Sum.elim x x', ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, hk, hk', hp, hp', neg_sub, add_sub_cancel, Sum.elim_comp_inl_inr, and_self]
end ExistsEq

theorem aux252 (d : FintypeImpMatrix2 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (d.ExistsEq → Function.Surjective (actOn R (fromRows k p))) ∧ ∀ (M : LatticeSystem.{u} R) (U : A → M.Sub Unit),
        d.eval U = (Sub.piProd (fun j => U (a j)) ⊓ pullback k ⊥).map p := by
  let a := (Fintype.equivFin d.ν).symm
  let b := (Fintype.equivFin d.μ).symm
  let e : Unit × Fin (Fintype.card d.ν) ≃ d.ν := (Equiv.uniqueProd _ _).trans a
  have back : ∀ {W : Type _} (x : d.ν → W), (x ∘ e) ∘ e.symm = x := fun x =>
    funext fun j => congrArg x (e.apply_symm_apply j)
  refine ⟨_, _, d.a ∘ a, d.k.submatrix b e, d.p.submatrix id e, fun h y => ?_, fun M U => Sub.ext fun y => ?_⟩
  · obtain ⟨x, hk, hp⟩ := h ((y ∘ .inl) ∘ b.symm) (y ∘ .inr)
    refine ⟨x ∘ e, ?_⟩
    simp only [actOn_fromRows_eq_elim, actOn_submatrix_eq_actOn, Function.comp_assoc, e.self_comp_symm, b.symm_comp_self, hk, hp,
      Function.comp_id, Sum.elim_comp_inl_inr]
  · have kernel : ∀ z : d.μ → M.W, z ∘ b = 0 ↔ z = 0 := fun z =>
      ⟨fun hz => funext (b.surjective.forall.2 (congrFun hz)), fun hz => hz ▸ rfl⟩
    simp only [mem_eval_one_iff, mem_map_one_iff_exists_mem_one, mem_one_iff_mem_one_and_mem, mem_piProd_one_iff_eq_gt, mem_pullback_one_iff_actOn_mem_one, actOn_submatrix_eq_actOn, mem_bot_sub_one_iff_eq_zero, kernel, Function.comp_id]
    constructor
    · rintro ⟨x, hx, hk, rfl⟩
      exact ⟨x ∘ e, ⟨fun j => hx (a j), by rwa [back]⟩, by rw [back]⟩
    · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
      refine ⟨x ∘ e.symm, a.surjective.forall.2 fun j => ?_, hk, rfl⟩
      exact Set.mem_of_eq_of_mem (funext fun _ => congrArg x (e.symm_apply_apply ((), j))) (hx j)
end FintypeImpMatrix2

theorem pullback_bot_map_eq {R : Type} [CommRing R] (N : SubUnitFintype.{u} R) {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : N.toLatticeSystem.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) (h : S.map (fromRows k p) ∈ N.L (κ ⊕ ι)) :
    N.fn269 ((S ⊓ pullback k ⊥).map p) = N.fn269 (S.map (fromRows k p)) - N.fn269 (S.map k) := by
  classical
  have split := SubUnitFintype.eq441 (μ := ι) (κ := κ) (fromRows 0 1) (fromCols 1 0) (fromCols 0 1) (fromRows 1 0)
    (by simp [fromCols_mul_fromRows]) (by simp [fromCols_mul_fromRows])
    (by rw [fromRows_mul_fromCols, fromRows_mul_fromCols]; simp [fromBlocks_add])
    (by simp [fromCols_mul_fromRows]) h
  have sub : (S.map (fromRows k p)).pullback (fromRows 0 1) = (S ⊓ pullback k ⊥).map p := Sub.ext fun y => by
    simp only [mem_pullback_one_iff_actOn_mem_one, mem_map_one_iff_exists_mem_one, mem_one_iff_mem_one_and_mem, mem_bot_sub_one_iff_eq_zero, actOn_fromRows_eq_elim, actOn_zero_eq_zero, actOn_one_matrix_eq2, Sum.elim_eq_iff, and_assoc]
  rw [split, sub, Sub.map_eq_map_mul, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, add_sub_cancel_right]

theorem dimOf_pullback_bot_map_sub_eq_dimOf {R : Type} [CommRing R] {M : FinSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : M.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) :
    FinSystem.dimOf ((S ⊓ pullback k ⊥).map p : M.Sub ι) =
      FinSystem.dimOf (S.map (fromRows k p) : M.Sub _) - FinSystem.dimOf (S.map k : M.Sub κ) := by
  have kernel : pullback (fromRows k p) (⊥ : M.Sub _) = pullback k ⊥ ⊓ pullback p ⊥ := Sub.ext fun x => by
    simp [actOn_fromRows_eq_elim, funext_iff]
  have h₁ := FinSystem.dimOf_eq_dimOf_map k S
  have h₂ := FinSystem.dimOf_eq_dimOf_map (fromRows k p) S
  have h₃ := FinSystem.dimOf_eq_dimOf_map p (S ⊓ pullback k ⊥)
  rw [kernel, ← inf_assoc] at h₂
  linarith

end CoreLib.NSFintypeImpMatrix
