module

public import Arithmetic.CoreLib.Closed.EqMapAddPullbackBotImports
public import Arithmetic.CoreLib.AbsGenUnit.FintypeAbsGenRel

@[expose] public section

open Filter Topology
open scoped ENNReal CoreLib.NSAbsZeroEq2
noncomputable section
namespace CoreLib.NSGenGeneralPosition
open Closed2 AbsGenUnit

variable {T : Closed2} {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ] {U V : A → T.Sub Unit}
  {S S' X X' : T.Sub ι} {B B' : T.Sub κ}

theorem window_mem3 (φ : ℝ) (hS : S ∈ T.C ι) : T.window φ S ∈ T.L ι := T.fintypeMemPowerOfPowMem φ S hS

theorem window_eq_window2 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.window φ (T.window φ' S) = T.window φ S := by
  rw [window, window, window, sup_assoc, sup_eq_right.2 (powerOf_le_powerOf2 h mem54)]

theorem window_eq_window (φ : ℝ) (S X : T.Sub ι) : T.window φ (S ⊔ X) = T.window φ S ⊔ T.window φ X := sup_sup_distrib_right _ _ _

theorem window_map_eq_window_map_powerOf_pow (φ : ℝ) (t : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.window φ (S.map t) = (T.window φ S).map t ⊔ T.powerOf φ (T.o.pow κ) := by
  have le : (T.powerOf φ (T.o.pow ι)).map t ≤ T.powerOf φ (T.o.pow κ) := by
    rw [← powerOf_map_eq_powerOf_map φ t mem54]
    exact (powerOf_le_powerOf_iff φ (T.fintypeMatrixMemMapMem t _ mem54) mem54).2 (LatticeSystem.Sub.pow_map_le_pow t _)
  rw [window, window, LatticeSystem.Sub.map3, sup_assoc, sup_eq_right.2 le]

theorem window_oplus_eq_window (φ : ℝ) (S : T.Sub ι) (B : T.Sub κ) : T.window φ (S.oplus B) = (T.window φ S).oplus (T.window φ B) := by
  rw [window, window, window, LatticeSystem.Sub.oplus_eq_oplus, LatticeSystem.Sub.pow_eq_pow_oplus_pow, powerOf_oplus_eq_powerOf φ mem54 mem54]

theorem window_powerOf_eq_powerOf_window_sub (φ t : ℝ) (hS : S ∈ T.C ι) : T.window φ (T.powerOf t S) = T.powerOf t (T.window (φ - t) S) := T.powerOfEq t φ S hS

theorem mem55 (hU : ∀ a, U a ∈ T.L Unit) {e : ℕ → AbsGenUnit ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) : S ∈ T.L ι :=
  T.closed _ S (fun n => T.toSubUnitFintype.eval_mem_eval hU (e n)) (NSAbsZeroEq2.tendsto_iff_tendsto_eq_gt_rel_add.1 h)

theorem mem_absExists_eq_tow961244 (gen : T.toSubUnitFintype.GeneralPosition U) (hS : S ∈ T.L ι) : S ∈ absExistsZero (M := T.toLatticeSystemStrictFintypeSubRel) U ι := by
  choose e he using fun n : ℕ => gen.2 ι S hS (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  refine absGen_tendsto_eq_gt_of_mem_absExists.2 ⟨e, NSAbsZeroEq2.tendsto_iff_tendsto_eq_gt_rel_add.2 ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero
    (fun _ => zero_le) fun n => (add_comm _ _).trans_le (he n).le

theorem eval_eq_gt_powerOf (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) (e : AbsGenUnit ℤ A ι) :
    (e.eval fun a => T.powerOf t (U a)) = T.powerOf t (e.eval U) := by
  have mem : ∀ {ι : Type} [Fintype ι] (e : AbsGenUnit ℤ A ι), e.eval U ∈ T.C ι := fun e =>
    T.fintypeLe _ (T.toSubUnitFintype.eval_mem_eval hU e)
  induction e with
  | gen a => rfl
  | oplus e e' ih ih' => rw [eval, eval, ih, ih', powerOf_oplus_eq_powerOf t (mem e) (mem e')]
  | map p _ e ih => rw [eval, eval, ih, powerOf_map_eq_powerOf_map t p (mem e)]
  | fn60 p e e' ih ih' => rw [eval, eval, ih, ih', powerOf_pullback_eq_powerOf t p (mem e) (mem e')]

theorem tendsto_eq_gt_eval (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) {e : ℕ → AbsGenUnit ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) :
    Tendsto (fun n => (e n).eval fun a => T.powerOf t (U a)) atTop (𝓝 (T.powerOf t S)) := by
  have hS := T.fintypeLe _ (mem55 hU h)
  refine NSAbsZeroEq2.tendsto_iff_tendsto_eq_gt_rel_add.2 ((NSAbsZeroEq2.tendsto_iff_tendsto_eq_gt_rel_add.1 h).congr fun n => ?_)
  have he := T.fintypeLe _ (T.toSubUnitFintype.eval_mem_eval hU (e n))
  rw [eval_eq_gt_powerOf hU, rel_powerOf_eq t he hS, rel_powerOf_eq t hS he]

variable (U V) in
structure GenGeneralPositionMem : Prop where
  gen : T.toSubUnitFintype.GeneralPosition U
  mem : ∀ a, V a ∈ T.L Unit
  isom : FintypeAbsGenRel (M := T.toLatticeSystemStrictFintypeSubRel) U V
  base : ∃ a, U a = T.o ∧ V a = T.o
  shift : ∀ t a, ∃ a', U a' = T.powerOf t (U a) ∧ V a' = T.powerOf t (V a)

namespace GenGeneralPositionMem
variable (c : GenGeneralPositionMem U V)
include c

theorem mem57 (hS : S ∈ T.L ι) : ∃ S' ∈ T.L ι, (S, S') ∈ fn106 (M := T.toLatticeSystemStrictFintypeSubRel) U V ι := by
  obtain ⟨S', h⟩ := c.isom.mem57 (mem_absExists_eq_tow961244 c.gen hS)
  obtain ⟨e, -, he⟩ := absGen_tendsto_eq_gt.1 h
  exact ⟨S', mem55 c.mem he, h⟩

theorem pow_mem_eq_tow961244 : (T.o.pow ι, T.o.pow ι) ∈ fn106 (M := T.toLatticeSystemStrictFintypeSubRel) U V ι := by
  obtain ⟨a, h, h'⟩ := c.base
  simpa only [h, h'] using pow_mem4 (M := T.toLatticeSystemStrictFintypeSubRel) (ι := ι) (U := U) (V := V) a

theorem powerOf_mem_eq_tow961244 (t : ℝ) (h : (S, S') ∈ fn106 (M := T.toLatticeSystemStrictFintypeSubRel) U V ι) :
    (T.powerOf t S, T.powerOf t S') ∈ fn106 (M := T.toLatticeSystemStrictFintypeSubRel) U V ι := by
  choose σ hU hV using c.shift t
  obtain ⟨e, h₁, h₂⟩ := absGen_tendsto_eq_gt.1 h
  refine absGen_tendsto_eq_gt.2 ⟨fun n => (e n).absGenEq σ, ?_, ?_⟩
  · simpa only [absGen_eval_eq_eval, Function.comp_def, hU] using tendsto_eq_gt_eval c.gen.1 t h₁
  · simpa only [absGen_eval_eq_eval, Function.comp_def, hV] using tendsto_eq_gt_eval c.mem t h₂

theorem window_mem_eq_tow961244 (φ : ℝ) (h : (S, S') ∈ fn106 (M := T.toLatticeSystemStrictFintypeSubRel) U V ι) :
    (T.window φ S, T.window φ S') ∈ fn106 (M := T.toLatticeSystemStrictFintypeSubRel) U V ι := mem46 h (c.powerOf_mem_eq_tow961244 φ c.pow_mem_eq_tow961244)
end GenGeneralPositionMem

variable (U V) in
structure Struct58 (S S' : T.Sub ι) : Prop where
  left : S ∈ T.C ι
  right : S' ∈ T.C ι
  window : ∀ φ, (T.window φ S, T.window φ S') ∈ fn106 (M := T.toLatticeSystemStrictFintypeSubRel) U V ι

namespace Struct58

theorem aux37 (gen : T.toSubUnitFintype.GeneralPosition U) (hS : S ∈ T.C ι) : Struct58 U U S S :=
  ⟨hS, hS, fun φ => mem_absExists_eq_tow961244 gen (window_mem3 φ hS)⟩

theorem aux20 (h : Struct58 U V S S') (h' : Struct58 U V X X') : Struct58 U V (S ⊔ X) (S' ⊔ X') :=
  ⟨(T.C ι).sup_mem h.left h'.left, (T.C ι).sup_mem h.right h'.right, fun φ => by
    rw [window_eq_window, window_eq_window]
    exact mem46 (h.window φ) (h'.window φ)⟩

theorem oplus (h : Struct58 U V S S') (h' : Struct58 U V B B') : Struct58 U V (S.oplus B) (S'.oplus B') :=
  ⟨T.fintypeMemOplus _ h.left _ h'.left, T.fintypeMemOplus _ h.right _ h'.right, fun φ => by
    rw [window_oplus_eq_window, window_oplus_eq_window]
    exact oplus_mem2 (h.window φ) (h'.window φ)⟩
end Struct58

namespace GenGeneralPositionMem
variable (c : GenGeneralPositionMem U V)
include c

theorem struct48 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : (S, S') ∈ fn106 (M := T.toLatticeSystemStrictFintypeSubRel) U V ι) :
    Struct58 U V S S' := ⟨hS, hS', fun φ => c.window_mem_eq_tow961244 φ h⟩

theorem struct55 (a : A) : Struct58 U V (U a) (V a) :=
  c.struct48 (T.fintypeLe _ (c.gen.1 a)) (T.fintypeLe _ (c.mem a)) (eval_mem2 (.gen a))

theorem struct_pow : Struct58 U V (T.o.pow ι) (T.o.pow ι) := c.struct48 mem54 mem54 c.pow_mem_eq_tow961244

theorem struct18 (hS : S ∈ T.C ι) : ∃ S', Struct58 U V S S' := by
  choose W mem hW using fun n : ℕ => c.mem57 (window_mem3 n hS)
  obtain ⟨S', hS', e⟩ := T.limit W mem fun n => by
    have h := c.window_mem_eq_tow961244 n (hW (n + 1))
    rw [window_eq_window2 (Nat.cast_le.2 n.le_succ)] at h
    exact c.isom.eq301 (hW n) h
  refine ⟨S', hS, hS', fun φ => ?_⟩
  have h := c.window_mem_eq_tow961244 φ (hW ⌈φ⌉₊)
  rwa [← e, ← window, window_eq_window2 (Nat.le_ceil φ), window_eq_window2 (Nat.le_ceil φ)] at h

theorem rel_eq_rel12 (h : Struct58 U V S S') (h' : Struct58 U V X X') : T.rel S' X' = T.rel S X :=
  tendsto_nhds_unique (tendsto_eq_gt_rel3 h.right h'.right)
    ((tendsto_eq_gt_rel3 h.left h'.left).congr fun φ => (c.isom.rel_eq_rel12 (h.window φ) (h'.window φ)).symm)

theorem le_iff_le3 (h : Struct58 U V S S') (h' : Struct58 U V X X') : S' ≤ X' ↔ S ≤ X :=
  ⟨fun le => T.strict (c.rel_eq_rel12 h h' ▸ T.rel2 le), fun le => T.strict (c.rel_eq_rel12 h h' ▸ T.rel2 le)⟩

theorem eq301 (h : Struct58 U V S S') (h' : Struct58 U V S X') : S' = X' :=
  le_antisymm ((c.le_iff_le3 h h').2 le_rfl) ((c.le_iff_le3 h' h).2 le_rfl)

theorem struct_map (t : Matrix κ ι ℤ) (h : Struct58 U V S S') : Struct58 U V (S.map t) (S'.map t) :=
  ⟨T.fintypeMatrixMemMapMem t _ h.left, T.fintypeMatrixMemMapMem t _ h.right, fun φ => by
    rw [window_map_eq_window_map_powerOf_pow, window_map_eq_window_map_powerOf_pow]
    exact map_mem3 t (h.window φ) (c.powerOf_mem_eq_tow961244 φ c.pow_mem_eq_tow961244)⟩

theorem struct_powerOf (t : ℝ) (h : Struct58 U V S S') : Struct58 U V (T.powerOf t S) (T.powerOf t S') :=
  ⟨T.fintypeMemPowerOf t _ h.left, T.fintypeMemPowerOf t _ h.right, fun φ => by
    rw [window_powerOf_eq_powerOf_window_sub φ t h.left, window_powerOf_eq_powerOf_window_sub φ t h.right]
    exact c.powerOf_mem_eq_tow961244 t (h.window _)⟩

theorem struct_comp {f : A → A} {S'' : T.Sub ι} (h : Struct58 U (U ∘ f) S S') (h' : Struct58 U V S' S'') :
    Struct58 U (V ∘ f) S S'' := ⟨h.left, h'.right, fun φ => c.isom.mem_comp (h.window φ) (h'.window φ)⟩

theorem struct_pullback2 (field49 : ∀ Y' ∈ T.C ι, ∃ Y, Struct58 U V Y Y') (t : Matrix κ ι ℤ) (h : Struct58 U V S S')
    (h' : Struct58 U V B B') : Struct58 U V (S ⊓ B.pullback t) (S' ⊓ B'.pullback t) := by
  have key : ∀ {Y Y' : T.Sub ι}, Struct58 U V Y Y' → (Y' ≤ S' ⊓ B'.pullback t ↔ Y ≤ S ⊓ B.pullback t) := fun hY => by
    rw [le_inf_iff, le_inf_iff, ← LatticeSystem.Sub.map_le_iff_le_pullback, ← LatticeSystem.Sub.map_le_iff_le_pullback, c.le_iff_le3 hY h,
      c.le_iff_le3 (c.struct_map t hY) h']
  obtain ⟨Y, hY⟩ := field49 _ (T.field52 t _ h.right _ h'.right)
  obtain ⟨Z', eqGt5⟩ := c.struct18 (T.field52 t _ h.left _ h'.left)
  rwa [← le_antisymm ((key hY).1 le_rfl) ((c.le_iff_le3 eqGt5 hY).1 ((key eqGt5).2 le_rfl))]

open Classical in
def fn277 (S : T.Sub ι) : T.Sub ι := if h : S ∈ T.C ι then (c.struct18 h).choose else S

theorem struct54 (hS : S ∈ T.C ι) : Struct58 U V S (c.fn277 S) := by
  rw [fn277, dite_eq_left hS]
  exact (c.struct18 hS).choose_spec

theorem eq302 (h : Struct58 U V S S') : c.fn277 S = S' := c.eq301 (c.struct54 h.left) h
end GenGeneralPositionMem

end CoreLib.NSGenGeneralPosition
