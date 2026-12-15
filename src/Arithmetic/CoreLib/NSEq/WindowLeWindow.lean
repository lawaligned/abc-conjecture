module

public import Arithmetic.CoreLib.Closed.FintypeDecidableEqMem
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelEqRel

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace CoreLib.NSEq27
open Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem powerOf_eq_shift_sub (t : ℝ) (hS : S ∈ T.L ι) : T.powerOf t S = (T.shift (-t) ι ⟨S, hS⟩).1 := T.fintypePowerOfOne t ⟨S, hS⟩

theorem powerOf_mem (t : ℝ) (hS : S ∈ T.L ι) : T.powerOf t S ∈ T.L ι := by
  rw [powerOf_eq_shift_sub t hS]
  exact Subtype.prop _

theorem powerOf_add_eq_powerOf (s t : ℝ) (hS : S ∈ T.L ι) : T.powerOf (s + t) S = T.powerOf s (T.powerOf t S) := by
  rw [powerOf_eq_shift_sub _ hS, powerOf_eq_shift_sub t hS, T.fintypePowerOfOne, neg_add, T.shift_add]

theorem powerOf_zero_eq (hS : S ∈ T.L ι) : T.powerOf 0 S = S := by
  have h : T.shift 0 ι ⟨S, hS⟩ = ⟨S, hS⟩ := (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])
  rw [powerOf_eq_shift_sub _ hS, neg_zero, h]

theorem powerOf_le_powerOf (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (h : S ≤ S') : T.powerOf t S ≤ T.powerOf t S' := by
  rw [powerOf_eq_shift_sub t hS, powerOf_eq_shift_sub t hS']
  exact (T.shift (-t) ι).monotone (show (⟨S, hS⟩ : T.L ι) ≤ ⟨S', hS'⟩ from h)

theorem rel_powerOf_eq_rel2 (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel (T.powerOf t S) (T.powerOf t S') = T.rel S S' := by
  rw [powerOf_eq_shift_sub t hS, powerOf_eq_shift_sub t hS', T.fintypeRelShift]

theorem powerOf_map_eq_powerOf (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.L ι) {B : T.Sub κ} (hB : B ∈ T.L κ) :
    T.powerOf t (S.map g ⊔ B) = (T.powerOf t S).map g ⊔ T.powerOf t B := by
  rw [powerOf_eq_shift_sub t (T.field73 g S hS B hB), powerOf_eq_shift_sub t hS, powerOf_eq_shift_sub t hB]
  exact T.fintypeMatrix4 (-t) g ⟨S, hS⟩ ⟨B, hB⟩

theorem powerOf_pow_mem2 (φ : ℝ) : T.powerOf φ (T.o.pow ι) ∈ T.L ι := powerOf_mem φ (T.mem_unit ι)

theorem powerOf_pow_eq_powerOf_pow (t φ : ℝ) : T.powerOf t (T.powerOf (φ - t) (T.o.pow ι)) = T.powerOf φ (T.o.pow ι) := by
  rw [← powerOf_add_eq_powerOf _ _ (T.mem_unit ι), add_sub_cancel]

theorem powerOf_pow_le_powerOf {φ φ' : ℝ} (h : φ ≤ φ') : T.powerOf φ' (T.o.pow ι) ≤ T.powerOf φ (T.o.pow ι) := by
  rw [← powerOf_pow_eq_powerOf_pow (φ' - φ) φ', sub_sub_cancel]
  exact T.zeroLeImpFintypeMem _ (sub_nonneg.2 h) _ (T.fintypeLe ι (powerOf_pow_mem2 φ))

theorem powerOf_pow_map_le (φ : ℝ) (g : Matrix κ ι ℤ) : (T.powerOf φ (T.o.pow ι)).map g ≤ T.powerOf φ (T.o.pow κ) := by
  have h := powerOf_map_eq_powerOf φ g (T.mem_unit ι) (T.mem_unit κ)
  rw [sup_eq_right.2 (LatticeSystem.Sub.pow_map_le_pow g T.o)] at h
  exact le_sup_left.trans h.ge

theorem window_mem (φ : ℝ) (hS : S ∈ T.C ι) : T.window φ S ∈ T.L ι := T.fintypeMemPowerOfPowMem φ S hS

theorem le_window (φ : ℝ) (S : T.Sub ι) : S ≤ T.window φ S := le_sup_left

theorem powerOf_pow_le_window (φ : ℝ) (S : T.Sub ι) : T.powerOf φ (T.o.pow ι) ≤ T.window φ S := le_sup_right

theorem window_le_window2 (φ : ℝ) (h : S ≤ S') : T.window φ S ≤ T.window φ S' := sup_le_sup_right h _

theorem window_le_window {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.window φ' S ≤ T.window φ S := sup_le_sup_left (powerOf_pow_le_powerOf h) _

theorem window_eq_window2 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.window φ (T.window φ' S) = T.window φ S := by
  rw [window, window, window, sup_assoc, sup_eq_right.2 (powerOf_pow_le_powerOf h)]

theorem window_powerOf_eq_powerOf_window_sub (t φ : ℝ) (hS : S ∈ T.C ι) : T.window φ (T.powerOf t S) = T.powerOf t (T.window (φ - t) S) := T.powerOfEq t φ S hS

theorem window_map_eq_window_map_powerOf_pow (φ : ℝ) (g : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.window φ (S.map g) = (T.window φ S).map g ⊔ T.powerOf φ (T.o.pow κ) := by
  rw [window, window, LatticeSystem.Sub.map3, sup_assoc, sup_eq_right.2 (powerOf_pow_map_le φ g)]

theorem rel_eq_iSup_rel_window (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ n : ℕ, T.rel (T.window n S) (T.window n S') := by
  rw [T.field63 S hS S' hS']
  refine iSup_congr fun n => ?_
  rw [← T.toLatticeSystemRelFintypeSubImp.rel_eq_rel8 (T.window n S), window, window, ← sup_sup_distrib_right]

theorem monotone_eq_gt_rel (S S' : T.Sub ι) : Monotone fun φ : ℝ => T.rel (T.window φ S) (T.window φ S') := fun φ φ' h => by
  have := T.toLatticeSystemRelFintypeSubImp.rel_le_rel4 (T.window φ' S) (T.window φ' S') (T.powerOf φ (T.o.pow ι))
  change T.rel (T.window φ (T.window φ' S)) (T.window φ (T.window φ' S')) ≤ _ at this
  rwa [window_eq_window2 h, window_eq_window2 h] at this

theorem le272 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ n : ℕ, S ≤ T.window n S') : S ≤ S' := by
  refine T.strict ?_
  rw [rel_eq_iSup_rel_window hS hS', ENNReal.iSup_eq_zero]
  exact fun n => T.rel2 (sup_le (h n) (powerOf_pow_le_window _ _))

theorem eq305 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℝ, T.window φ S = T.window φ S') : S = S' :=
  le_antisymm (le272 hS hS' fun n => (le_window _ S).trans (h n).le)
    (le272 hS' hS fun n => (le_window _ S').trans (h n).ge)

end CoreLib.NSEq27
