module

public import Arithmetic.CoreLib.Networks.ColNeZero
public import Arithmetic.CoreLib.Networks.AppEqAppUnit
public import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

open Matrix
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks.NSColNeZero

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R] (r : FintypeImpMatrix C R)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

open Classical in
def eqGtEq3 (R : Type) (a : C) : FintypeImpMatrix2 C R := ⟨fun c => if c = a then 1 else 0, 0⟩
open Classical in
def fn89 (C : Type) (b : R) : FintypeImpMatrix2 C R := ⟨fun _ => 1, of fun k _ => if k = b then 1 else 0⟩

theorem monotone_eqGt_imp_fintypeImp : Monotone (eqGtEq3 R : C → FintypeImpMatrix2 C R) := by
  classical
  intro a a' h
  refine ⟨single a' a 1, 0, fun c' c e => ?_, by simp, ?_, by simp [eqGtEq3]⟩
  · obtain ⟨rfl, rfl⟩ : a' = c' ∧ a = c := by simpa [single_apply] using e
    exact h
  · ext c
    by_cases e : a = c <;> simp [eqGtEq3, vecMul, dotProduct, single_apply, e, eq_comm (a := c)]

theorem monotone_imp_fintypeImp : Monotone (fn89 C : R → FintypeImpMatrix2 C R) := by
  classical
  intro b b' h
  refine ⟨1, single b' b 1, le182, fun k' k e => ?_, vecMul_one _, ?_⟩
  · obtain ⟨rfl, rfl⟩ : b' = k' ∧ b = k := by simpa [single_apply] using e
    exact h
  · ext k c
    by_cases e : k = b' <;> simp [fn89, mul_apply, single_apply, one_apply, e, eq_comm]

theorem eqEq_eqGt_comp_eq (a : ι → C) : eqEq16 r (eqGtEq3 R ∘ a) = 0 := by
  have : eqEq3 (eqGtEq3 R ∘ a) = 0 := by
    ext x y
    simp [eqEq3, eqGtEq3]
  rw [eqEq16, this, r.zero]

section split
variable [DecidableEq ι] [DecidableEq κ] (a : ι → C) (b : κ → R) (t : Matrix κ ι ℚ)

def fn202 : Matrix ((ι ⊕ κ) × R ⊕ κ × R) ((ι ⊕ κ) × C) ℚ :=
  fromRows (eqEq3 (Sum.elim (eqGtEq3 R ∘ a) (fn89 C ∘ b))) (eqOne3 (Sum.elim (eqGtEq3 R ∘ a) (fn89 C ∘ b)) (fromCols t 1))
def field16 : Matrix (κ ⊕ κ × R ⊕ κ × R) (ι ⊕ κ × C) ℚ :=
  fromBlocks t 0 0 (fromRows (eqEq3 (fn89 C ∘ b)) (eqOne3 (fn89 C ∘ b) 1))

theorem elim_le_elim_field : r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (fn202 a b t) ≤
    r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd) (field16 (C := C) b t) := by
  classical
  refine le_add14 r
    (of fun x y => match x, y with
      | .inl (.inr k, s), .inl k' => if k = k' ∧ s = b k then -1 else 0
      | .inl (.inr k, s), .inr (.inr z) => if z = (k, s) ∧ s = b k then 1 else 0
      | .inr z, .inr (.inr z') => if z = z' then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | .inl i, (.inl i', c) => if i = i' ∧ c = a i then 1 else 0
      | .inr (k, c'), (.inl i, c) => if c' = c ∧ c = a i then t k i else 0
      | .inr z, (.inr k, c) => if z = (k, c) then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (⟨i | k, s⟩ | z) (k' | z' | z') h <;> simp at h ⊢
    · simp [h.1 ▸ h.2]
    · simp [h.1]
    · simp [h]
  · rintro (i | ⟨k, c'⟩) ⟨i' | k', c⟩ h <;> simp at h ⊢
    · exact h.2.le
    · exact h.1.ge
    · exact h.2.ge
  · ext (⟨i | k, s⟩ | ⟨k, s⟩) ⟨i' | k', c⟩ <;>
      simp [fn202, field16, mul_apply, eqEq3, eqOne3, eqGtEq3, fn89, Fintype.sum_prod_type, one_apply, ite_and] <;>
      grind

theorem elim_field_eq_le : r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd) (field16 (C := C) b t) ≤
    r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (fn202 a b t) := by
  classical
  refine le_add14 r
    (of fun x y => match x, y with
      | .inl k, .inl z => if z = (.inr k, b k) then -1 else 0
      | .inl k, .inr z => if z = (k, b k) then 1 else 0
      | .inr (.inl (k, s)), .inr z => if z = (k, s) ∧ s = b k then 1 else 0
      | .inr (.inr z), .inr z' => if z = z' then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | (.inl i, c), .inl i' => if i = i' ∧ c = a i then 1 else 0
      | (.inr k, c), .inl i => if c = a i then -t k i else 0
      | (.inr k, c), .inr z => if z = (k, c) then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (k | ⟨k, s⟩ | z) (z' | z') h <;> simp at h ⊢
    · simp [h]
    · simp [h]
    · simp [h.1]
    · simp [h]
  · rintro ⟨i | k, c⟩ (i' | z) h <;> simp at h ⊢
    · simp [h.2, h.1]
    · exact h.1.ge
    · simp [h]
  · ext (k | ⟨k, s⟩ | ⟨k, s⟩) (i' | ⟨k', c⟩) <;>
      simp [fn202, field16, mul_apply, eqEq3, eqOne3, eqGtEq3, fn89, Fintype.sum_prod_type, one_apply, ite_and]
    grind

theorem elim_eqGt_comp_fromCols : fn115 r (Sum.elim (eqGtEq3 R ∘ a) (fn89 C ∘ b)) (fromCols t 1) =
    r.N b a t + fn115 r (fn89 C ∘ b) (1 : Matrix κ κ ℚ) := by
  have h : eq58 r (Sum.elim (eqGtEq3 R ∘ a) (fn89 C ∘ b)) (fromCols t 1) =
      r.N b a t + eq58 r (fn89 C ∘ b) (1 : Matrix κ κ ℚ) :=
    (le_antisymm (elim_le_elim_field r a b t) (elim_field_eq_le r a b t)).trans (r.block _ _ _ _ _ _ 0).1
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_add, eq_sub_eqEq, h, eqEq_elim_eq_eqEq, eqEq_eqGt_comp_eq, zero_add]
  ring
end split

theorem nonempty_zeroImp4 : Nonempty (ZeroImpSubUnitImp r) := by
  classical
  obtain ⟨M, U, hU, -, hlg⟩ := (eq56 r).fintype_and_fintype
  have hcols : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (τ : ι → FintypeImpMatrix2 C R) (t : Matrix κ ι ℚ),
      FinSystem.dimOf (M := M) (fn86 t (U ∘ τ)) = fn115 r τ t := fun τ t => by
    rw [fn86, Finset.sup_univ_eq_iSup]
    exact hlg τ t
  refine ⟨⟨M.toLatticeSystemStrictFintypeSubRel, U ∘ eqGtEq3 R, U ∘ fn89 C, hU.comp monotone_eqGt_imp_fintypeImp, hU.comp monotone_imp_fintypeImp, fun a b p q => ?_⟩⟩
  rw [← Matrix.one_mul p, ← eqGt_pullback_eq_eqGt, ← one_matrix_eq_eq, ← M.rel_map, map_eq_mul2, Matrix.one_mul,
    ← ENNReal.toReal_eq_toReal_iff' (FinSystem.rel_ne6 _ _) ENNReal.coe_ne_top, FinSystem.rel_toReal_eq_dimOf le_sup_right,
    ← fromCols_elim_eq, Function.comp_assoc, Function.comp_assoc, ← Sum.comp_elim, hcols, hcols, elim_eqGt_comp_fromCols]
  simp

end CoreLib.Networks.NSColNeZero
