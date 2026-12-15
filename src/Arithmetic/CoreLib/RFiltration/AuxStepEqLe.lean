module

public import Arithmetic.CoreLib.RFiltration.Basic
import Arithmetic.CoreLib.NSIInfMem.AntiAntitoneEqGtStepDiv
import Arithmetic.CoreLib.NSIInfMem.StepLeStep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace RFiltration
variable {L : Type*} [ValLattice L]

theorem antiAntitone_eq_gt_le_top_bot (c : ℝ) : AntiAntitoneStep (L := L) fun a => if a ≤ c then ⊤ else ⊥ := NSIInfMem.antiAntitone_eq_gt_le_top_bot c
def const (c : ℝ) : RFiltration L := ofData (fun a => if a ≤ c then ⊤ else ⊥) (antiAntitone_eq_gt_le_top_bot c)
theorem antiAntitone_eq_gt_le_zero_top_le (S : L) : AntiAntitoneStep fun a : ℝ => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ :=
  NSIInfMem.antiAntitone_eq_gt_le_zero_top_le S
def indic (S : L) : RFiltration L := ofData (fun a => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥) (antiAntitone_eq_gt_le_zero_top_le S)
theorem antiAntitone_eq_gt_step_sub (x : RFiltration L) (c : ℝ) : AntiAntitoneStep fun a => x.step (a - c) := NSIInfMem.antiAntitone_eq_gt_step_sub x c
def aux30 (x : RFiltration L) (c : ℝ) : RFiltration L := ofData (fun a => x.step (a - c)) (antiAntitone_eq_gt_step_sub x c)
theorem antiAntitone_eq_gt_eq_zero_const_zero (t : ℝ≥0) (x : RFiltration L) :
    AntiAntitoneStep fun a => if t = 0 then (const 0 : RFiltration L).step a else x.step (a / t) := by
  by_cases ht : t = 0
  · simpa only [ht, ite_true] using (const 0 : RFiltration L).antiAntitone_step
  · simpa only [ht, ite_false] using NSIInfMem.antiAntitone_eq_gt_step_div x (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))
def rescaleBy (t : ℝ≥0) (x : RFiltration L) : RFiltration L :=
  ofData (fun a => if t = 0 then (const 0 : RFiltration L).step a else x.step (a / t)) (antiAntitone_eq_gt_eq_zero_const_zero t x)
theorem antiAntitone_eq_gt_le_sub_top_le (A : ℝ≥0) (x : RFiltration L) :
    AntiAntitoneStep fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := NSIInfMem.antiAntitone_eq_gt_le_sub_top_le A x
def aux11 (A : ℝ≥0) (x : RFiltration L) : RFiltration L :=
  ofData (fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥) (antiAntitone_eq_gt_le_sub_top_le A x)
theorem antiAntitone_eq_gt_step_add_mul_sub (δ θ : ℝ) (hδ : 0 < δ) (x : RFiltration L) : AntiAntitoneStep fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉) :=
  NSIInfMem.antiAntitone_eq_gt_step_add_mul_sub θ hδ x
def aux26 (δ θ : ℝ) (hδ : 0 < δ) (x : RFiltration L) : RFiltration L :=
  ofData (fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉)) (antiAntitone_eq_gt_step_add_mul_sub δ θ hδ x)
theorem antiAntitone_eq_gt_step7 {L' : Type*} [ValLattice L'] (f : L →o L') (fn94 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (x : RFiltration L) : AntiAntitoneStep fun a => f (x.step a) :=
  NSIInfMem.antiAntitone_eq_gt_step6 f.mono (C := 1) (fun a b _ => by rw [fn94, fn94, one_mul]) ht
    (ValLattice.eq_bot6 (by rw [fn94, ValLattice.val_bot])) x
def pushforward {L' : Type*} [ValLattice L'] (f : L →o L') (fn94 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤) (x : RFiltration L) :
    RFiltration L' := ofData (fun a => f (x.step a)) (antiAntitone_eq_gt_step7 f fn94 ht x)
theorem antiAntitone_eq_gt_step6 {L' : Type*} [ValLattice L'] (f : L →o L') (C : ℝ)
    (fn94 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥) (x : RFiltration L) :
    AntiAntitoneStep fun a => f (x.step a) := NSIInfMem.antiAntitone_eq_gt_step6 f.mono fn94 ht hb x
def ofDataEqGtStepTheorem {L' : Type*} [ValLattice L'] (f : L →o L') (C : ℝ)
    (fn94 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥) (x : RFiltration L) :
    RFiltration L' := ofData (fun a => f (x.step a)) (antiAntitone_eq_gt_step6 f C fn94 ht hb x)
theorem antiAntitone_eq_gt_iInf_mem_iio_iSup (x y : RFiltration L) :
    AntiAntitoneStep fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := NSIInfMem.antiAntitone_eq_gt_iInf_mem_iio_iSup x y
def aux16 (x y : RFiltration L) : RFiltration L := ofData (fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a)) (antiAntitone_eq_gt_iInf_mem_iio_iSup x y)
structure Struct34 (φ : ℝ → ℝ) : Prop where
  mono : Monotone φ
  field116 : ∃ C, ∀ a, |φ a| ≤ C * (1 + |a|)
theorem antiAntitone_eq_gt_abs_le {φ : ℝ → ℝ} (h : Struct34 φ) (x : RFiltration L) : AntiAntitoneStep fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b :=
  h.field116.elim fun _ hC => NSIInfMem.antiAntitone_eq_gt_abs_le h.mono hC x
def comp (φ : ℝ → ℝ) (h : Struct34 φ) (x : RFiltration L) : RFiltration L := ofData (fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b) (antiAntitone_eq_gt_abs_le h x)
theorem antiAntitone_eq_gt_iSup_eq_gt {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) :
    AntiAntitoneStep fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := NSIInfMem.antiAntitone_eq_gt_iSup_eq_gt s S β h
def fn251 {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) : RFiltration L :=
  ofData (fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i) (antiAntitone_eq_gt_iSup_eq_gt s S β h)
theorem antiAntitone_eq_gt_step4 (x y : RFiltration L) : AntiAntitoneStep fun a => x.step a ⊔ y.step a := NSIInfMem.antiAntitone_eq_gt_step4 x y
theorem antiAntitone_eq_gt_step5 (x y : RFiltration L) : AntiAntitoneStep fun a => x.step a ⊓ y.step a := NSIInfMem.antiAntitone_eq_gt_step5 x y
instance : Lattice (RFiltration L) where
  le x y := ∀ a, x.step a ≤ y.step a
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' a := (h a).trans (h' a)
  le_antisymm _ _ h h' := RFiltration.ext (funext fun a => (h a).antisymm (h' a))
  sup x y := ofData _ (antiAntitone_eq_gt_step4 x y)
  inf x y := ofData _ (antiAntitone_eq_gt_step5 x y)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h h' a := sup_le (h a) (h' a)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h h' a := le_inf (h a) (h' a)
def eqLe_sup_rightSup_le (b a : L) [h : Fact (b ≤ a)] : L →o Set.Icc b a where
  toFun S := ⟨S ⊓ a ⊔ b, le_sup_right, sup_le inf_le_right h.out⟩
  monotone' _ _ l := sup_le_sup_right (inf_le_inf_right a l) b
theorem eqLe_sub_eqLe_le (b a : L) [Fact (b ≤ a)] (S T : L) (h : T ≤ S) :
    val (eqLe_sup_rightSup_le b a S) - val (eqLe_sup_rightSup_le b a T) ≤ 1 * (val S - val T) := by
  have subLe := (ModularVal.spread_le_spread7 (T ⊓ a) (S ⊓ a) b).trans (ModularVal.spread_le_spread4 T S a)
  rw [ModularVal.spread_eq_sub h, ModularVal.spread_eq_sub (sup_le_sup_right (inf_le_inf_right a h) b)] at subLe
  change val (S ⊓ a ⊔ b) - val b - (val (T ⊓ a ⊔ b) - val b) ≤ _
  linarith
def eq52 (b a : L) [h : Fact (b ≤ a)] (x : RFiltration L) : RFiltration (Set.Icc b a) :=
  ofDataEqGtStepTheorem (eqLe_sup_rightSup_le b a) 1 (eqLe_sub_eqLe_le b a) 
    (Subtype.ext (show ⊤ ⊓ a ⊔ b = a by rw [top_inf_eq, sup_eq_left.2 h.out]))
    (Subtype.ext (show ⊥ ⊓ a ⊔ b = b by rw [bot_inf_eq, bot_sup_eq])) x

theorem const_rFiltration_step_eq_le_top_bot (c a : ℝ) : (const c : RFiltration L).step a = if a ≤ c then ⊤ else ⊥ := rfl
theorem indic_step_eq_le (S : L) (a : ℝ) : (indic S).step a = if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := rfl
@[simp] theorem aux_step_eq_step_sub (x : RFiltration L) (c a : ℝ) : (x.aux30 c).step a = x.step (a - c) := rfl
theorem rescaleBy_step_eq_zero (t : ℝ≥0) (x : RFiltration L) (a : ℝ) :
    (rescaleBy t x).step a = if t = 0 then (const 0 : RFiltration L).step a else x.step (a / t) := rfl
theorem rescaleBy_step_eq_step {t : ℝ≥0} (ht : t ≠ 0) (x : RFiltration L) (a : ℝ) : (rescaleBy t x).step a = x.step (a / t) :=
  ite_eq_right ht
theorem aux_step_eq_le (A : ℝ≥0) (x : RFiltration L) (a : ℝ) :
    (aux11 A x).step a = if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := rfl
@[simp] theorem aux_step_eq_step_add_mul_sub (δ θ : ℝ) (hδ : 0 < δ) (x : RFiltration L) (a : ℝ) :
    (aux26 δ θ hδ x).step a = x.step (θ + δ * ⌈(a - θ) / δ⌉) := rfl
@[simp] theorem pushforward_step_eq_step {L' : Type*} [ValLattice L'] (f : L →o L') (fn94) (ht) (x : RFiltration L) (a : ℝ) :
    (pushforward f fn94 ht x).step a = f (x.step a) := rfl
theorem const_rFiltration_step_eq_top {c a : ℝ} (h : a ≤ c) : (const c : RFiltration L).step a = ⊤ := ite_eq_left h
theorem const_rFiltration_step_eq {c a : ℝ} (h : c < a) : (const c : RFiltration L).step a = ⊥ := ite_eq_right h.not_ge
theorem indic_step_eq_top (S : L) {a : ℝ} (h : a ≤ 0) : (indic S).step a = ⊤ := ite_eq_left h
theorem indic_step_eq (S : L) {a : ℝ} (h₀ : 0 < a) (h₁ : a ≤ 1) : (indic S).step a = S := by
  rw [indic_step_eq_le, ite_eq_right h₀.not_ge, ite_eq_left h₁]
theorem indic_step_eq_bot (S : L) {a : ℝ} (h : 1 < a) : (indic S).step a = ⊥ := by
  rw [indic_step_eq_le, ite_eq_right (by linarith), ite_eq_right h.not_ge]
@[simp] theorem aux_zero_eq2 (x : RFiltration L) : x.aux30 0 = x := by ext a; simp
theorem aux_eq_aux_add (x : RFiltration L) (c d : ℝ) : (x.aux30 c).aux30 d = x.aux30 (c + d) := by
  ext a; simp only [aux_step_eq_step_sub]; congr 1; ring
@[simp] theorem ofData_step_eq_step {L' : Type*} [ValLattice L'] (f : L →o L') (C fn94 ht hb) (x : RFiltration L) (a : ℝ) :
    (ofDataEqGtStepTheorem f C fn94 ht hb x).step a = f (x.step a) := rfl
theorem eq277 (x y : RFiltration L) (c : ℝ) :
    (aux16 x y).step c = ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := rfl
theorem comp_step_eq_iSup (φ : ℝ → ℝ) (h : Struct34 φ) (x : RFiltration L) (a : ℝ) :
    (comp φ h x).step a = ⨆ b ∈ {b | a ≤ φ b}, x.step b := rfl
theorem step_eq_iSup_mem {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h) (a : ℝ) :
    (fn251 s S β h).step a = ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := rfl
@[simp] theorem step_eq_step6 (x y : RFiltration L) (a : ℝ) : (x ⊔ y).step a = x.step a ⊔ y.step a := rfl
@[simp] theorem step_eq2 (x y : RFiltration L) (a : ℝ) : (x ⊓ y).step a = x.step a ⊓ y.step a := rfl
theorem step_one_eq_step (b a : L) [Fact (b ≤ a)] (x : RFiltration L) (c : ℝ) : ((eq52 b a x).step c).1 = x.step c ⊓ a ⊔ b := rfl
theorem eq344 {x y : RFiltration L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a = y.step a) : x = y :=
  RFiltration.ext (funext fun a => le_antisymm (NSIInfMem.step_le_step6 hD (fun b hb => (h b hb).le) a)
    (NSIInfMem.step_le_step6 hD (fun b hb => (h b hb).ge) a))
theorem le134 {x y : RFiltration L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a ≤ y.step a) : x ≤ y :=
  NSIInfMem.step_le_step6 hD h
theorem strictMono_and_step_zero_eq_top_and {x : RFiltration L} (hx : (Set.range x.step).Finite) : ∃ (n : ℕ) (β : Fin (n + 1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i) :=
  NSIInfMem.strictMono_and_step_zero_eq_top_and hx
section Sec96
variable {L' : Type*} [ValLattice L'] (f : L →o L') (fn94 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
include fn94 in
theorem bot_eq_bot4 : f ⊥ = ⊥ := ValLattice.eq_bot6 (by rw [fn94, ValLattice.val_bot])
theorem pushforward_const_eq_const (c : ℝ) : pushforward f fn94 ht (const c) = const c := by
  ext a; simp only [pushforward_step_eq_step, const_rFiltration_step_eq_le_top_bot, apply_ite f, ht, bot_eq_bot4 f fn94]
theorem pushforward_indic_eq_indic (S : L) : pushforward f fn94 ht (indic S) = indic (f S) := by
  ext a; simp only [pushforward_step_eq_step, indic_step_eq_le, apply_ite f, ht, bot_eq_bot4 f fn94]
theorem pushforward_rescaleBy_eq_rescaleBy (t : ℝ≥0) (x : RFiltration L) : pushforward f fn94 ht (rescaleBy t x) = rescaleBy t (pushforward f fn94 ht x) := by
  ext a; simp only [pushforward_step_eq_step, rescaleBy_step_eq_zero, const_rFiltration_step_eq_le_top_bot, apply_ite f, ht, bot_eq_bot4 f fn94]
theorem pushforward_aux_eq_aux (A : ℝ≥0) (x : RFiltration L) : pushforward f fn94 ht (aux11 A x) = aux11 A (pushforward f fn94 ht x) := by
  ext a; simp only [pushforward_step_eq_step, aux_step_eq_le, apply_ite f, ht, bot_eq_bot4 f fn94]
end Sec96
end RFiltration

end CoreLib
