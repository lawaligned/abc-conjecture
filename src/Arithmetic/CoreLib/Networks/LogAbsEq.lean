module

public import Arithmetic.CoreLib.Networks.LogAbsExists
public import Arithmetic.CoreLib.Networks.ExistsSmulOmit

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace CoreLib.Networks.NSFn3
open Flat (halfPerimeter)
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

abbrev NeZeroImp (T : (∀ v, X v) → ℚ) : Type := {x // T x ≠ 0}

def fn22 (T : (∀ v, X v) → ℚ) (x : NeZeroImp T) : ℚ := T x.1

def fn203 (T : (∀ v, X v) → ℚ) (v : V) : Setoid (NeZeroImp T) := Setoid.ker fun x => x.1 v

variable {T : (∀ v, X v) → ℚ}

theorem nonempty_neZero (hT : T ≠ 0) : Nonempty (NeZeroImp T) :=
  let ⟨x, hx⟩ := Function.ne_iff.1 hT; ⟨⟨x, hx⟩⟩

theorem ne_zero22 (hT : T ≠ 0) : fn22 T ≠ 0 :=
  let ⟨x, hx⟩ := Function.ne_iff.1 hT; Function.ne_iff.2 ⟨⟨x, hx⟩, hx⟩

theorem eq239 {x x' : NeZeroImp T} (h : ∀ v, fn203 T v x x') : x = x' := Subtype.ext (funext h)

private theorem eqEq_eq_gt_one {P : Type} [Fintype P] (π : P → V) :
    (eqEq21 (fn22 T) fun p x => x.1 (π p)) = eqEq21 T fun p x => x (π p) := by
  classical
  funext z
  rw [eqEq21, eqEq21, ← sum_filter_of_ne (s := univ) (p := fun x => T x ≠ 0) fun x _ hx h0 => hx (by simp [h0])]
  rw [sum_subtype (p := fun x => T x ≠ 0) (F := inferInstance) _ fun x => by simp]
  rfl

variable (G : Flat)

theorem defSum_eq_eqGt [Nonempty V] (y : V → Plane) : G.val (defSumLogStruct T y) = eqGtDefImpSetoid G (fn22 T) y (fn203 T) := by
  have h : (eqEq21 T fun v x => x v) = T := funext fun z => by
    rw [eqEq21, sum_eq_single z (fun x _ hx => ite_eq_right fun hz => hx (funext hz).symm) (by simp)]
    simp
  conv_lhs => rw [← h, ← eqEq_eq_gt_one fun v => v, defSum_eqEq_eq_eqGt]
  rfl

theorem defSum_sumEq_eq_eqGt [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (y : V × A → Plane) :
    G.val (defSumLogStruct (sumEqOne T A) y) = eqGtDefImpSetoid G (fn22 T) y fun p => fn203 T p.1 := by
  have h : sumEqOne T A = eqEq21 T fun p x => x p.1 := funext fun z => sum_congr rfl fun x _ => ite_eq_ite Iff.rfl
  rw [h, ← eqEq_eq_gt_one Prod.fst, defSum_eqEq_eq_eqGt]
  rfl

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem logAbs_eq (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : logAbsExists T v = fn190 (fn203 T v) := by
  classical
  rw [logAbsExists, fn190, fn203, Nat.card_congr (Setoid.quotientKerEquivRange _), ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  congr 2
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp)

@[reducible] def smulEqGt (h : NeZeroLe T ξ Y Γ ρ) : MulAction Γ (NeZeroImp T) where
  smul g x := ⟨fun v => ρ v g (x.1 v), (h.inv g x.1).trans_ne x.2⟩
  one_smul x := Subtype.ext (funext fun v => by change ρ v 1 _ = _; rw [map_one]; rfl)
  mul_smul g g' x := Subtype.ext (funext fun v => by change ρ v (g * g') _ = _; rw [map_mul]; rfl)

theorem inl_false_le_inr (h : NeZeroLe T ξ Y Γ ρ) (e : E) : fn203 T (.inl false) ≤ fn203 T (.inr e) :=
  fun x x' hx => h.aux40 x.1 x'.1 x.2 x'.2 hx e

theorem inr_le_inr (h : NeZeroLe T ξ Y Γ ρ) {e e' : E} (he : ξ e ≤ ξ e') : fn203 T (.inr e) ≤ fn203 T (.inr e') :=
  fun x x' hx => h.chain x.1 x'.1 x.2 x'.2 e e' he hx

theorem letI8 (h : NeZeroLe T ξ Y Γ ρ) (g : Γ) (x : NeZeroImp T) :
    letI := smulEqGt h; fn22 T (g • x) = fn22 T x := h.inv g x.1

theorem letI9 (h : NeZeroLe T ξ Y Γ ρ) (v : Bool ⊕ E) : letI := smulEqGt h; ImpSmulDef Γ (fn203 T v) :=
  fun g _ _ hx => congrArg (ρ v g) hx

theorem letI6 (h : NeZeroLe T ξ Y Γ ρ) (v : Bool ⊕ E) : letI := smulEqGt h; ExistsSmulOmit Γ (fn203 T v) := by
  let := smulEqGt h
  have end' : ∀ s, ExistsSmulOmit Γ (fn203 T (.inl s)) := fun s x x' => h.trans s x.1 x'.1 x.2 x'.2
  rcases v with s | e
  exacts [end' s, (end' false).mono (inl_false_le_inr h e)]

end chain

end CoreLib.Networks.NSFn3
