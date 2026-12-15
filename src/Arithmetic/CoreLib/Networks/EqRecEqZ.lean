module

public import Arithmetic.CoreLib.Networks.NeImpEqNone

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NS
open Flat (halfPerimeter)

structure ImpImp : Type 1 where
  L : Type
  X : L → Type
  [arg66 : Fintype L]
  [arg59 : DecidableEq L]
  [arg35 : ∀ l, Fintype (X l)]
  d : L → Plane
  wt : ∀ l, X l → ℝ
  blank : ∀ l, X l
  blankEqZero : ∀ l, wt l (blank l) = 0

attribute [instance] ImpImp.arg66 ImpImp.arg59 ImpImp.arg35

inductive NS3 (L : Type) : Type
  | o | z | t
  | fn99 (l : L)
  deriving DecidableEq

namespace NS3
variable {L : Type}

def eq_gt_eq_gt (L : Type) : Option (Option (Option L)) ≃ NS3 L where
  toFun | none => o | some none => z | some (some none) => t | some (some (some l)) => fn99 l
  invFun | o => none | z => some none | t => some (some none) | fn99 l => some (some (some l))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

instance [Fintype L] : Fintype (NS3 L) := Fintype.ofEquiv _ (eq_gt_eq_gt L)

@[to_additive]
theorem prod_eq [Fintype L] {M : Type} [CommMonoid M] (f : NS3 L → M) :
    ∏ v, f v = f o * f z * f t * ∏ l, f (fn99 l) := by
  rw [← (eq_gt_eq_gt L).prod_comp]
  simp only [Fintype.prod_option, mul_assoc]
  rfl

@[reducible] def eq37 (O Z K : Type) (X : L → Type) : NS3 L → Type := NS3.rec O Z K X

def recDefEqGt {O Z K : Type} {X : L → Type} (a : O) (b : Z) (k : K) (x : ∀ l, X l) : ∀ v, eq37 O Z K X v :=
  NS3.rec a b k x

def eqGt7 (O Z K : Type) (X : L → Type) : O × Z × K × (∀ l, X l) ≃ ∀ v, eq37 O Z K X v where
  toFun p := recDefEqGt p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun x := (x o, x z, x t, fun l => x (fn99 l))
  left_inv _ := rfl
  right_inv x := by funext v; cases v <;> rfl

theorem eq_recDef {O Z K : Type} {X : L → Type} (x : ∀ v, eq37 O Z K X v) : ∃ a b k y, x = recDefEqGt a b k y :=
  ⟨_, _, _, _, ((eqGt7 O Z K X).right_inv x).symm⟩

end NS3

def ImpImp.fam (H : ImpImp) (h s : ℝ) : NS3 H.L → Plane := NS3.rec 0 !₂[0, h] !₂[0, s] H.d

structure Struct50 (H : ImpImp) (K : Type) : Type 1 where
  O : Type
  Z : Type
  [arg7 : Fintype O]
  [eqZModInvFun : Fintype Z]
  T : O → Z → K → (∀ l, H.X l) → ℚ
  w : O → ℝ

attribute [instance] Struct50.arg7 Struct50.eqZModInvFun

namespace Struct50
variable {H : ImpImp} {K : Type} [Fintype K]

@[reducible] def eqRecEqZ (A : Struct50 H K) (h s : ℝ) : Network where
  V := NS3 H.L
  X := NS3.eq37 A.O A.Z K H.X
  arg35 := NS3.rec A.arg7 A.eqZModInvFun inferInstance H.arg35
  T x := A.T (x .o) (x .z) (x .t) fun l => x (.fn99 l)
  y := H.fam h s
  wt := NS3.rec A.w (fun _ => 0) (fun _ => 0) H.wt
  field7 := 0

variable {A B C : Struct50 H K} {h s G : ℝ}

theorem eqRec_recDef_eq_add (A : Struct50 H K) (h s : ℝ) (a b k x) :
    (A.eqRecEqZ h s).fn149 (NS3.recDefEqGt a b k x) = A.w a + ∑ l, H.wt l (x l) := by
  have : (A.eqRecEqZ h s).fn149 (NS3.recDefEqGt a b k x) = A.w a + 0 + 0 + ∑ l, H.wt l (x l) + 0 :=
    congrArg (· + (0 : ℝ)) (NS3.sum_eq _)
  simpa using this

theorem eqRec_recDef_blank_eq (A : Struct50 H K) (h s : ℝ) (a b k) : (A.eqRecEqZ h s).fn149 (NS3.recDefEqGt a b k H.blank) = A.w a := by
  simp [eqRec_recDef_eq_add, H.blankEqZero]

def ExistsImpEq (A B : Struct50 H K) : Prop :=
  ∃ (P : A.O → B.O → ℚ) (Q : A.Z → B.Z → ℚ),
    (∀ a b k x, A.T a b k x = ∑ a', ∑ b', P a a' * Q b b' * B.T a' b' k x) ∧ ∀ a a', P a a' ≠ 0 → A.w a ≤ B.w a'

theorem ExistsImpEq.aux23 (hr : A.ExistsImpEq B) (h s : ℝ) : (A.eqRecEqZ h s).Eq16 (B.eqRecEqZ h s) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  let M : NS3 H.L → (∀ v, (A.eqRecEqZ h s).X v) → (∀ v, (B.eqRecEqZ h s).X v) → ℚ := fun v x x' =>
    NS3.rec (P (x .o) (x' .o)) (Q (x .z) (x' .z)) (if x' .t = x .t then 1 else 0)
      (fun l => if x' (.fn99 l) = x (.fn99 l) then 1 else 0) v
  have key : ∀ a b k x a' b' k' x', ∏ v, M v (NS3.recDefEqGt a b k x) (NS3.recDefEqGt a' b' k' x') =
      if k' = k ∧ x' = x then P a a' * Q b b' else 0 := fun a b k x a' b' k' x' => by
    rw [NS3.prod_eq]
    change P a a' * Q b b' * (if k' = k then 1 else 0) * ∏ l, (if x' l = x l then (1 : ℚ) else 0) = _
    rw [prod_ite_zero]
    by_cases hk : k' = k <;> simp [hk, funext_iff]
  refine Network.Pred28.aux23 (pred12 (H.fam h s) M ?_ ?_ ?_)
  · rintro (_ | _ | _ | l) x₁ x₂ x₁' x₂' e e'
    · simp only [M, e .o rfl, e' .o rfl]
    · simp only [M, e .z rfl, e' .z rfl]
    · simp only [M, e .t rfl, e' .t rfl]
    · simp only [M, e (.fn99 l) rfl, e' (.fn99 l) rfl]
  · intro x
    obtain ⟨a, b, k, x, rfl⟩ := NS3.eq_recDef x
    refine (hT a b k x).trans (Eq.trans ?_ (@Equiv.sum_comp _ _ _ _ (_) _ (NS3.eqGt7 B.O B.Z K H.X) _))
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => ?_
    change _ = ∑ k', ∑ x', (∏ v, M v (NS3.recDefEqGt a b k x) (NS3.recDefEqGt a' b' k' x')) * B.T a' b' k' x'
    simp [key, ite_and]
  · intro x x' _ h1
    obtain ⟨a, b, k, x, rfl⟩ := NS3.eq_recDef x
    obtain ⟨a', b', k', x', rfl⟩ := NS3.eq_recDef x'
    rw [key] at h1
    obtain ⟨⟨rfl, rfl⟩, h2⟩ := ite_ne_right_iff.1 h1
    rw [eqRec_recDef_eq_add, eqRec_recDef_eq_add]
    exact add_le_add_left (hw _ _ (left_ne_zero_of_mul h2)) _

omit [Fintype K] in
theorem ExistsImpEq.existsImp (f : A.O → B.O) (g : A.Z → B.Z) (hT : ∀ a b, A.T a b = B.T (f a) (g b))
    (hw : ∀ a, A.w a ≤ B.w (f a)) : A.ExistsImpEq B := by
  classical
  refine ⟨fun a a' => if a' = f a then 1 else 0, fun b b' => if b' = g b then 1 else 0, fun a b k x => ?_,
    fun a a' h => ?_⟩
  · simp [hT, ite_mul]
  · rw [(ite_ne_right_iff.1 h).1]
    exact hw a

@[reducible] def add (A B : Struct50 H K) : Struct50 H K where
  O := A.O ⊕ B.O
  Z := A.Z ⊕ B.Z
  T | .inl a, .inl b => A.T a b
    | .inr a, .inr b => B.T a b
    | _, _ => 0
  w := Sum.elim A.w B.w

@[inherit_doc] scoped infixr:65 " ⊞ " => Struct50.add

omit [Fintype K] in
theorem ExistsImpEq.aux103 (hr : A.ExistsImpEq B) (C : Struct50 H K) : (A ⊞ C).ExistsImpEq (B ⊞ C) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  refine ⟨Sum.elim (fun a => Sum.elim (P a) 0) fun c => Sum.elim 0 fun c' => if c' = c then 1 else 0,
    Sum.elim (fun b => Sum.elim (Q b) 0) fun c => Sum.elim 0 fun c' => if c' = c then 1 else 0, ?_, ?_⟩
  · intro a b k x
    simp only [Fintype.sum_sum_type]
    rcases a with a | a <;> rcases b with b | b <;> simp [hT]
  · rintro (a | a) (a' | a') h
    · exact hw a a' h
    · exact absurd rfl h
    · exact absurd rfl h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl

omit [Fintype K] in
theorem existsImp11 (A B : Struct50 H K) : (A ⊞ B).ExistsImpEq (B ⊞ A) :=
  .existsImp Sum.swap Sum.swap (by rintro (_ | _) (_ | _) <;> rfl) (by rintro (_ | _) <;> exact le_rfl)

omit [Fintype K] in
theorem existsImp5 (A B C : Struct50 H K) : ((A ⊞ B) ⊞ C).ExistsImpEq (A ⊞ B ⊞ C) :=
  .existsImp (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) (by rintro ((_ | _) | _) ((_ | _) | _) <;> rfl)
    (by rintro ((_ | _) | _) <;> exact le_rfl)

omit [Fintype K] in
theorem existsImp6 (A B C : Struct50 H K) : (A ⊞ B ⊞ C).ExistsImpEq ((A ⊞ B) ⊞ C) :=
  .existsImp (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm (by rintro (_ | _ | _) (_ | _ | _) <;> rfl)
    (by rintro (_ | _ | _) <;> exact le_rfl)

omit [Fintype K] in
theorem aux311 (A B : Struct50 H K) : A.ExistsImpEq (A ⊞ B) := .existsImp .inl .inl (fun _ _ => rfl) fun _ => le_rfl

end Struct50
end CoreLib.Networks.NS
