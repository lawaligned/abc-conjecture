module

public import Arithmetic.CoreLib.Networks.Paired

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSEq4

variable {A B ι κ : Type}

structure OneEqOneZeroNe (e : LabelledNetwork A) (ψ : A → ∀ l, e.X l) : Prop where
  one : ∀ ω, e.T ω (ψ ω) = 1
  zero : ∀ ω x, x ≠ ψ ω → e.T ω x = 0
  wt : ∀ l x, e.wt l x = 0

def push (e : LabelledNetwork B) (φ : B → A) : LabelledNetwork A := { e with T := Function.extend φ e.T 0 }

private theorem eq_field {e : LabelledNetwork A} (h : ∀ l x, e.wt l x = 0) (x : ∀ l, e.X l) : e.fn149 x = e.field7 := by
  simp [LabelledNetwork.fn149, h]

open Classical in
private def eqInsertZero (e : LabelledNetwork B) (e' : LabelledNetwork A) (ψ : B → ∀ l, e.X l) (ψ' : B → ∀ l, e'.X l) :
    FintypePlaceImp ℚ e.X e'.X e.d e'.d where
  Z := (insert 0 (univ.image e.d ∪ univ.image e'.d) : Finset Plane)
  place z := z
  p l := ⟨e.d l, by simp⟩
  p' l := ⟨e'.d l, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ β, (∀ l, e.d l = z → x l = ψ β l) ∧ ∀ l, e'.d l = z → x' l = ψ' β l then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun β => and_congr (forall₂_congr fun l hl => ?_)
      (forall₂_congr fun l hl => ?_)) rfl rfl
    · rw [h l (Subtype.ext hl)]
    · rw [h' l (Subtype.ext hl)]

theorem push2 {e : LabelledNetwork B} {e' : LabelledNetwork A} {φ : B → A} (hφ : Function.Injective φ) {ψ : B → ∀ l, e.X l}
    (he : OneEqOneZeroNe e ψ) (ψ' : B → ∀ l, e'.X l) (hwt : ∀ l x, e'.wt l x = 0) (h8 : ∀ β, e'.T (φ β) (ψ' β) = 1)
    (h9 : ∀ α x' β₀, e'.T α x' ≠ 0 → (∀ l, e'.d l = 0 → x' l = ψ' β₀ l) → ∃ β, α = φ β ∧ x' = ψ' β)
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (h6 : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.field7 ≤ e'.field7) : (push e φ).Eq16 e' := by
  classical
  refine Relation.ReflTransGen.single ⟨hd, eqInsertZero e e' ψ ψ', fun α x => ?_, fun _ x x' _ _ => ?_⟩
  · have key : ∀ x', (∏ z, (eqInsertZero e e' ψ ψ').A z x x') * e'.T α x' ≠ 0 → ∃ β, α = φ β ∧ x' = ψ' β := by
      intro x' h
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
      have h₀ := prod_ne_zero_iff.1 h₁ ⟨0, mem_insert_self _ _⟩ (mem_univ _)
      obtain ⟨β₀, -, hβ₀⟩ := (ite_ne_right_iff.1 h₀).1
      exact h9 α x' β₀ h₂ hβ₀
    by_cases hα : ∃ β, φ β = α
    · obtain ⟨β, rfl⟩ := hα
      rw [Fintype.sum_eq_single (ψ' β) fun x' hx' => by
        by_contra h
        obtain ⟨β', h₁, h₂⟩ := key x' h
        exact hx' (hφ h₁ ▸ h₂)]
      change Function.extend φ e.T 0 (φ β) x = _
      rw [hφ.extend_apply, h8, mul_one]
      by_cases hx : x = ψ β
      · subst hx
        exact (he.one β).trans (prod_eq_one fun z _ => ite_eq_left ⟨β, fun l _ => rfl, fun _ _ => rfl⟩).symm
      · obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
        refine (he.zero β x hx).trans
          (prod_eq_zero (mem_univ ((eqInsertZero e e' ψ ψ').p l)) (ite_eq_right ?_)).symm
        rintro ⟨β', h₁, h₂⟩
        exact hl ((h₁ l rfl).trans (h6 l β β' h₂).symm)
    · change Function.extend φ e.T 0 α x = _
      rw [Function.extend_apply' _ _ _ hα]
      refine (sum_eq_zero fun x' _ => ?_).symm
      by_contra h
      obtain ⟨β, h₁, -⟩ := key x' h
      exact hα ⟨β, h₁.symm⟩
  · rw [eq_field (e := push e φ) he.wt, eq_field hwt]
    exact hw

theorem push_eq2 (e : LabelledNetwork A) : push e id = e := by
  unfold push
  rw [Function.extend_id]

theorem OneEqOneZeroNe.eq322 {e : LabelledNetwork A} {ψ} (h : OneEqOneZeroNe e ψ) {ω x} (hx : e.T ω x ≠ 0) : x = ψ ω :=
  by_contra fun H => hx (h.zero ω x H)

theorem aux430 {e e' : LabelledNetwork A} {ψ ψ'} (he : OneEqOneZeroNe e ψ) (o1 : OneEqOneZeroNe e' ψ')
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (h6 : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.field7 ≤ e'.field7) : e.Eq16 e' := by
  have := push2 Function.injective_id he ψ' o1.wt o1.one
    (fun α _ _ h _ => ⟨α, rfl, o1.eq322 h⟩) hd h6 hw
  rwa [push_eq2] at this

namespace OneEqOneZeroNe
variable {e : LabelledNetwork A} {ψ : A → ∀ l, e.X l} {e' : LabelledNetwork B} {ψ' : B → ∀ l, e'.X l}

theorem eqEq8 (A : Type) [Fintype A] : OneEqOneZeroNe (LabelledNetwork.eqEq8 A) fun ω _ => ω where
  one _ := by classical exact ite_eq_left rfl
  zero _ _ h := by classical exact ite_eq_right fun H => h (funext fun _ => H)
  wt _ _ := rfl

theorem up (h : OneEqOneZeroNe e ψ) (c : ℝ) : OneEqOneZeroNe (e.up c) ψ := ⟨h.one, h.zero, h.wt⟩
theorem aux27 (h : OneEqOneZeroNe e ψ) : OneEqOneZeroNe e.aux27 ψ := ⟨h.one, h.zero, h.wt⟩
theorem rescaleBy (h : OneEqOneZeroNe e ψ) (t : ℝ) : OneEqOneZeroNe (e.rescaleBy t) ψ :=
  ⟨h.one, h.zero, fun l x => (congrArg (t * ·) (h.wt l x)).trans (mul_zero t)⟩
theorem pullback (h : OneEqOneZeroNe e ψ) (f : B → A) : OneEqOneZeroNe (e.pullback f) fun β => ψ (f β) :=
  ⟨fun _ => h.one _, fun _ => h.zero _, h.wt⟩

theorem mul (h : OneEqOneZeroNe e ψ) (h' : OneEqOneZeroNe e' ψ') :
    OneEqOneZeroNe (e.mul e') fun ω => Sum.rec (ψ ω.1) (ψ' ω.2) where
  one ω := (congrArg₂ (· * ·) (h.one ω.1) (h'.one ω.2)).trans (mul_one 1)
  zero ω x hx := by
    by_contra H
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 H
    refine hx (funext ?_)
    rintro (l | l)
    exacts [congrFun (h.eq322 h₁) l, congrFun (h'.eq322 h₂) l]
  wt := by
    rintro (l | l) x
    exacts [h.wt l x, h'.wt l x]

theorem piProd {P : Type} [Fintype P] {A : P → Type} {e : ∀ p, LabelledNetwork (A p)} {ψ : ∀ p, A p → ∀ l, (e p).X l}
    (h : ∀ p, OneEqOneZeroNe (e p) (ψ p)) : OneEqOneZeroNe (LabelledNetwork.piProd e) fun ω l => ψ l.1 (ω l.1) l.2 where
  one ω := prod_eq_one fun p _ => (h p).one _
  zero ω x hx := by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
    exact prod_eq_zero (mem_univ l.1) ((h l.1).zero _ _ fun H => hl (congrFun H l.2))
  wt l x := (h l.1).wt l.2 x

end OneEqOneZeroNe

private theorem eq_gt_push_eq2 (a : ι → LabelledNetwork B) [Fintype ι] {φ : B → A} (hφ : Function.Injective φ) (i : ι) (β : B) :
    (LabelledNetwork.fn170 fun i => push (a i) φ).T (i, φ β) = (LabelledNetwork.fn170 a).T (i, β) := by
  funext z
  simp only [LabelledNetwork.fn170, push, hφ.extend_apply]

private theorem eq_gt_push_eq (a : ι → LabelledNetwork B) [Fintype ι] {φ : B → A} (i : ι) {α : A} (hα : α ∉ Set.range φ) :
    (LabelledNetwork.fn170 fun i => push (a i) φ).T (i, α) = 0 := by
  funext z
  simp only [LabelledNetwork.fn170, push, Function.extend_apply' _ _ _ hα, Network.impEqNoneSum, Pi.zero_apply, ite_self, sum_const_zero]

theorem eqGt_eq_exp_mul [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat) {φ : B → A}
    (hφ : Function.Injective φ) (s G : ℝ) (b : κ → LabelledNetwork B) (a : ι → LabelledNetwork B) (m : Matrix κ ι ℚ) :
    (eqGt20 s b a m).ex F G = Real.exp (s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)) / G) *
      (eqGt20 s (fun k => push (b k) φ) (fun i => push (a i) φ) m).ex F G := by
  classical
  have hT : (eqGt20 s (fun k => push (b k) φ) (fun i => push (a i) φ) m).T = (eqGt20 s b a m).T := by
    funext z
    simp only [eqGt20, Network.up, eqEqEq, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    refine sum_congr rfl fun k _ => (Fintype.sum_of_injective φ hφ _ _ (fun α hα => ?_) fun β => ?_).symm
    · refine sum_eq_zero fun i _ => mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
      exact congrFun (eq_gt_push_eq b k hα) _
    · simp only [eq_gt_push_eq2 _ hφ]
      rfl
  have h : (eqGt20 s (fun k => push (b k) φ) (fun i => push (a i) φ) m) =
      ((eqGt20 s b a m).eqDefEqField (eqGt20 s (fun k => push (b k) φ) (fun i => push (a i) φ) m).T).up
        (-(s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)))) := by
    simp only [eqGt20, Network.up, Network.eqDefEqField, eqEqEq, LabelledNetwork.fn170, push]
    congr 1
    ring
  rw [h, hT, Network.eq_exp_div_mul, ← mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, one_mul]
  rfl

end CoreLib.Networks.NSEq4
