module

public import Arithmetic.CoreLib.ModP.IffTendstoGeZero
public import Arithmetic.CoreLib.MetricCone.BigSumMem

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone
variable {K : Type} [Field K] {M : FinSystem.{0} K}

inductive Span (S : M.F → M.F → Prop) : M.F → M.F → Prop
  | gen {x y} : S x y → Span S x y
  | zero : Span S 0 0
  | smul (c : ℝ≥0) {x y} : Span S x y → Span S (c • x) (c • y)
  | box {x y x' y'} : Span S x y → Span S x' y' → Span S (x ⊞₂ x') (y ⊞₂ y')

structure OppositeFlatZeroMem (Ξ f3 : M.F) (ℬ : Set M.F) (S : M.F → M.F → Prop) : Prop where
  opposite2 : RFiltration.Opposite Ξ f3
  flat : ZeroMemSmulGeZero ℬ
  pred5 : ∀ y ∈ ℬ, RFiltration.Pred64 Ξ f3 y
  mem : ∀ x y, S x y → y ∈ ℬ
  imp2 : ∀ x y, S x y → Eq7 Ξ x y
  ge : ∀ x y x' y', S x y → S x' y' → inner_ y y' ≤ inner_ x x'

variable {Ξ f3 : M.F} {ℬ : Set M.F} {S : M.F → M.F → Prop} {x y x' y' : M.F}

theorem Span.bigSum {σ : Type} {s : Finset σ} {u v : σ → M.F} (h : ∀ i ∈ s, Span S (u i) (v i)) :
    Span S (bigSum s u) (bigSum s v) := by
  have list : ∀ l : List σ, (∀ i ∈ l, Span S (u i) (v i)) →
      Span S ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) := fun l hl => by
    induction l with
    | nil => exact .zero
    | cons a l ih => exact .box (hl a List.mem_cons_self) (ih fun i hi => hl i (List.mem_cons_of_mem a hi))
  exact list _ fun i hi => h i (Finset.mem_toList.1 hi)

theorem Span.mem36 {𝒦 : Set M.F} (h6 : ZeroZero 𝒦) (hS : ∀ x y, S x y → x ∈ 𝒦) (h : Span S x y) : x ∈ 𝒦 := by
  induction h with
  | gen h => exact hS _ _ h
  | zero => exact h6.zero
  | smul c _ ih => exact h6.smul c _ ih
  | box _ _ ih ih' => exact h6.box _ ih _ ih'

namespace OppositeFlatZeroMem
variable (G : OppositeFlatZeroMem Ξ f3 ℬ S)
include G

theorem mem10 (h : Span S x y) : y ∈ ℬ := by
  induction h with
  | gen h => exact G.mem _ _ h
  | zero => exact G.flat.zero
  | smul c _ ih => exact G.flat.smul c _ ih
  | box _ _ ih ih' => exact G.flat.box _ ih _ ih'

private theorem inner__le_inner_ {u v : M.F} (fn94 : v ∈ ℬ) (huv : ∀ x y, S x y → inner_ v y ≤ inner_ u x) (h : Span S x y) :
    inner_ v y ≤ inner_ u x := by
  induction h with
  | gen h => exact huv _ _ h
  | zero => simp
  | smul c _ ih => rw [inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2]; exact mul_le_mul_of_nonneg_left ih c.2
  | box h h' ih ih' =>
    rw [G.flat.add _ (G.mem10 h) _ (G.mem10 h') v fn94]
    exact (add_le_add ih ih').trans (inner__add_inner__inner_ _ _ _)

theorem inner__le_inner_2 (h : Span S x y) (h' : Span S x' y') : inner_ y y' ≤ inner_ x x' :=
  G.inner__le_inner_ (G.mem10 h) (fun a b hab => by
    rw [inner__eq_inner_ y, inner__eq_inner_ x]
    exact G.inner__le_inner_ (G.mem a b hab) (fun c d hcd => G.ge a b c d hab hcd) h) h'

theorem aux369 (h : Span S x y) : Eq7 Ξ x y := by
  induction h with
  | gen h => exact G.imp2 _ _ h
  | zero => exact Eq7.aux37 Ξ 0
  | smul c _ ih => exact ih.smul c
  | box h h' ih ih' =>
    exact (inner__le_inner__and_inner__le_inner_ G.opposite2 (G.pred5 _ (G.mem10 h)) (G.pred5 _ (G.mem10 h')) ih ih').2 (G.inner__le_inner_2 h h')

theorem inner__eq_inner_11 (h : Span S x y) (h' : Span S x' y') : inner_ x x' = inner_ y y' :=
  le_antisymm (inner__le_inner__and_inner__le_inner_ G.opposite2 (G.pred5 _ (G.mem10 h)) (G.pred5 _ (G.mem10 h')) (G.aux369 h) (G.aux369 h')).1
    (G.inner__le_inner_2 h h')

theorem eq385 (h : Span S x y) (h' : Span S x' y) : x = x' := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_pow_eq_pow_add, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, G.inner__eq_inner_11 h h, G.inner__eq_inner_11 h' h', G.inner__eq_inner_11 h h']
  ring

theorem zeroMem_abs_exists_span : ZeroMemSmulGeZero {x | ∃ y, Span S x y} where
  zero := ⟨0, .zero⟩
  smul := fun c _ ⟨_, h⟩ => ⟨_, h.smul c⟩
  box := fun _ ⟨_, h⟩ _ ⟨_, h'⟩ => ⟨_, h.box h'⟩
  add := fun _ ⟨_, h⟩ _ ⟨_, h'⟩ _ ⟨_, hz⟩ => by
    rw [G.inner__eq_inner_11 hz (h.box h'), G.inner__eq_inner_11 hz h, G.inner__eq_inner_11 hz h',
      G.flat.add _ (G.mem10 h) _ (G.mem10 h') _ (G.mem10 hz)]
end OppositeFlatZeroMem

end CoreLib.ModP
