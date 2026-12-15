module

public import Arithmetic.CoreLib.Networks.AbsEqVariable

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSEq7
variable {B A A' : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  {R : Set Plane} {G : ℝ} {F : Flat} {ψ : ImpFintypeDecidableEq R B G}

theorem eq_eq_mul (F : Flat) (y : A → Plane) : F.g y = mul6 (Set.range y) := by
  rw [← halfPerimeter_eq_mul_range2]
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [ImpZeroImp.g, F.impFintypeDecidableEqFintypeImp _ _ fun u => hA.elim u, zero_div, Subsingleton.elim y fun _ => 0, halfPerimeter_eq_gt_eq_zero]
  · exact F.eq_halfPerimeter y

theorem le112 (ψ : ImpFintypeDecidableEq R B G) (b : B) {pos : A → R} {pos' : A' → R} (h : Set.range pos ⊆ Set.range pos') :
    ψ.I b pos ≤ ψ.I b pos' := by
  choose f hf using fun a => h ⟨a, rfl⟩
  have := ψ.comp_le b pos' f
  rwa [show pos' ∘ f = pos from funext hf] at this

section
variable (hG : 0 < G) (h : ψ.ImpFintypeDecidableEqFintypeImp F.toImpZeroImp Subtype.val id)
include hG h

private theorem le_add_mul_insert [Nonempty A] (b : B) (pos : A → R) (q : R) {pos' : A' → R}
    (hp : Set.range pos' ⊆ insert q (Set.range pos)) :
    ψ.I b pos' ≤ ψ.I b pos +
      (mul6 (Subtype.val '' insert q (Set.range pos)) - mul6 (Subtype.val '' Set.range pos)) := by
  have ht := ψ.option_eq_gt_elim_le_add_option hG (F := F.toImpZeroImp.pullback Subtype.val) (fun T y => h T y) b pos q
  have hr : Set.range (fun o : Option A => o.elim q pos) = insert q (Set.range pos) := by
    ext p
    simp [Option.exists, eq_comm]
  rw [ImpZeroImp.pullback_eq_comp, ImpZeroImp.pullback_eq_comp, eq_eq_mul, eq_eq_mul, Set.range_comp, Set.range_comp, hr] at ht
  exact (le112 ψ b (hp.trans hr.ge)).trans ht

private theorem pos_le_add_mul [Nonempty A'] (b : B) (pos' : A' → R) (Z : Finset R) :
    ∀ (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), Set.range pos ⊆ Set.range pos' ∪ Z →
      ψ.I b pos ≤ ψ.I b pos' + (mul6 (Subtype.val '' (Set.range pos' ∪ Z)) - mul6 (Subtype.val '' Set.range pos')) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro A _ _ pos hp
    simpa using le112 ψ b (by simpa using hp)
  | insert q Z _ ih =>
    intro A _ _ pos hp
    let f3 : A' ⊕ Z → R := Sum.elim pos' Subtype.val
    have hr : Set.range f3 = Set.range pos' ∪ Z := by
      rw [Set.Sum.elim_range, Subtype.range_val]
    rw [coe_insert, Set.union_insert] at hp ⊢
    have h1 := le_add_mul_insert hG h b f3 q (hr ▸ hp)
    have h2 := ih _ f3 hr.le
    rw [hr] at h1
    linarith

theorem le_mul_add_sub [Nonempty A'] (b : B) {K : Set Plane} (hK : Bornology.IsBounded K) (pos : A → R)
    (hp : ∀ a, (pos a : Plane) ∈ K) (pos' : A' → R) (hp' : ∀ a, (pos' a : Plane) ∈ K) :
    ψ.I b pos ≤ mul6 K + (ψ.I b pos' - mul6 (Set.range (Subtype.val ∘ pos'))) := by
  classical
  have h1 := pos_le_add_mul hG h b pos' (univ.image pos) A pos (by simp)
  have h2 : mul6 (Subtype.val '' (Set.range pos' ∪ (univ.image pos : Finset R))) ≤ mul6 K := by
    refine mul_le_mul10 ?_ hK
    rintro _ ⟨p, ⟨a, rfl⟩ | hp₀, rfl⟩
    · exact hp' a
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hp₀
      exact hp a
  rw [Set.range_comp]
  linarith

theorem le_add_card_mul (b : B) (pos pos' : A → R) {δ : ℝ} (hd : ∀ a, dist (pos a : Plane) (pos' a) ≤ δ) :
    ψ.I b pos ≤ ψ.I b pos' + Fintype.card A * δ := by
  have hm := ψ.le_add_sum hG (F := F.toImpZeroImp.pullback Subtype.val) (fun T y => h T y) b pos' pos
  refine hm.trans (add_le_add le_rfl ?_)
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun a _ => ?_
  rw [ImpZeroImp.pullback_eq, F.eqDist, dist_comm]
  exact hd a
end

end CoreLib.Networks.NSEq7
