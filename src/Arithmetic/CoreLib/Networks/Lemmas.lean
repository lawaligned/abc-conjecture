module

public import Arithmetic.CoreLib.Networks.Lemmas8
import Arithmetic.CoreLib.Networks.LeEqGtConvexHull

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem fn43 (F : Flat) [Nonempty V] {T : fn2 B Z W V X} (h0 : T ≠ 0) (y : V → Plane) (s : ℝ)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → Plane), Function.Surjective node →
      s + (∑ b, mul6 (absEqVariable node pos b)) * Real.log (Fintype.card W) ≤
        F.val (defSumLogStruct (T.sumImpSum node) (Sum.elim y pos)))
    {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ (T.powerOf ν).fn39 u θ ≠ 0 ∧
      ν * (s - ε) ≤ F.val (defSumLogStruct ((T.powerOf ν).fn39 u θ) y) := by
  rcases (zero_le_halfPerimeter y).lt_or_eq with hy | hy
  · obtain ⟨ν, hν, u, θ, hθ, h6, x2⟩ := eq_zero_or_eq_one_and_powerOf F h0 hy hε
    refine ⟨ν, hν, u, θ, hθ, h6, le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg ν)) x2⟩
    linarith [NSAbsEqFinite.le_eq_gt_convexHull F h0 hy h]
  obtain ⟨p, rfl⟩ : ∃ p, y = fun _ => p := by
    refine ⟨y (Classical.arbitrary V), funext fun v => dist_le_zero.1 ?_⟩
    rw [hy, halfPerimeter_eq_mul_range2]
    exact dist_le_mul3 (Set.finite_range y).isBounded ⟨_, rfl⟩ ⟨_, rfl⟩
  have hs := h B id (fun _ => p) Function.surjective_id
  have h8 : ∀ b : B, absEqVariable id (fun _ => p) b = {p} := fun b =>
    Set.Nonempty.image_const (s := {a | id a = b}) ⟨b, rfl⟩ p
  rw [F.impFintypeDecidableEqFintypeImp _ _ (by rintro (_ | _) (_ | _) <;> rfl)] at hs
  simp only [h8, mul_eq_zero19, sum_const_zero, zero_mul, add_zero] at hs
  obtain ⟨u, θ, hθ, h6⟩ := NSAbsEqFinite.eq_zero_or_eq (NSAbsEqFinite.powerOf_ne_zero h0 1)
  exact ⟨1, one_pos, u, θ, hθ, h6, le_trans (by simp only [Nat.cast_one]; linarith) (F.zero_le29 _)⟩

end CoreLib.Networks
