module

public import Arithmetic.CoreLib.GlobalSystem.DegreeFn
import Arithmetic.CoreLib.NSSmulMul.AbsNegSub

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity GlobalSystem NSSmulMul

theorem nonempty_degreeFn (A : GlobalSystem) : Nonempty (DegreeFn A) := by
  classical
  obtain ⟨f, hG, φ, hφ, h6⟩ := aux108 A
  refine ⟨{
    deg := fun S => if h : A.Struct70 S then f (eqEq6 S h) else 0
    summable := fun t S h => sumPrimes_ne t h
    nonpos := fun S h => ?_
    oplus := fun S S' h h' => ?_
    reindex := fun e S h => ?_
    act := fun g _ _ S h => ?_
    step := fun U hU => ?_
    aux23 := fun g S h hg => ?_
    cut := fun S h => ?_ }⟩
  · have := h6 _ _ (.neg (eqEq6 S h))
    rw [map_neg, hφ] at this
    rw [dite_eq_left h]
    linarith
  · have h₁ := h6 _ _ (.add (eqEq6 S h) (eqEq6 S' h'))
    have h₂ := h6 _ _ (.sub (eqEq6 S h) (eqEq6 S' h'))
    simp only [map_sub, map_add, hφ] at h₁ h₂
    rw [dite_eq_left h, dite_eq_left h', dite_eq_left (struct_aux2 h h'), eqEq_aux_eq_eqEq_add_eqEq h h']
    linarith
  · rw [dite_eq_left h, dite_eq_left (struct_map_sub _ h), eqEq_aux_eq_eqEq e h]
  · rw [dite_eq_left h, dite_eq_left (struct_app g h), ← smul_eqEq_eq_eqEq g h, hG]
  · rw [dite_eq_left (struct56 hU), ← hφ]
    exact h6 _ _ (.step hU)
  · have := h6 _ _ (.aux23 hg h)
    rw [map_sub, hφ, hφ] at this
    rw [dite_eq_left h, dite_eq_left (struct_map_sub _ h)]
    linarith
  · have := h6 _ _ (.cut h)
    rw [map_sub, map_add, hφ, hφ, hφ] at this
    rw [dite_eq_left h, dite_eq_left (struct_map_sub _ h), dite_eq_left (struct_pullback_sub _ h)]
    linarith

end CoreLib
