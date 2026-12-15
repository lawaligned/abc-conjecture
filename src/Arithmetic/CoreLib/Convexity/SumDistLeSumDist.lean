module

public import Arithmetic.CoreLib.Convexity.GeodPtEqGeodPt

@[expose] public section

noncomputable section
namespace CoreLib
namespace Convexity
variable {X : Type*} [MetricSpace X]

def sumDistEq {q : ℕ} (x : (Fin q → Bool) → X) : ℝ := ∑ s, dist (x s) (x fun i => !s i) ^ 2

def sumDistUpdate {q : ℕ} (x : (Fin q → Bool) → X) : ℝ :=
  ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2

def consVariableTheorem {q : ℕ} (x : (Fin (q + 1) → Bool) → X) (b : Bool) (s : Fin q → Bool) : X := x (Fin.cons b s)

variable {q : ℕ}

theorem bool_cons_true_add (f : (Fin (q + 1) → Bool) → ℝ) :
    ∑ s, f s = ∑ s : Fin q → Bool, (f (Fin.cons true s) + f (Fin.cons false s)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  rfl

theorem bool_eq_gt_eq (f : (Fin q → Bool) → ℝ) : ∑ s : Fin q → Bool, f (fun i => !s i) = ∑ s, f s :=
  (Equiv.piCongrRight fun _ : Fin q => Equiv.boolNot).sum_comp f

theorem eq_gt_cons_fin (b : Bool) (s : Fin q → Bool) :
    (fun i => !(Fin.cons b s : Fin (q + 1) → Bool) i) = Fin.cons (!b) fun i => !s i := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

theorem bool_dist_consVariable_true (x : (Fin (q + 1) → Bool) → X) : sumDistEq x = ∑ s : Fin q → Bool,
    (dist (consVariableTheorem x true s) (consVariableTheorem x false fun i => !s i) ^ 2 +
      dist (consVariableTheorem x false s) (consVariableTheorem x true fun i => !s i) ^ 2) := by
  simp only [sumDistEq, bool_cons_true_add, eq_gt_cons_fin, consVariableTheorem, Bool.not_true, Bool.not_false]

theorem sumDist_eq_sumDist_consVariable (x : (Fin (q + 1) → Bool) → X) : sumDistUpdate x = sumDistUpdate (consVariableTheorem x true) +
    sumDistUpdate (consVariableTheorem x false) + 2 * ∑ s, dist (consVariableTheorem x true s) (consVariableTheorem x false s) ^ 2 := by
  simp only [sumDistUpdate, bool_cons_true_add, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero,
    ← Fin.cons_update, consVariableTheorem, Bool.not_true, Bool.not_false, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dist_comm (x (Fin.cons false s)) (x (Fin.cons true s)), Finset.sum_add_distrib]
  ring

variable [Convexity X]

theorem sumDist_le_sumDist_consVariable (x : (Fin (q + 1) → Bool) → X) : sumDistEq x ≤ sumDistEq (consVariableTheorem x true) +
    sumDistEq (consVariableTheorem x false) + 2 * ∑ s, dist (consVariableTheorem x true s) (consVariableTheorem x false s) ^ 2 := by
  have flip := bool_eq_gt_eq fun s => dist (consVariableTheorem x true s) (consVariableTheorem x false s) ^ 2
  rw [bool_dist_consVariable_true, two_mul]
  nth_rewrite 1 [← flip]
  simp only [sumDistEq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have four := add_le5 (consVariableTheorem x true s) (consVariableTheorem x false s) (consVariableTheorem x false fun i => !s i)
    (consVariableTheorem x true fun i => !s i)
  rw [dist_comm (consVariableTheorem x false fun i => !s i), dist_comm (consVariableTheorem x true fun i => !s i) (consVariableTheorem x true s)]
    at four
  linarith

theorem sumDist_le_sumDist (x : (Fin q → Bool) → X) : sumDistEq x ≤ sumDistUpdate x := by
  induction q with
  | zero =>
    have statement_eq (s : Fin 0 → Bool) : (fun i => !s i) = s := Subsingleton.elim _ _
    simp [sumDistEq, sumDistUpdate, statement_eq]
  | succ q ih =>
    have step := sumDist_le_sumDist_consVariable x
    rw [sumDist_eq_sumDist_consVariable]
    linarith [ih (consVariableTheorem x true), ih (consVariableTheorem x false)]

end Convexity
end CoreLib
