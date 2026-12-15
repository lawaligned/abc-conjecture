import Arithmetic.ExplicitBounds.NSNumAtomsFoldr.StructImpDepBoolZero

noncomputable section

namespace ExplicitBounds2.NSNumAtomsFoldr
open CoreLib
open CoreLib.JetTheory (Term ZeroZero2)
open CoreLib.JetTheory.TransferProp (numAtoms)

variable {T : Arithmetic2.Problem} {s : ZeroZero2} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem _root_.CoreLib.JetTheory.Term.AllAtoms.allAtoms_pred {v : Option T.V} {x : Term (StructImpDepBoolZero T)}
    (hx : x.AllAtoms (fun a => StructImpDepBoolZero.Pred6 T m a ∧ StructImpDepBoolZero.AbsSomeEqGtEq T v a)) :
    x.AllAtoms (StructImpDepBoolZero.Pred6 T m) :=
  hx.mono fun _ h => h.1

theorem Imp3.sub_mul_numAtoms_sub (L : Imp3 T s m dp w ε) (v : Option T.V)
    (x : Term (StructImpDepBoolZero T))
    (hx : x.AllAtoms (fun a => StructImpDepBoolZero.Pred6 T m a ∧ StructImpDepBoolZero.AbsSomeEqGtEq T v a))
    (hw : numAtoms x ≤ w) :
    -((3 * (numAtoms x : ℝ) - 2) * ε) ≤ L.slope v (x.eval L.value) := by
  induction x with
  | atom a =>
    have := L.predImpAbsSome v a hx.1 hx.2
    simp only [numAtoms, Term.eval, Nat.cast_one]
    linarith
  | sup x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : numAtoms x + numAtoms y ≤ w := hw
    have := L.termStructImpAllAtoms v (x ⊓ y) ⟨hx.allAtoms_pred, hy.allAtoms_pred⟩ hw'
    have := L.termStructImp v x y
    have := L.termStructImpZero x y
    have := ihx hx (by omega)
    have := ihy hy (by omega)
    simp only [numAtoms, Term.eval, Term.eval_eq_eval] at *
    push_cast
    linarith
  | inf x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : numAtoms x + numAtoms y ≤ w := hw
    have := L.termStructImpAllAtoms v (x ⊔ y) ⟨hx.allAtoms_pred, hy.allAtoms_pred⟩ hw'
    have := L.termStructImp v x y
    have := L.termStructImpZero x y
    have := ihx hx (by omega)
    have := ihy hy (by omega)
    simp only [numAtoms, Term.eval, Term.eval_eq_eval3] at *
    push_cast
    linarith

theorem Imp3.field_eval_value_eval (L : Imp3 T s m dp w ε) (hε : 0 ≤ ε) (v : Option T.V)
    (x x' : Term (StructImpDepBoolZero T))
    (hx : x.AllAtoms (fun a => StructImpDepBoolZero.Pred6 T m a ∧ StructImpDepBoolZero.AbsSomeEqGtEq T v a))
    (hx' : x'.AllAtoms (fun a => StructImpDepBoolZero.Pred6 T m a ∧ StructImpDepBoolZero.AbsSomeEqGtEq T v a))
    (hw : numAtoms x + numAtoms x' ≤ w) :
    L.field66 (x.eval L.value) (x'.eval L.value) ≤ 3 * w * ε := by
  have hsup := L.termStructImpAllAtoms v (x ⊔ x') ⟨hx.allAtoms_pred, hx'.allAtoms_pred⟩ hw
  have hinf := L.termStructImpAllAtoms v (x ⊓ x') ⟨hx.allAtoms_pred, hx'.allAtoms_pred⟩ hw
  have := L.termStructImp v x x'
  have := L.sub_mul_numAtoms_sub v x hx (by omega)
  have := L.sub_mul_numAtoms_sub v x' hx' (by omega)
  have : ((numAtoms x : ℝ) + numAtoms x') * ε ≤ w * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hε
  simp only [Term.eval_eq_eval3, Term.eval_eq_eval] at hsup hinf
  nlinarith

end ExplicitBounds2.NSNumAtomsFoldr
