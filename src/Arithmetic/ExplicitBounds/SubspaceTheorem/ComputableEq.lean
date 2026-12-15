import Arithmetic.ExplicitBounds.SubspaceTheorem.ComputableEqGt
import Arithmetic.ExplicitBounds.SubspaceTheorem.ComputableEqGtKappa
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2
section Constants
variable {α : Type} [Primcodable α] {N q d t u : α → ℕ}

private theorem computable_eq_gt_kappa3 (hd : Computable d) : Computable fun a => kappa3 (d a) :=
  (computable_eq_gt_mul (computable_eq_gt 16) (computable_eq_gt_pow (computable_eq_gt_add hd (computable_eq_gt 1)) (computable_eq_gt 2))).of_eq fun _ => rfl

private theorem computable_eq_gt_kappa24 (hN : Computable N) (hd : Computable d) :
    Computable fun a => kappa24 (N a) (d a) :=
  have x2 := computable_eq_gt_add hd (computable_eq_gt 1)
  (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt 16) (computable_eq_gt_pow x2 (computable_eq_gt 2))) (computable_eq_gt_mul x2 (computable_eq_gt_pow hN (computable_eq_gt 2))))
    (computable_eq_gt_mul x2 hN)) (computable_eq_gt_mul (computable_eq_gt 2) hN)) hd) (computable_eq_gt 3)).of_eq fun _ => rfl

private theorem computable_eq_gt_kappa25 (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => kappa25 (N a) (q a) (d a) (t a) (u a) :=
  (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 8) (computable_eq_gt_add hN (computable_eq_gt 1))) (computable_eq_gt_add (computable_eq_gt_kappa13 hN hq hd ht) (computable_eq_gt 1)))
    (computable_eq_gt_kappa24 hN hd)).of_eq fun _ => rfl

private theorem computable_eq_gt_kappa26 (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => kappa26 (N a) (q a) (d a) (t a) (u a) :=
  have hn := computable_eq_gt_kappa20 hN hq ht
  have hg := computable_eq_gt_kappa15 hN hq ht
  have hr := computable_eq_gt_kappa5 hN ht
  (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt_kappa3 hd)
    (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt 2) (computable_eq_gt_mul hn hd)) (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_add hd (computable_eq_gt 2)) hg)
        hn))
      (computable_eq_gt_mul (computable_eq_gt_mul hg hn) hd)) hn) (computable_eq_gt_mul (computable_eq_gt_mul hr hn) hd)) (computable_eq_gt_mul hr hd))) hN) (computable_eq_gt
          1)).of_eq fun _ => rfl

private theorem computable_eq_gt_kappa27 (hN : Computable N) (hd : Computable d) (hu :
    Computable u) :
    Computable fun a => kappa27 (N a) (q a) (d a) (t a) (u a) :=
  (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt 2) (computable_eq_gt_factorial hN))
    (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 64) (computable_eq_gt_pow (computable_eq_gt_add hd (computable_eq_gt 1)) (computable_eq_gt 3))) (computable_eq_gt_add hu (computable_eq_gt 1))) hN)).of_eq
    fun _ => rfl

end Constants

theorem computableEq : ComputableEqGt := by
  have hN : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hq : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hu : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  exact (computable_eq_gt_mul (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_kappa15 hN hq ht) (computable_eq_gt_kappa5 hN ht))
      (computable_eq_gt_mul (computable_eq_gt_kappa13 hN hq hd ht) hd)) hd) (computable_eq_gt 4))
    (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_kappa25 (u := fun p => p.2.2.2.2) hN hq hd ht)
      (computable_eq_gt_kappa26 (u := fun p => p.2.2.2.2) hN hq hd ht))
      (computable_eq_gt_kappa27 (q := fun p => p.2.1) (t := fun p => p.2.2.2.1) hN hd hu)) (computable_eq_gt
          1))).of_eq
    fun _ => rfl

end ExplicitBounds2.SubspaceTheorem2
