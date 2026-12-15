import Arithmetic.ExplicitBounds.SubspaceTheorem.ImpComputableImp
import Arithmetic.ExplicitBounds.SubspaceTheorem.ComputableEqGtKappaKappa
import Arithmetic.ExplicitBounds.RothTheorem.ComputableLog
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2
section Constants
variable {α : Type} [Primcodable α] {N q d t u : α → ℕ}

theorem computable_eq_gt_kappa4 (hN : Computable N) (ht : Computable t) : Computable fun a => kappa4 (N a) (t
    a) :=
  (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 24) hN) (computable_eq_gt_add hN (computable_eq_gt 1))) (computable_eq_gt_add ht (computable_eq_gt 1))).of_eq fun _ => rfl

theorem computable_eq_gt_kappa5 (hN : Computable N) (ht : Computable t) : Computable fun a => kappa5 (N
    a) (t a) :=
  (computable_eq_gt_pow (computable_eq_gt_kappa4 hN ht) (computable_eq_gt 2)).of_eq fun _ => rfl

theorem computable_eq_gt_kappa6 (hN : Computable N) (hq : Computable q) : Computable fun a => kappa6 (N a) (q
    a) :=
  (computable_eq_gt_add (RothTheorem2.computable_log.comp (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 8) (computable_eq_gt_add hq (computable_eq_gt 1))) hN)) (computable_eq_gt
      1)).of_eq
    fun _ => rfl

theorem computable_eq_gt_kappa7 (hN : Computable N) (hq : Computable q) : Computable fun a => kappa7 (N
    a) (q a) :=
  have hb := computable_eq_gt_kappa6 hN hq
  (computable_eq_gt_add (computable_eq_gt_add hN (computable_eq_gt_mul (computable_eq_gt_add hb (computable_eq_gt 1)) hN)) hb).of_eq fun _ => rfl

theorem computable_eq_gt_kappa8 (hN : Computable N) (hq : Computable q) : Computable fun a => kappa8 (N
    a) (q a) :=
  (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_kappa6 hN hq) (computable_eq_gt_mul (computable_eq_gt 2) (computable_eq_gt_kappa7 hN hq))) (computable_eq_gt
      4)).of_eq fun _ => rfl

theorem computable_eq_gt_kappa9 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => kappa9 (N a) (q a) (t a) :=
  (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 16) hN) (computable_eq_gt_kappa8 hN hq)) (computable_eq_gt_add ht (computable_eq_gt 1))).of_eq fun _ => rfl

theorem computable_eq_gt_kappa10 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => kappa10 (N a) (q a) (t a) :=
  (computable_eq_gt_sub (computable_eq_gt_pow (computable_eq_gt 4) (computable_eq_gt_div (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_kappa9 hN hq ht) (computable_eq_gt 3))
    (computable_eq_gt_kappa6 hN hq)) (computable_eq_gt 1)) (computable_eq_gt 2))) (computable_eq_gt 1)).of_eq fun _ => rfl

theorem computable_eq_gt_kappa11 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa11 (N a) (q a) (d a) (t a) :=
  (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 2) hd) (computable_eq_gt_pow hN (computable_eq_gt 2)))
    (computable_eq_gt_add (computable_eq_gt_kappa9 hN hq ht) (computable_eq_gt_kappa8 hN hq))) (computable_eq_gt 1)).of_eq fun _ => rfl

theorem computable_eq_gt_kappa12 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa12 (N a) (q a) (d a) (t a) :=
  have hm := computable_eq_gt_kappa10 hN hq ht
  (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt 4) hm) (computable_eq_gt 4)) (computable_eq_gt_add hm (computable_eq_gt 1)))
    (computable_eq_gt_add (computable_eq_gt_kappa5 hN ht) (computable_eq_gt 1))) (computable_eq_gt_mul (computable_eq_gt 8) (computable_eq_gt_kappa11 hN hq hd ht))) (computable_eq_gt
        5)).of_eq
    fun _ => rfl

theorem computable_eq_gt_kappa13 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa13 (N a) (q a) (d a) (t a) :=
  (computable_eq_gt_mul hd (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_add (computable_eq_gt_kappa10 hN hq ht) (computable_eq_gt 1)) hN)
    (computable_eq_gt_add (computable_eq_gt_kappa9 hN hq ht) (computable_eq_gt_kappa8 hN hq))) (computable_eq_gt 1))).of_eq fun _ => rfl

theorem computable_eq_gt_kappa14 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa14 (N a) (q a) (d a) (t a) :=
  (computable_eq_gt_mul (computable_eq_gt_mul hN (computable_eq_gt_add (computable_eq_gt_kappa9 hN hq ht) (computable_eq_gt_kappa8 hN hq))) (computable_eq_gt_kappa12 hN hq
      hd ht)).of_eq
    fun _ => rfl

theorem computable_eq_gt_kappa15 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => kappa15 (N a) (q a) (t a) :=
  (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_kappa9 hN hq ht) hN) (computable_eq_gt_kappa5 hN ht)).of_eq fun _ => rfl

theorem computable_eq_gt_kappa16 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa16 (N a) (q a) (d a) (t a) :=
  have hm := computable_eq_gt_kappa10 hN hq ht
  have hD := computable_eq_gt_kappa14 hN hq hd ht
  (computable_eq_gt_add (computable_eq_gt_pow (computable_eq_gt_add (computable_eq_gt_add hD (computable_eq_gt_mul (computable_eq_gt 2) hm)) (computable_eq_gt 4)) (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt 4) hm) (computable_eq_gt 2)))
    (computable_eq_gt_mul (computable_eq_gt_add hm (computable_eq_gt 1)) hD)).of_eq
    fun _ => rfl

theorem computable_eq_gt_kappa17 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) : Computable fun a => kappa17 (N a) (q a) (d a) (t a) (u a) :=
  have hT := computable_eq_gt_kappa12 hN hq hd ht
  have hA := computable_eq_gt_kappa11 hN hq hd ht
  (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_mul hd hN) (computable_eq_gt_add hu (computable_eq_gt 1)))
    (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 2) hT) (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 2) hA) (computable_eq_gt_kappa13 hN hq hd
        ht))
      (computable_eq_gt_mul (computable_eq_gt 2) hA))) hT) (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 2) (computable_eq_gt_kappa16 hN hq hd ht))
          hN))).of_eq fun _ => rfl

theorem computable_eq_gt_kappa20 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => kappa20 (N a) (q a) (t a) :=
  (computable_eq_gt_mul hq (computable_eq_gt_pow (computable_eq_gt_add (computable_eq_gt_kappa5 hN ht) (computable_eq_gt 1)) hN)).of_eq fun _ => rfl

theorem computable_eq_gt_kappa21 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa21 (N a) (q a) (d a) (t a) :=
  have hA := computable_eq_gt_kappa11 hN hq hd ht
  (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 4) hA) (computable_eq_gt_kappa13 hN hq hd ht)) (computable_eq_gt_mul (computable_eq_gt 4) hA))
    (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_kappa15 hN hq ht) (computable_eq_gt_kappa20 hN hq ht))
      (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 8) hd) hN) (computable_eq_gt 8)))) (computable_eq_gt_mul (computable_eq_gt 4) hN)) (computable_eq_gt
          4)).of_eq fun _ => rfl

end Constants

theorem kappa18_add_one_eq (N q d t u j : ℕ) : kappa18 N q d t u (j + 1) =
    Nat.rec (motive := fun _ => ℕ) (d * kappa16 N q d t)
      (fun _ x => x + kappa16 N q d t + (d - 1) * (4 * (x + kappa16 N q d t) + 2 + kappa17 N q d t
          u)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show kappa18 N q d t u (j + 1 + 1) = kappa18 N q d t u (j + 1) + kappa16 N q d t +
      (d - 1) * (4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u) from rfl, ih]

section Degrees
variable {α : Type} [Primcodable α] {N q d t u j : α → ℕ}

theorem computable_eq_gt_kappa18 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) (hj : Computable j) :
    Computable fun a => kappa18 (N a) (q a) (d a) (t a) (u a) (j a) := by
  have hK := computable_eq_gt_kappa16 hN hq hd ht
  have hC := computable_eq_gt_kappa17 hN hq hd ht hu
  have h6 : Computable fun x : (α × ℕ) × ℕ × ℕ =>
      x.2.2 + kappa16 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) +
        (d x.1.1 - 1) * (4 * (x.2.2 + kappa16 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1)) + 2 +
          kappa17 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) (u x.1.1)) :=
    have f1 : Computable fun x : (α × ℕ) × ℕ × ℕ => x.1.1 := Computable.fst.comp Computable.fst
    have e2 : Computable fun x : (α × ℕ) × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    computable_eq_gt_add (computable_eq_gt_add e2 (hK.comp f1)) (computable_eq_gt_mul (computable_eq_gt_sub (hd.comp f1) (computable_eq_gt 1))
      (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt 4) (computable_eq_gt_add e2 (hK.comp f1))) (computable_eq_gt 2)) (hC.comp f1)))
  have hrec := Computable.nat_rec (σ := ℕ) Computable.snd
    (computable_eq_gt_mul (hd.comp Computable.fst) (hK.comp Computable.fst)) h6.to₂
  refine (Computable.nat_casesOn hj (computable_eq_gt 0) hrec.to₂).of_eq fun a => ?_
  generalize j a = n
  cases n with
  | zero => rfl
  | succ n => exact (kappa18_add_one_eq (N a) (q a) (d a) (t a) (u a) n).symm

theorem computable_eq_gt_kappa19 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) (hj : Computable j) :
    Computable fun a => kappa19 (N a) (q a) (d a) (t a) (u a) (j a) :=
  (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt 4) (computable_eq_gt_add (computable_eq_gt_kappa18 hN hq hd ht hu (computable_eq_gt_sub hj (computable_eq_gt 1)))
    (computable_eq_gt_kappa16 hN hq hd ht))) (computable_eq_gt 2)) (computable_eq_gt_kappa17 hN hq hd ht hu)).of_eq fun _ => rfl

theorem computable_eq_gt_kappa22 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) : Computable fun a => kappa22 (N a) (q a) (d a) (t a) (u a) :=
  (computable_eq_gt_pow (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add
      (computable_eq_gt_add
    (computable_eq_gt_add (computable_eq_gt_add hN hq) hd) ht) hu) (computable_eq_gt_kappa10 hN hq ht)) (computable_eq_gt_kappa5 hN ht))
    (computable_eq_gt_kappa11 hN hq hd ht)) (computable_eq_gt_kappa12 hN hq hd ht)) (computable_eq_gt_kappa13 hN hq hd ht))
    (computable_eq_gt_kappa15 hN hq ht)) (computable_eq_gt_kappa14 hN hq hd ht)) (computable_eq_gt_kappa16 hN hq hd ht))
    (computable_eq_gt_kappa17 hN hq hd ht hu)) (computable_eq_gt_kappa18 hN hq hd ht hu (computable_eq_gt_add hd (computable_eq_gt 1))))
    (computable_eq_gt_kappa19 hN hq hd ht hu (computable_eq_gt_add hd (computable_eq_gt 1)))) (computable_eq_gt_kappa21 hN hq hd ht))
    (computable_eq_gt_kappa20 hN hq ht)) (computable_eq_gt 10)) (computable_eq_gt 8)).of_eq fun _ => rfl

end Degrees

theorem impComputable : ImpComputableImp := by
  intro B cF hB hcF
  have hN : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hq : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hu : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hk := computable_eq_gt_kappa22 hN hq hd ht hu
  exact (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt_add (hB.comp (computable_eq_gt_mul (computable_eq_gt 5) (computable_eq_gt_pow hk (computable_eq_gt 2)))) (computable_eq_gt 1)) (computable_eq_gt_add hcF
      (computable_eq_gt 1)))
    (computable_eq_gt_add hu (computable_eq_gt 1))) (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 6) (computable_eq_gt_pow hd (computable_eq_gt 2))) (computable_eq_gt_pow hN (computable_eq_gt
        2)))).of_eq fun _ => rfl

end ExplicitBounds2.SubspaceTheorem2
