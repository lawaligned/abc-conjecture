import Arithmetic.Roth.MulLogAdd
import Arithmetic.ComputableEqGt
import Arithmetic.ExplicitBounds.RothTheorem.Defs

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2

def ImpComputableImpComputableEq : Prop := ∀ B : ℕ → ℕ, Computable B →
  Computable (fun a : ℕ × ℕ × ℕ => defLeImpImp B a.1 a.2.1 a.2.2) ∧
    Computable (fun a : ℕ × ℕ => addMulMulLog (defLeImpImp B) a.1 a.2)

theorem log_add_one_eq (m : ℕ) : Nat.log 2 (m + 1) =
    if 2 ^ (Nat.log 2 m + 1) ≤ m + 1 then Nat.log 2 m + 1 else Nat.log 2 m := by
  have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hle : 2 ^ Nat.log 2 m ≤ m + 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact (Nat.pow_log_le_self 2 hm.ne').trans (Nat.le_succ m)
  split_ifs with h
  · refine Nat.log_eq_of_pow_le_of_lt_pow h ?_
    have e : m + 1 = 2 ^ (Nat.log 2 m + 1) := le_antisymm (by omega) h
    rw [e, pow_succ 2 (Nat.log 2 m + 1)]
    have : 0 < 2 ^ (Nat.log 2 m + 1) := by positivity
    omega
  · exact Nat.log_eq_of_pow_le_of_lt_pow hle (by omega)

theorem primrec_log : Primrec (Nat.log 2) := by
  have p3 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hs : Primrec₂ fun (m acc : ℕ) => if 2 ^ (acc + 1) ≤ m + 1 then acc + 1 else acc :=
    Primrec.ite (Primrec.nat_le.comp
        (p3.comp (Primrec.const 2) (Primrec.succ.comp Primrec.snd))
        (Primrec.succ.comp Primrec.fst))
      (Primrec.succ.comp Primrec.snd) Primrec.snd
  refine Primrec.of_eq (Primrec.nat_rec₁ 0 hs) fun m => ?_
  induction m with
  | zero => simp
  | succ m ih =>
    rw [log_add_one_eq, ← ih]

theorem computable_eq_gt_sub2 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

theorem computable_eq_gt_mulAdd2 {α : Type} [Primcodable α] {n d t : α → ℕ} (hn : Computable n)
    (hd : Computable d) (ht : Computable t) : Computable fun a => mulAddPowAdd (n a) (d a) (t a) := by
  have he : Computable fun a => mulPowMul2 (n a) (d a) (t a) :=
    computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 32) hn) (computable_eq_gt_pow hd (computable_eq_gt 2))) (computable_eq_gt_add ht (computable_eq_gt 1))
  have hK : Computable fun a => subOneMul (n a) (d a) (t a) :=
    computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_sub2 hd (computable_eq_gt 1)) (computable_eq_gt_add hn (computable_eq_gt 2))) (computable_eq_gt_add he (computable_eq_gt 1))
  have hE : Computable fun a => addPowMulAddDef (2 * (n a - 1)) (mulPowMul2 (n a) (d a) (t a)) :=
    have hS := computable_eq_gt_mul (computable_eq_gt 2) (computable_eq_gt_sub2 hn (computable_eq_gt 1))
    computable_eq_gt_pow (computable_eq_gt_add (computable_eq_gt_add he hS) (computable_eq_gt 4)) (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt 2) hS) (computable_eq_gt 2))
  have hh : Computable fun a => addPowMulSub (n a) (d a) (t a) :=
    computable_eq_gt_add (computable_eq_gt_add hE hK) (computable_eq_gt_mul (computable_eq_gt 4) hn)
  exact computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt 6) hh) he) (computable_eq_gt_mul (computable_eq_gt 8) (computable_eq_gt_add hd (computable_eq_gt 2)))

theorem computable_eq_gt_defLe {α : Type} [Primcodable α] {B : ℕ → ℕ} (arg3 : Computable B)
    {n d t : α → ℕ} (hn : Computable n) (hd : Computable d) (ht : Computable t) :
    Computable fun a => defLeImpImp B (n a) (d a) (t a) := by
  have hk := computable_eq_gt_mulAdd2 hn hd ht
  have hB : Computable fun a => B (mulAddPowAdd (n a) (d a) (t a)) := arg3.comp hk
  have hL : Computable fun a =>
      addOneMul3 (B (mulAddPowAdd (n a) (d a) (t a))) (B (mulAddPowAdd (n a) (d a) (t a))) (mulAddPowAdd (n a) (d a)
          (t a)) :=
    computable_eq_gt_mul (computable_eq_gt_add (computable_eq_gt_add hB hB) (computable_eq_gt 1)) (computable_eq_gt_pow (computable_eq_gt_add hk (computable_eq_gt 1)) (computable_eq_gt 2))
  exact computable_eq_gt_mul (computable_eq_gt_add hL (computable_eq_gt 1)) (computable_eq_gt_pow (computable_eq_gt_add hd (computable_eq_gt 2)) (computable_eq_gt 2))

theorem impComputable2 : ImpComputableImpComputableEq := by
  intro B arg3
  have h1 : Computable fun a : ℕ × ℕ × ℕ => a.1 := Computable.fst
  have h2 : Computable fun a : ℕ × ℕ × ℕ => a.2.1 := Computable.fst.comp Computable.snd
  have h3 : Computable fun a : ℕ × ℕ × ℕ => a.2.2 := Computable.snd.comp Computable.snd
  refine ⟨computable_eq_gt_defLe arg3 h1 h2 h3, ?_⟩
  have hd : Computable fun a : ℕ × ℕ => a.1 := Computable.fst
  have ht : Computable fun a : ℕ × ℕ => a.2 := Computable.snd
  have hN : Computable fun a : ℕ × ℕ => mulLogAdd a.1 a.2 :=
    computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 12) (computable_eq_gt_add (primrec_log.to_comp.comp hd) (computable_eq_gt 1)))
      (computable_eq_gt_pow (computable_eq_gt_add ht (computable_eq_gt 1)) (computable_eq_gt 2))) (computable_eq_gt 2)
  have hT : Computable fun a : ℕ × ℕ => mulAddDefImpEq a.2 := computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt 12) ht) (computable_eq_gt 11)
  exact computable_eq_gt_mul (computable_eq_gt_add hd (computable_eq_gt 4)) (computable_eq_gt_add (computable_eq_gt_defLe arg3 hN hd hT)
    (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 8) (computable_eq_gt_add hd (computable_eq_gt 2))) (computable_eq_gt_add ht (computable_eq_gt 1))))

end ExplicitBounds2.RothTheorem2
