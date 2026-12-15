module

public import Arithmetic.CoreLib.Counting.SumIndicEq

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open Fintype (card)
noncomputable section
variable {S : Type} [Fintype S] {D lo hi : ℕ}

def absZeroEq27 : {B : ℕ} → (Fin B → S → S → GroupRing) → (S → GroupRing) → S → GroupRing
  | 0, _, v => v
  | _ + 1, WordDegExists, v => fun s => ∑ s', WordDegExists 0 s s' * absZeroEq27 (fun c => WordDegExists c.succ) v s'

lemma absZero_wordDeg_eq_sum {B : ℕ} (WordDegExists : Fin (B + 1) → S → S → GroupRing) (v : S → GroupRing) (s : S) :
    absZeroEq27 WordDegExists v s = ∑ s', WordDegExists 0 s s' * absZeroEq27 (fun c => WordDegExists c.succ) v s' := rfl

lemma sum_mul_absZero_wordDeg {B : ℕ} (u : S → GroupRing) (WordDegExists : Fin (B + 1) → S → S → GroupRing) (v : S → GroupRing) :
    ∑ s, u s * absZeroEq27 WordDegExists v s = ∑ s', (∑ s, u s * WordDegExists 0 s s') * absZeroEq27 (fun c => WordDegExists c.succ) v s' := by
  simp only [absZero_wordDeg_eq_sum WordDegExists, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

lemma cons_of_sum_eq {n : ℕ} (G : (Fin (n + 1) → S) → GroupRing) :
    ∑ sg, G sg = ∑ s, ∑ sg : Fin n → S, G (Fin.cons s sg) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => S) _ _ fun _ => rfl).symm

lemma zero_mul_last_mul {B : ℕ} (u : S → GroupRing) (WordDegExists : Fin B → S → S → GroupRing) (v : S → GroupRing) :
    ∑ sg : Fin (B + 1) → S, u (sg 0) * v (sg (.last B)) * ∏ c, WordDegExists c (sg c.castSucc) (sg c.succ) =
      ∑ s, u s * absZeroEq27 WordDegExists v s := by
  induction B generalizing u with
  | zero => rw [cons_of_sum_eq]; simp [absZeroEq27]
  | succ B ih =>
    rw [sum_mul_absZero_wordDeg, ← ih, cons_of_sum_eq, sum_comm]
    refine sum_congr rfl fun sg _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [Fin.prod_univ_succ]
    simp only [← Fin.succ_last, Fin.cons_succ, Fin.cons_zero, Fin.castSucc_zero, ← Fin.succ_castSucc]
    ring

lemma supportedBetween_absZero_wordDeg {B : ℕ} {WordDegExists : Fin B → S → S → GroupRing} {v : S → GroupRing} (h : ∀ c s s', SupportedBetween lo hi (WordDegExists c s s'))
    (fn94 : ∀ s, SupportedBetween lo hi (v s)) (s : S) : SupportedBetween lo hi (absZeroEq27 WordDegExists v s) := by
  induction B generalizing s with
  | zero => exact fn94 s
  | succ B ih => exact SupportedBetween.aux16 fun s' _ => (h 0 s s').mul (ih (fun c => h c.succ) s')

lemma nrm_absZero_wordDeg_le {B g m : ℕ} {WordDegExists : Fin B → S → S → GroupRing} {v : S → GroupRing} (hS : card S ≤ 2 ^ g)
    (h : ∀ c s s', nrm D (WordDegExists c s s') ≤ 2 ^ m) (fn94 : ∀ s, nrm D (v s) ≤ 2 ^ m) (s : S) :
    nrm D (absZeroEq27 WordDegExists v s) ≤ 2 ^ (B * (g + m) + m) := by
  induction B generalizing s with
  | zero => simpa [absZeroEq27] using fn94 s
  | succ B ih =>
    refine (nrm_sum_mem_le _ _).trans ((sum_nrm_le_pow hS fun s' =>
      nrm_mul_le_pow_add (h 0 s s') (ih (fun c => h c.succ) s')).trans (le_of_eq ?_))
    congr 1
    ring

end
end CoreLib.Counting
