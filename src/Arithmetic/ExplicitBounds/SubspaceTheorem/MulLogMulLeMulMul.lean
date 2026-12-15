import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa
import Arithmetic.ExplicitBounds.SubspaceTheorem.MonotoneAbsZero
import Arithmetic.Assembly.CriterionBoundLiftBoundLePowMulPowMul
import Arithmetic.E.LeImpThreshold.Lemmas

namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open Assembly E.LeImpThreshold

section Sec40
variable {x y a b : ℕ}
private theorem mul_le_pow_add (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem pow_le_pow_mul2 (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem le_pow5 (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b :=
  h.trans (Nat.pow_le_pow_right two_pos hab)
private theorem add_le_pow_add_one2 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := le_pow5 h' hab
  rw [pow_succ]
  omega
private theorem add_one_le_pow_add_one2 (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) :=
  add_le_pow_add_one2 h (b := 0) le_rfl (Nat.zero_le a)
private theorem le_pow_pow_add (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x + y ≤ 2 ^ (a + b + 1) :=
  add_le_pow_add_one2 (le_pow5 h (Nat.le_add_right a b)) h' (Nat.le_add_left b a)
end Sec40

private theorem le_pow16 (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

def mulLogKappa9 (N q d t u : ℕ) : ℕ :=
  3 * (Nat.log 2 (kappa9 N q t) + Nat.log 2 (q + 1) + Nat.log 2 (d + 1) + Nat.log 2 (u + 1)) + 64

def powLogPow (N q : ℕ) : ℕ := 2 ^ (Nat.log 2 (N ^ 2 * (q + 1)) / 3 + 1)

def mulMulLogMul (N q d t u : ℕ) : ℕ := 1024 * (mulLogKappa9 N q d t u * (d + 1)) * powLogPow N q

def powMulMulMul (N q d t u : ℕ) : ℕ := 2 ^ 86 * (mulMulLogMul N q d t u ^ 7 * (mulAddPowMul N q t + 1) ^ 3)

structure Pred11 (N q d t u z : ℕ) : Prop where
  field167 : 64 ≤ z
  leMulAddAdd : N ≤ mulAddPowMul N q t + 1
  le21 : N ≤ 2 ^ z
  field141 : q ≤ 2 ^ z
  addOneLePow : d + 1 ≤ 2 ^ z
  lePow3 : t ≤ 2 ^ z
  lePow5 : u ≤ 2 ^ z
  l_le : kappa9 N q t ≤ 2 ^ z
  kappa8LePow : kappa8 N q ≤ 2 ^ z
  r_le : mulAddOne8 N q t ≤ 2 ^ (2 * z)
  order : mulAddPowMul N q t + 1 ≤ 2 ^ (2 * z)
  types : mulDefMulMul N q t ≤ 2 ^ (2 * z)

variable {N q d t u z P : ℕ}

theorem mulAdd_add_one_eq (hN : 1 ≤ N) : mulAddPowMul N q t + 1 = mulAddOneDefEq N t ^ 2 * (2 * kappa6 N q) :=
  Nat.sub_add_cancel (Nat.mul_pos (by unfold mulAddOneDefEq; positivity) (by unfold kappa6; omega))

theorem pred_mulLog (hN : 1 ≤ N) : Pred11 N q d t u (mulLogKappa9 N q d t u) := by
  have log : ∀ x, x ≤ 2 ^ (Nat.log 2 x + 1) := fun x => (Nat.lt_pow_succ_log_self one_lt_two x).le
  have hs : kappa6 N q + 4 ≤ kappa8 N q := by unfold kappa8; omega
  have hX : mulAddOneDefEq N t ≤ kappa9 N q t := Nat.mul_le_mul_right _ (by nlinarith)
  have X₁ : 64 * N ≤ mulAddOneDefEq N t := Nat.le_mul_of_pos_right _ t.succ_pos
  have X₂ : t + 1 ≤ mulAddOneDefEq N t := Nat.le_mul_of_pos_left _ (by omega)
  have sl : 16 * kappa8 N q ≤ kappa9 N q t := le_trans (by nlinarith)
      (Nat.le_mul_of_pos_right _ t.succ_pos)
  have hl := log (kappa9 N q t)
  have hq := (Nat.le_succ q).trans (log (q + 1))
  have hm := (mulAdd_add_one_eq (q := q) (t := t) hN).trans_le
    (mul_le_pow_add (pow_le_pow_mul2 (hX.trans hl) 2) ((show 2 * kappa6 N q ≤ _ by omega).trans hl))
  have hr : mulAddOne8 N q t ≤ mulAddOneDefEq N t * (mulAddPowMul N q t + 1) := by
    rw [mulAddOne8, mulAddOneDefEq, mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hN' : N ≤ _ := (show N ≤ kappa9 N q t by omega).trans hl
  unfold mulLogKappa9
  refine ⟨by omega, ?_, le_pow5 hN' (by omega), le_pow5 hq (by omega), le_pow5 (log _) (by omega),
    le_pow5 ((show t ≤ _ by omega).trans hl) (by omega),
        le_pow5 (Nat.le_of_succ_le (log (u + 1))) (by omega),
    le_pow5 hl (by omega), le_pow5 ((show kappa8 N q ≤ _ by omega).trans hl) (by omega),
    le_pow5 (hr.trans (mul_le_pow_add (hX.trans hl) hm)) (by omega), le_pow5 hm (by omega),
        le_pow5 (mul_le_pow_add hq hN') (by omega)⟩
  rw [mulAdd_add_one_eq hN]
  exact (((show N ≤ _ by omega).trans X₁).trans (Nat.le_self_pow two_ne_zero _)).trans
    (Nat.le_mul_of_pos_right _ (by unfold kappa6; omega))

theorem absZero_add_le_mul {V : ℕ} (hV : addMulMulAddDef N q d t + 2 + mulAddOneMulKappa11 N q d t u ≤ V) :
    ∀ j, absZeroEq12 N q d t u j + V ≤ (4 * (d + 1)) ^ j * V
  | 0 => by simp [absZeroEq12]
  | 1 => by
    have := Nat.mul_le_mul_left d (show addMulMulAddDef N q d t ≤ V by omega)
    rw [absZeroEq12]
    nlinarith [Nat.zero_le (d * V)]
  | j + 2 => by
    have ih := Nat.mul_le_mul_left (4 * (d + 1)) (absZero_add_le_mul hV (j + 1))
    have := Nat.mul_le_mul (Nat.sub_le d 1) (show 4 * (absZeroEq12 N q d t u (j + 1) + addMulMulAddDef N q d t) + 2 +
        mulAddOneMulKappa11 N q d t u ≤
      4 * (absZeroEq12 N q d t u (j + 1) + V) by omega)
    rw [absZeroEq12, pow_succ', mul_assoc]
    nlinarith

theorem Pred11.aux12 (h : Pred11 N q d t u z) (hP : 1024 * (z * (d + 1)) ≤ P) :
    addMulAddAddMulAddAdd N q d t u ≤ 2 ^ (2 ^ 9 * (P * (mulAddPowMul N q t + 1))) ∧ kappa28 N q d t u ≤
        2 ^ (P * (mulAddPowMul N q t + 1)) := by
  obtain ⟨hz, h6, hN, hq, hd', ht, hu, hl, hs, hr, hm', hy⟩ := h
  have hd := (Nat.le_succ d).trans hd'
  have hm := (Nat.le_succ _).trans hm'
  have P₂ : z ≤ z * (d + 1) := Nat.le_mul_of_pos_right z d.succ_pos
  have ha : kappa11 N q d t ≤ 2 ^ (6 * z) := le_pow5
    (le_pow_pow_add (mul_le_pow_add (mul_le_pow_add (mul_le_pow_add (le_pow16 2) hd) (pow_le_pow_mul2 hN 2)) (le_pow_pow_add hl hs)) (le_pow16 1))
        (by omega)
  have hT : mulMulAddAdd N q d t ≤ 2 ^ (13 * z) := le_pow5
    (le_pow_pow_add (le_pow_pow_add (mul_le_pow_add (mul_le_pow_add (le_pow_pow_add (mul_le_pow_add (le_pow16 4) hm) (le_pow16 4))
        (le_pow_pow_add hm (le_pow16 1))) (le_pow_pow_add hr
    (le_pow16 1))) (mul_le_pow_add (le_pow16 8) ha)) (le_pow16 5)) (by omega)
  have he : field25 N q d t ≤ 2 ^ (7 * z) := le_pow5
    (mul_le_pow_add hd (le_pow_pow_add (mul_le_pow_add (mul_le_pow_add (le_pow_pow_add hm (le_pow16 1)) hN) (le_pow_pow_add hl hs)) (le_pow16 1)))
        (by omega)
  have hg : kappa9MulMulAdd N q t ≤ 2 ^ (4 * z) := le_pow5
    (mul_le_pow_add (mul_le_pow_add hl hN) hr) (by omega)
  generalize hn : mulAddPowMul N q t + 1 = n at h6 ⊢
  have n₁ : z ≤ z * n := Nat.le_mul_of_pos_right z (by omega)
  have n₂ : z * n * 1024 ≤ P * n := (Nat.mul_right_comm _ _ _).trans_le
      (Nat.mul_le_mul_right n (by omega))
  have n₃ : P ≤ P * n := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, ?_⟩
  swap
  · have hw : N.factorial ≤ 2 ^ (z * n) := le_pow5 ((Nat.factorial_le_pow N).trans (pow_le_pow_mul2 hN N))
        (Nat.mul_le_mul_left z h6)
    exact le_pow5
      (mul_le_pow_add (le_pow_pow_add (le_pow_pow_add (le_pow_pow_add (le_pow_pow_add hg hr) (mul_le_pow_add he hd)) hd) (le_pow16 4))
          (le_pow_pow_add (le_pow_pow_add (le_pow_pow_add
      (mul_le_pow_add (mul_le_pow_add (mul_le_pow_add (le_pow16 8) (le_pow_pow_add hN (le_pow16 1))) (le_pow_pow_add he (le_pow16 1)))
          (le_pow_pow_add (le_pow_pow_add (le_pow_pow_add
      (le_pow_pow_add (le_pow_pow_add (mul_le_pow_add (le_pow16 16) (pow_le_pow_mul2 (le_pow_pow_add hd (le_pow16 1)) 2))
          (mul_le_pow_add (le_pow_pow_add hd (le_pow16 1))
      (pow_le_pow_mul2 hN 2))) (mul_le_pow_add (le_pow_pow_add hd (le_pow16 1)) hN)) (mul_le_pow_add (le_pow16 2) hN)) hd)
          (le_pow16 3))) (le_pow_pow_add
      (le_pow_pow_add (mul_le_pow_add (mul_le_pow_add (le_pow16 16) (pow_le_pow_mul2 (le_pow_pow_add hd (le_pow16 1)) 2))
          (le_pow_pow_add (le_pow_pow_add (le_pow_pow_add (le_pow_pow_add
      (le_pow_pow_add (le_pow_pow_add (le_pow16 2) (mul_le_pow_add hy hd)) (mul_le_pow_add (mul_le_pow_add (le_pow_pow_add hd (le_pow16 2)) hg) hy))
          (mul_le_pow_add (mul_le_pow_add
      hg hy) hd)) hy) (mul_le_pow_add (mul_le_pow_add hr hy) hd)) (mul_le_pow_add hr hd))) hN) (le_pow16 1)))
          (le_pow_pow_add (mul_le_pow_add (le_pow16 2) hw)
      (mul_le_pow_add (mul_le_pow_add (mul_le_pow_add (le_pow16 64) (pow_le_pow_mul2 (le_pow_pow_add hd (le_pow16 1)) 3))
          (le_pow_pow_add hu (le_pow16 1))) hN)))
      (le_pow16 1))) (by omega)
  have hD : mulKappa9Add N q d t ≤ 2 ^ (17 * z) := le_pow5
    (mul_le_pow_add (mul_le_pow_add hN (le_pow_pow_add hl hs)) hT) (by omega)
  have hw : (mulKappa9Add N q d t + 2 * mulAddPowMul N q t + 4) ^ (4 * mulAddPowMul N q t + 2) ≤ 2 ^ (80 * (z * n)) :=
    le_pow5 (pow_le_pow_mul2 (le_pow5 (b := 20 * z) (le_pow_pow_add (le_pow_pow_add hD (mul_le_pow_add (le_pow16 2) hm)) (le_pow16 4))
        (by omega)) _)
      ((Nat.mul_le_mul_left _ (show _ ≤ 4 * n by omega)).trans_eq (by ring))
  have hκ : addMulMulAddDef N q d t ≤ 2 ^ (100 * (z * n)) := le_pow5
    (le_pow_pow_add hw (mul_le_pow_add (le_pow_pow_add hm (le_pow16 1)) hD)) (by omega)
  have hc : mulAddOneMulKappa11 N q d t u ≤ 2 ^ (150 * (z * n)) := le_pow5
    (mul_le_pow_add (mul_le_pow_add (mul_le_pow_add hd hN) (le_pow_pow_add hu (le_pow16 1)))
        (le_pow_pow_add (le_pow_pow_add (mul_le_pow_add (mul_le_pow_add (le_pow16 2) hT) (le_pow_pow_add
    (mul_le_pow_add (mul_le_pow_add (le_pow16 2) ha) he) (mul_le_pow_add (le_pow16 2) ha))) hT)
        (mul_le_pow_add (mul_le_pow_add (le_pow16 2) hκ) hN))) (by
    omega)
  have hE : absZeroEq12 N q d t u (d + 1) ≤ 2 ^ (3 * (P * n)) := by
    have e : (2 + z) * (d + 1) ≤ 2 * (z * (d + 1)) :=
        (Nat.mul_le_mul_right _ (show _ ≤ 2 * z by omega)).trans_eq (by ring)
    exact le_pow5 (((Nat.le_add_right _ _).trans (absZero_add_le_mul le_rfl (d + 1))).trans (mul_le_pow_add (pow_le_pow_mul2
      (mul_le_pow_add (show 4 ≤ 2 ^ 2 by norm_num) hd') _) (le_pow_pow_add (le_pow_pow_add hκ (le_pow16 2)) hc))) (by omega)
  have x2 := (monotone_absZero4 N q d t u (Nat.le_succ d)).trans hE
  have hG : mulAbsZeroSub N q d t u (d + 1) ≤ 2 ^ (4 * (P * n)) := le_pow5
    (le_pow_pow_add (le_pow_pow_add (mul_le_pow_add (le_pow16 4) (le_pow_pow_add x2 hκ)) (le_pow16 2)) hc) (by omega)
  replace hw : mulKappa11Mul N q d t ≤ 2 ^ (30 * z) := le_pow5
    (le_pow_pow_add (le_pow_pow_add (le_pow_pow_add (le_pow_pow_add (mul_le_pow_add (mul_le_pow_add (le_pow16 4) ha) he) (mul_le_pow_add (le_pow16 4) ha))
        (mul_le_pow_add (mul_le_pow_add hg
    hy) (le_pow_pow_add (mul_le_pow_add (mul_le_pow_add (le_pow16 8) hd) hN) (le_pow16 8)))) (mul_le_pow_add (le_pow16 4) hN))
        (le_pow16 4)) (by omega)
  exact le_pow5
    (pow_le_pow_mul2 (le_pow_pow_add (le_pow_pow_add (le_pow_pow_add (le_pow_pow_add (le_pow_pow_add
        (le_pow_pow_add (le_pow_pow_add (le_pow_pow_add (le_pow_pow_add (le_pow_pow_add (le_pow_pow_add (le_pow_pow_add (le_pow_pow_add
    (le_pow_pow_add (le_pow_pow_add (le_pow_pow_add (le_pow_pow_add (le_pow_pow_add hN hq) hd) ht) hu) hm) hr) ha) hT) he) hg) hD) hκ) hc)
        hE) hG) hw) hy)
    (le_pow16 10)) 8) (by omega)

theorem mul_mulLog_mul_add : 1024 * (mulLogKappa9 N q d t u * (d + 1)) ≤ mulMulLogMul N q d t u :=
  Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem le72 (hN : 1 ≤ N) : Fintype.card (FinSubOneFinSub N q d) * d ≤ 2 ^ 15 * mulMulLogMul N q d t u ^ 3 := by
  have e : Fintype.card (FinSubOneFinSub N q d) ≤ 16 * (N ^ 2 * (q + 1)) * (d + 1) := by
    have h₁ : N * (N - 1) ≤ N ^ 2 := sq N ▸ Nat.mul_le_mul_left N (Nat.sub_le N 1)
    have h₂ : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm (N - 1) N]
    nlinarith [Nat.mul_le_mul_left d h₁, Nat.mul_le_mul_left q h₁, Nat.mul_le_mul_left q h₂,
      Nat.mul_le_mul_left d (hN.trans h₂), Nat.mul_le_mul_left q (hN.trans h₂),
          Nat.zero_le (N ^ 2 * q * d)]
  have c : N ^ 2 * (q + 1) ≤ powLogPow N q ^ 3 :=
    (le_pow5 (Nat.lt_pow_succ_log_self one_lt_two _).le (by omega)).trans_eq (pow_mul 2 _ 3)
  have s : (d + 1) * powLogPow N q ≤ mulMulLogMul N q d t u := Nat.mul_le_mul_right _
    ((Nat.le_mul_of_pos_left _ (by unfold mulLogKappa9; omega)).trans
        (Nat.le_mul_of_pos_left _ (by norm_num)))
  calc _ ≤ 16 * powLogPow N q ^ 3 * (d + 1) * (d + 1) ^ 2 := Nat.mul_le_mul (e.trans (by gcongr))
        (d.le_succ.trans (Nat.le_self_pow two_ne_zero _))
    _ = 16 * ((d + 1) * powLogPow N q) ^ 3 := by ring
    _ ≤ _ := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left s 3)

theorem mulLog_mul_le_mulMul (hN : 1 ≤ N) : mulLogKappa9 N q d t u * 1024 ≤ mulMulLogMul N q d t u * (mulAddPowMul N q t + 1) ∧
    mulMulLogMul N q d t u * (mulAddPowMul N q t + 1) ≤ mulMulLogMul N q d t u ^ 7 * (mulAddPowMul N q t + 1) ^ 3 :=
  ⟨(((mul_comm _ _).trans_le (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ d.succ_pos))).trans
      mul_mulLog_mul_add).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.le_self_pow (by omega) _)⟩

theorem pow_add_add (hN : 1 ≤ N) : (criterionBound liftBound (Fintype.card (FinSubOneFinSub N q d) * d) (d + 1)
    (mulAddPowMul N q t + 1)
    (NSOneLeOne.mulAddOne10 (5 * addMulAddAddMulAddAdd N q d t u ^ 2)) +
        1) * NSOneLeOne.mulAddOne10 (5 * addMulAddAddMulAddAdd N q d t u ^ 2) ≤
            2 ^ powMulMulMul N q d t u := by
  have h := pred_mulLog (q := q) (d := d) (t := t) (u := u) hN
  have hz := h.field167
  have hP := mul_mulLog_mul_add (N := N) (q := q) (d := d) (t := t) (u := u)
  have z₁ : mulLogKappa9 N q d t u ≤ mulLogKappa9 N q d t u * (d + 1) := Nat.le_mul_of_pos_right _ d.succ_pos
  have z₂ : d + 1 ≤ mulLogKappa9 N q d t u * (d + 1) := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨s₁, s₂⟩ := mulLog_mul_le_mulMul (q := q) (d := d) (t := t) (u := u) hN
  have hk := le_pow5 (b := 2 ^ 17 * (mulMulLogMul N q d t u * (mulAddPowMul N q t + 1)))
    (mulAdd_le_pow_mul_add2 (by omega) (mul_le_pow_add (show 5 ≤ 2 ^ 3 by norm_num) (pow_le_pow_mul2 (h.aux12 hP).1 2))) (by omega)
  have hB := criterionBound_liftBound_le_pow_mul_pow_mul (s := d + 1) (by omega) (by omega) (le72 hN) (Nat.succ_pos _)
    (le_pow5 (mul_le_pow_add (show 4 ≤ 2 ^ 2 by norm_num) h.order) (by omega)) hk
  refine le_pow5 (mul_le_pow_add (add_one_le_pow_add_one2 hB) hk) ?_
  rw [powMulMulMul, mul_assoc (_ ^ 7), ← pow_succ]
  generalize mulMulLogMul N q d t u ^ 7 * (mulAddPowMul N q t + 1) ^ 3 = w at s₂ ⊢
  omega

theorem powMul_pow_le_pow {n R t' : ℕ} (hn : 2 ≤ n) (h₁ : 1 ≤ N) (hN : N ≤ 2 ^ n)
    (ht : t' + 1 ≤ 4 * (n + R + 1) * (n ^ 2 * (t + 1)))
    (hu : u ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1)) :
    powMulMulMul N (R ^ n) d t' u ≤ 2 ^ 109 * ((16 * (n + R + 1)) ^ (3 * n + 38) *
      ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7)) := by
  have log : ∀ {x a : ℕ}, x ≤ 2 ^ a → Nat.log 2 x ≤ a := fun h =>
    (Nat.log_mono_right h).trans_eq (Nat.log_pow one_lt_two _)
  have hdt := (Nat.lt_pow_succ_log_self one_lt_two ((d + 1) * (t + 1))).le
  have hd := (Nat.le_mul_of_pos_right (d + 1) t.succ_pos).trans hdt
  have ht₀ := (Nat.le_mul_of_pos_left (t + 1) d.succ_pos).trans hdt
  have hq : R ^ n + 1 ≤ (n + R + 1) ^ n := Nat.pow_lt_pow_left (by omega) (by omega)
  have hR := pow_le_pow_mul2 (le_pow16 R) n
  have sq : R * n + 3 * n + R + 3 ≤ (n + R + 1) ^ 2 := by
    nlinarith [Nat.zero_le (R * R), Nat.zero_le (R * n)]
  have hb : kappa6 N (R ^ n) ≤ (n + R + 1) ^ 2 := by
    have := log (mul_le_pow_add (mul_le_pow_add (show 8 ≤ 2 ^ 3 by norm_num) (add_one_le_pow_add_one2 hR)) hN)
    unfold kappa6
    omega
  have hρ := le_pow16 (n + R + 1)
  have hb' := hb.trans (pow_le_pow_mul2 hρ 2)
  have ht' := ht.trans (mul_le_pow_add (mul_le_pow_add (le_pow16 4) hρ) (mul_le_pow_add (pow_le_pow_mul2 (le_pow16 n) 2) ht₀))
  have hl := log (x := kappa9 N (R ^ n) t') (mul_le_pow_add
      (mul_le_pow_add (mul_le_pow_add (show 16 ≤ 2 ^ 4 by norm_num) hN) (le_pow_pow_add (le_pow_pow_add hb'
    (mul_le_pow_add (le_pow16 2) (le_pow_pow_add (le_pow_pow_add hN (mul_le_pow_add (add_one_le_pow_add_one2 hb') hN)) hb'))) (le_pow16 4))) ht')
  have hu' := log (add_one_le_pow_add_one2 (hu.trans (mul_le_pow_add (mul_le_pow_add
      (mul_le_pow_add (mul_le_pow_add (le_pow16 2) hR) (pow_le_pow_mul2 (le_pow16 n) 2)) hρ) ht₀)))
  have hY : powLogPow N (R ^ n) ^ 3 ≤ 8 * (4 * (n + R + 1)) ^ n :=
    calc _ ≤ 2 ^ (3 + Nat.log 2 (N ^ 2 * (R ^ n + 1))) := le_pow5 (pow_le_pow_mul2 le_rfl 3) (by omega)
      _ ≤ 8 * ((2 ^ n) ^ 2 * (n + R + 1) ^ n) := (pow_add 2 3 _).trans_le (Nat.mul_le_mul_left _
          ((Nat.pow_log_le_self 2 (by positivity)).trans
              (Nat.mul_le_mul (Nat.pow_le_pow_left hN 2) hq)))
      _ = _ := by rw [mul_pow, show 4 ^ n = 2 ^ n * 2 ^ n from mul_pow 2 2 n, pow_two]
  have hq' := log (add_one_le_pow_add_one2 hR)
  have hd' := log hd
  have h6 : n ≤ n + R + 1 := by omega
  rw [powMulMulMul, mulMulLogMul, mulLogKappa9, mulAdd_add_one_eq h₁, mulAddOneDefEq]
  generalize hL : Nat.log 2 ((d + 1) * (t + 1)) + 1 = L at *
  have L₁ : (n + R + 1) ^ 2 ≤ (n + R + 1) ^ 2 * L := Nat.le_mul_of_pos_right _ (by omega)
  have L₂ : 9 * L ≤ (n + R + 1) ^ 2 * L := Nat.mul_le_mul_right _ (by omega)
  generalize hz : 3 * (_ + Nat.log 2 (u + 1)) + 64 = z
  have z₁ : z ≤ 64 * ((n + R + 1) ^ 2 * L) := by omega
  have Y₁ : powLogPow N (R ^ n) ^ 7 ≤ (8 * (4 * (n + R + 1)) ^ n) ^ 3 :=
    ((Nat.pow_le_pow_right (Nat.two_pow_pos _) (by norm_num)).trans_eq (pow_mul _ 3 3)).trans
        (Nat.pow_le_pow_left hY 3)
  generalize n + R + 1 = ρ at *
  calc _ ≤ 2 ^ 86 * ((1024 * (64 * (ρ ^ 2 * L) * (d + 1))) ^ 7 * (8 * (4 * ρ) ^ n) ^ 3 *
        ((64 * 2 ^ n * (4 * ρ * (ρ ^ 2 * (t + 1)))) ^ 2 * (2 * ρ ^ 2)) ^ 3) := by
        rw [mul_pow _ (powLogPow _ _)]
        gcongr
        exact ht.trans (by gcongr)
    _ = 2 ^ 106 * (((2 * 2 * (4 * ρ)) ^ n) ^ 3 * (16 * ρ) ^ 38 * ((d + 1) ^ 7 * (t +
        1) ^ 6 * L ^ 7)) := by
        simp only [mul_pow _ _ n]
        ring
    _ ≤ _ := by
        rw [show 2 * 2 * (4 * ρ) = 16 * ρ by ring, ← pow_mul, ← pow_add, mul_comm n]
        exact Nat.mul_le_mul_right _ (by norm_num)

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
