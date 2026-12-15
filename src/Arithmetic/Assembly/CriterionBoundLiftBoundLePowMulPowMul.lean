import Arithmetic.Assembly.CriterionBoundLiftBoundLe
import Arithmetic.Assembly.ThresholdLePow
import Arithmetic.Assembly.ThresholdLeTower

namespace Arithmetic2.Assembly
open E DimCount

section Sec40
variable {x y a b : ℕ}
private theorem mul_le_pow_add (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem pow_le_pow_mul2 (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem le_pow5 (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right two_pos hab)
private theorem add_le_pow_add_one2 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := le_pow5 h' hab
  rw [pow_succ]
  omega
private theorem add_one_le_pow_add_one2 (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := add_le_pow_add_one2 h (b := 0) le_rfl (Nat.zero_le a)
end Sec40

private theorem le_pow16 (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

theorem mulAdd_le_pow_mul_add2 {k x : ℕ} (hx : 1 ≤ x) (hk : k ≤ 2 ^ x) : ExplicitBounds2.NSOneLeOne.mulAddOne10 k ≤ 2 ^ (9 * x + 23) := by
  have h6 : k + 2 ≤ 2 ^ (x + 1) := add_le_pow_add_one2 hk (show 2 ≤ 2 ^ 1 by norm_num) hx
  have h8 : k + 1 ≤ 2 ^ (x + 1) := add_one_le_pow_add_one2 hk
  have c : 16 ≤ 2 ^ 4 := by norm_num
  exact le_pow5 (mul_le_pow_add (mul_le_pow_add (show 32 ≤ 2 ^ 5 by norm_num) (pow_le_pow_mul2 h8 2)) (add_le_pow_add_one2 (add_le_pow_add_one2
    (mul_le_pow_add (mul_le_pow_add (show 128 ≤ 2 ^ 7 by norm_num) (pow_le_pow_mul2 h6 2)) (pow_le_pow_mul2 h6 5)) (mul_le_pow_add c (pow_le_pow_mul2 h6 5)) (by omega))
    (mul_le_pow_add c (pow_le_pow_mul2 h8 3)) (by omega))) (by omega)

theorem mul_le_powSub_and {l : ℕ} (hl : 16 ≤ l) : 4 * l ≤ powSubDefNParamEq l ∧ 4 * (powSubDefNParamEq l + 1) ≤ 2 ^ l := by
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 8 := ⟨l - 8, by omega⟩
  have h := le_pow16 j
  rw [powSubDefNParamEq, show j + 8 - 3 = j + 5 from rfl, pow_add, pow_add]
  omega

theorem auxDegree_le_pow_mul {l : ℕ} (hl : 16 ≤ l) : auxDegreePowSubNParam l ≤ 2 ^ (10 * (l * (powSubDefNParamEq l + 1))) := by
  obtain ⟨h₁, h₂⟩ := mul_le_powSub_and hl
  have hN : NParam l ≤ 2 ^ (1 + l + l * 2) :=
    mul_le_pow_add (show 16 * l + 34 ≤ 2 ^ (1 + l) by rw [pow_add]; omega) (pow_le_pow_mul2 (show powSubDefNParamEq l + 1 ≤ 2 ^ l by omega) 2)
  unfold auxDegreePowSubNParam AuxPoly.auxDegree
  generalize powSubDefNParamEq l = m at *
  refine le_pow5 (mul_le_pow_add (mul_le_pow_add (mul_le_pow_add (show 2 * (m + 1) + 2 ≤ 2 ^ l by omega) hN)
    ((Nat.factorial_le_pow _).trans (pow_le_pow_mul2 (show 2 * m ≤ 2 ^ l by omega) _))) (pow_le_pow_mul2 (add_one_le_pow_add_one2 hN) _)) ?_
  have : 2 * m ≤ l * m := Nat.mul_le_mul_right m (by omega)
  nlinarith

theorem mul_pow_add_pow_add_pow {d P : ℕ} (hP : 2 ≤ P) (hd : d + 1 ≤ P) :
    ExplicitBounds2.NSOneLeOne.mulAddOne10 (NSFactPrimeField.mulPowMulAddOne d (88 * P) 4 (800 * P) (powSubDefNParamEq (800 * P)) (auxDegreePowSubNParam (800 * P))) ≤
      2 ^ (2 ^ 17 * (P * (powSubDefNParamEq (800 * P) + 1))) := by
  obtain ⟨h₁, h₂⟩ := mul_le_powSub_and (show 16 ≤ 800 * P by omega)
  have hκ := auxDegree_le_pow_mul (show 16 ≤ 800 * P by omega)
  rw [mul_assoc 800] at hκ
  unfold NSFactPrimeField.mulPowMulAddOne NSFactPrimeField.mulAddOne4 NSFactPrimeField.RenamingGroup
  generalize auxDegreePowSubNParam (800 * P) = κ at *
  generalize powSubDefNParamEq (800 * P) = m at *
  have u : P * 6401 ≤ P * (m + 1) := Nat.mul_le_mul_left P (by omega)
  have h₃ : (3 + d) * (d + 1) ≤ P * (m + 1) := (mul_comm _ _).trans_le (Nat.mul_le_mul hd (by omega))
  have hT := mul_le_pow_add (mul_le_pow_add (show 8 ≤ 2 ^ 3 by norm_num) (pow_le_pow_mul2 (show m + 1 ≤ 2 ^ (800 * P) by omega) 2))
    (le_pow16 (800 * P + 4 + 1))
  have hG := mul_le_pow_add (le_pow5 (pow_le_pow_mul2 (mul_le_pow_add (show 8 ≤ 2 ^ 3 by norm_num) (le_pow16 d)) (d + 1)) h₃) (add_one_le_pow_add_one2 hκ)
  have hk := mul_le_pow_add (mul_le_pow_add (mul_le_pow_add (show 100 ≤ 2 ^ 7 by norm_num) (le_pow16 d)) (pow_le_pow_mul2 (le_pow16 (88 * P)) 4))
    ((add_comm _ _).trans_le (add_le_pow_add_one2 hG hT (by omega)))
  exact le_pow5 (mulAdd_le_pow_mul_add2 (by omega) hk) (by omega)

theorem criterionBound_liftBound_le_pow_mul_pow_mul {a s n k P : ℕ} (hP : 2 ≤ P) (hs : s ≤ P) (ha : a ≤ 2 ^ 15 * P ^ 3) (hn : 0 < n)
    (hn' : 4 * n ≤ 2 ^ (800 * P)) (hk : k ≤ 2 ^ (2 ^ 17 * (P * n))) :
    criterionBound liftBound a s n k ≤ 2 ^ (2 ^ 85 * (P ^ 7 * n ^ 2 * n)) := by
  simp only [criterionBound, AbcSetup.ratToIntBound, mulAddMulMulAddInnerBound, addOneMulTransferBoundPow, AbcSetup.innerBound]
  obtain ⟨c, hc, c₁⟩ : ∃ c, (2 * s + 3) * ((4 * s + 2) * a) = c ∧ c ≤ 2 ^ 20 * P ^ 5 := by
    refine ⟨_, rfl, (Nat.mul_le_mul (show _ ≤ 4 * P by omega) (Nat.mul_le_mul (show _ ≤ 8 * P by omega) ha)).trans_eq ?_⟩
    ring
  rw [hc]
  have singleOneTheoremImpEq : n ≤ 2 ^ (800 * P) := by omega
  have u : P ≤ P * n := Nat.le_mul_of_pos_right P hn
  have h6 : P * n ≤ P * n * P := Nat.le_mul_of_pos_right _ (by omega)
  have x2 := pow_le_pow_mul2 hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (2 ^ 21 * (P * n)) :=
    le_pow5 (add_le_pow_add_one2 (mul_le_pow_add (show 2 ≤ 2 ^ 1 by norm_num) (mul_le_pow_add (show 1000 ≤ 2 ^ 10 by norm_num) x2))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : (2 * (1000 * k ^ 8) + 2) ^ ((4 * s + 14) * (c * n) + 10 * (s + 2)) ≤ 2 ^ (2 ^ 45 * (P ^ 7 * n ^ 2)) := by
    have h₁ : (4 * s + 14) * (c * n) ≤ 11 * 2 ^ 20 * (P * n * P ^ 5) :=
      (Nat.mul_le_mul (show _ ≤ 11 * P by omega) (Nat.mul_le_mul_right n c₁)).trans_eq (by ring)
    have h₂ : P * n ≤ P * n * P ^ 5 := Nat.le_mul_of_pos_right _ (by positivity)
    have h₃ : (4 * s + 14) * (c * n) + 10 * (s + 2) ≤ 2 ^ 24 * (P * n * P ^ 5) := by omega
    exact le_pow5 (pow_le_pow_mul2 hX _) ((Nat.mul_le_mul_left _ h₃).trans_eq (by ring))
  have hE : mulAddPow2 s (1000 * k ^ 8) ≤ 2 ^ (2 ^ 25 * (P * n * P)) :=
    le_pow5 (pow_le_pow_mul2 hX _) ((Nat.mul_le_mul_left _ (show 4 * s + 12 ≤ 16 * P by omega)).trans_eq (by ring))
  have h8 : 0 < P ^ 7 * n ^ 2 := by positivity
  have hD : transferBound c n (mulAddPow2 s (1000 * k ^ 8)) ≤ 2 ^ (2 ^ 49 * (P ^ 7 * n ^ 2)) := by
    have hb := mul_le_pow_add (c₁.trans (mul_le_pow_add (le_refl (2 ^ 20)) (pow_le_pow_mul2 (le_pow16 P) 5))) singleOneTheoremImpEq
    have hd : mulSqrtLog (c * n) ^ 2 ≤ 2 ^ 13 * P :=
      (mulSqrt_pow_le_mul (mul_le_pow_add (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
    have hl : Nat.log 2 n + 2 ≤ 2 ^ 10 * P := by
      have := (Nat.log_mono_right (b := 2) singleOneTheoremImpEq).trans_eq (Nat.log_pow one_lt_two _)
      omega
    have h₁ : c * (Nat.log 2 n + 2) * n ^ 2 * mulSqrtLog (c * n) ^ 2 ≤ 2 ^ 43 * (P ^ 7 * n ^ 2) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul c₁ hl)) hd).trans_eq (by ring)
    have h₂ := le_pow5 (b := 2 ^ 28 * (P * n * P)) (mul_le_pow_add (mul_le_pow_add (mul_le_pow_add (mul_le_pow_add (show 128 ≤ 2 ^ 7 by norm_num)
      (pow_le_pow_mul2 singleOneTheoremImpEq 3)) (hd.trans (le_pow16 _))) (pow_le_pow_mul2 hb 4)) (pow_le_pow_mul2 hE 4)) (by omega)
    have h₃ : 2 ^ 28 * (P * n * P) * (c * n) ≤ 2 ^ 48 * (P ^ 7 * n ^ 2) :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n c₁)).trans_eq (by ring)
    exact le_pow5 (mul_le_pow_add (mul_le_pow_add (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right two_pos h₁)) (pow_le_pow_mul2 h₂ _)) (by omega)
  generalize (2 * (1000 * k ^ 8) + 2) ^ ((4 * s + 14) * (c * n) + 10 * (s + 2)) = R at hR ⊢
  generalize transferBound c n (mulAddPow2 s (1000 * k ^ 8)) = D at hD ⊢
  have w₁ : n ^ 2 ≤ P ^ 7 * n ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  have w₂ : P * n ≤ P ^ 7 * n ^ 2 := Nat.mul_le_mul (Nat.le_self_pow (by norm_num) P) (Nat.le_self_pow two_ne_zero n)
  generalize P ^ 7 * n ^ 2 = W at *
  have hQ := le_pow5 (b := 2 ^ 62 * W) (mul_le_pow_add (pow_le_pow_mul2 (mul_le_pow_add (show 100 ≤ 2 ^ 7 by norm_num)
    (pow_le_pow_mul2 (mul_le_pow_add (add_one_le_pow_add_one2 hR) (pow_le_pow_mul2 hD 2)) 3)) 200) (pow_le_pow_mul2 (show 3 ≤ 2 ^ 2 by norm_num) (100 * n ^ 2))) (by omega)
  have hL : liftBound n ((R + 1) * D ^ 2) ≤ 2 ^ (2 ^ 83 * (W * n)) :=
    le_pow5 (pow_le_pow_mul2 hQ _) ((Nat.mul_le_mul_left _ (liftExp_mul_le_pow hn)).trans_eq (by ring))
  have w₃ : W ≤ W * n := Nat.le_mul_of_pos_right W hn
  exact le_pow5 (pow_le_pow_mul2 (mul_le_pow_add (mul_le_pow_add (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) x2) (add_one_le_pow_add_one2 (mul_le_pow_add (add_one_le_pow_add_one2 hL) hR))) 2)
    (by omega)

theorem criterionBound2 : CriterionBoundLiftBoundLe := by
  intro d t
  obtain ⟨P, h6⟩ : ∃ P, P = 2 ^ d * (t + 2) := ⟨_, rfl⟩
  have el : NSFactPrimeField.eq24 4 d t = 800 * P := by rw [NSFactPrimeField.eq24, h6]; ring
  have invPowDefDef : NSFactPrimeField.mulAddMulPowAdd d t = 88 * P := by rw [NSFactPrimeField.mulAddMulPowAdd, h6]; ring
  have hd : 2 * (d + 1) ≤ P := h6 ▸ (mul_comm _ _).trans_le (Nat.mul_le_mul Nat.lt_two_pow_self (by omega))
  have hk := mul_pow_add_pow_add_pow (d := d) (P := P) (by omega) (by omega)
  obtain ⟨-, hn⟩ := mul_le_powSub_and (show 16 ≤ 800 * P by omega)
  have ha : (17 + 3 * (88 * P) ^ 2) * d ≤ 2 ^ 15 * P ^ 3 := by
    have : 1 ≤ P ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact (Nat.mul_le_mul (show _ ≤ 2 ^ 15 * P ^ 2 by rw [mul_pow]; omega) (show d ≤ P by omega)).trans_eq (by ring)
  have hB := criterionBound_liftBound_le_pow_mul_pow_mul (s := d + 1) (n := powSubDefNParamEq (800 * P) + 1) (by omega) (by omega) ha (Nat.succ_pos _) hn hk
  simp only [addOne3, addMulAddOne, mulAddMulPowPowSub, addMulMulAddPowMul, mulPowMulAddDef, NSFactPrimeField.mulAddMulMulAdd, ExplicitBounds2.NSZeroLeOne.addOneMulAdd, ExplicitBounds2.NSZeroLeOne.mul4, el, invPowDefDef]
  rw [mul_assoc 2500, ← h6]
  generalize criterionBound liftBound _ _ _ _ = B at hB ⊢
  generalize ExplicitBounds2.NSOneLeOne.mulAddOne10 _ = k at hk ⊢
  have n0 : 0 < powSubDefNParamEq (800 * P) + 1 := Nat.succ_pos _
  generalize powSubDefNParamEq (800 * P) + 1 = n at *
  have u : P ≤ P * n := Nat.le_mul_of_pos_right P n0
  have w : P * n ≤ P ^ 7 * n ^ 2 * n :=
    Nat.mul_le_mul_right n ((Nat.le_self_pow (by norm_num) P).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have singleOneTheoremImpEq : n ≤ 2 ^ (800 * P) := by omega
  have top : 2 ^ 86 * (P ^ 7 * n ^ 2 * n) ≤ 2 ^ (2500 * P) :=
    le_pow5 (mul_le_pow_add (le_refl (2 ^ 86)) (mul_le_pow_add (mul_le_pow_add (pow_le_pow_mul2 (le_pow16 P) 7) (pow_le_pow_mul2 singleOneTheoremImpEq 2)) singleOneTheoremImpEq)) (by omega)
  generalize P ^ 7 * n ^ 2 * n = V at *
  have c : 100 ≤ 2 ^ 7 := by norm_num
  have hC := mul_le_pow_add (le_pow16 (88 * P)) (mul_le_pow_add c ((add_comm _ _).trans_le (add_le_pow_add_one2
    (mul_le_pow_add (le_pow16 (d + 1)) (pow_le_pow_mul2 (le_pow16 (88 * P)) 4)) (mul_le_pow_add c (pow_le_pow_mul2 (le_pow16 (d + 1)) 3)) (by omega))))
  have h₁ := (add_comm _ _).trans_le (add_le_pow_add_one2 hB hC (by omega))
  have h₂ := (add_comm _ _).trans_le (add_le_pow_add_one2 (mul_le_pow_add (add_one_le_pow_add_one2 hB) hk) h₁ (by omega))
  exact le_pow5 (add_one_le_pow_add_one2 h₂) (le_trans (by omega) top)

end Arithmetic2.Assembly
