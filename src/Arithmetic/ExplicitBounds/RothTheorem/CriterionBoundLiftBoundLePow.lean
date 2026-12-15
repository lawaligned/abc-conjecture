import Arithmetic.ExplicitBounds.RothTheorem.Lemmas3
import Arithmetic.Assembly.Main

namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Assembly

section Sec40
variable {x y a b : ℕ}
private theorem mul_le_pow_add (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem pow_le_pow_mul2 (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem le_pow5 (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right
    two_pos hab)
private theorem add_le_pow_add_one2 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := le_pow5 h' hab
  rw [pow_succ]
  omega
private theorem add_one_le_pow_add_one2 (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := add_le_pow_add_one2 h (b := 0) le_rfl
    (Nat.zero_le a)
end Sec40

private theorem le_pow16 (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

theorem criterionBound_liftBound_le_pow {n k P : ℕ} (hP : 3 ≤ P) (hn : 26 ≤ n) (singleOneTheoremImpEq : n ≤ 2 ^ (5 * P))
    (hk : k ≤ 2 ^ (45 * (P * n))) : criterionBound liftBound 3 2 n k ≤ 2 ^ (2 ^ 51 * (P ^ 2 * n ^ 2 *
        n)) := by
  simp only [criterionBound, AbcSetup.ratToIntBound, mulAddMulMulAddInnerBound, addOneMulTransferBoundPow, AbcSetup.innerBound]
  rw [show (2 * 2 + 3) * ((4 * 2 + 2) * 3) = 210 from rfl]
  have u : 26 * P ≤ P * n := by nlinarith
  have v : 3 * (P * n * n) ≤ P ^ 2 * n ^ 2 := by nlinarith [Nat.zero_le (P * n * n)]
  have v' : P * n ≤ P * n * n := Nat.le_mul_of_pos_right _ (by omega)
  have x2 := pow_le_pow_mul2 hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (361 * (P * n)) :=
    le_pow5 (add_le_pow_add_one2 (mul_le_pow_add (show 2 ≤ 2 ^ 1 by norm_num) (mul_le_pow_add (show 1000 ≤ 2 ^ 10 by norm_num) x2))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : (2 * (1000 * k ^ 8) + 2) ^ ((4 * 2 + 14) * (210 * n) + 10 * (2 + 2)) ≤ 2 ^ (1668542 *
      (P * n * n)) :=
    le_pow5 (pow_le_pow_mul2 hX _) ((Nat.mul_le_mul_left _ (show _ ≤ 4622 * n by omega)).trans_eq (by ring))
  have hE : mulAddPow2 2 (1000 * k ^ 8) ≤ 2 ^ (7220 * (P * n)) := le_pow5 (pow_le_pow_mul2 hX _) (by omega)
  have hD : transferBound 210 n (mulAddPow2 2 (1000 * k ^ 8)) ≤ 2 ^ (2130000 * (P ^ 2 * n ^ 2))
      := by
    have hb := mul_le_pow_add (show 210 ≤ 2 ^ 8 by norm_num) singleOneTheoremImpEq
    have hd : mulSqrtLog (210 * n) ^ 2 ≤ 78 * P :=
      (mulSqrt_pow_le_mul (mul_le_pow_add (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
    have hl : Nat.log 2 n + 2 ≤ 6 * P := by
      have := (Nat.log_mono_right (b := 2) singleOneTheoremImpEq).trans_eq (Nat.log_pow one_lt_two _)
      omega
    have h₁ : 210 * (Nat.log 2 n + 2) * n ^ 2 * mulSqrtLog (210 * n) ^ 2 ≤ 98280 * (P ^ 2 * n ^ 2)
        :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)) hd).trans_eq (by ring)
    have h₂ := le_pow5 (b := 28890 * (P * n)) (mul_le_pow_add (mul_le_pow_add (mul_le_pow_add (mul_le_pow_add (show 128 ≤ 2 ^ 7 by
        norm_num)
      (pow_le_pow_mul2 singleOneTheoremImpEq 3)) (hd.trans (le_pow16 _))) (pow_le_pow_mul2 hb 4)) (pow_le_pow_mul2 hE 4)) (by omega)
    have h₃ : 28890 * (P * n) * (210 * n) = 6066900 * (P * n * n) := by ring
    exact le_pow5 (mul_le_pow_add (mul_le_pow_add (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right two_pos h₁))
        (pow_le_pow_mul2 h₂ _)) (by omega)
  generalize (2 * (1000 * k ^ 8) + 2) ^ ((4 * 2 + 14) * (210 * n) + 10 * (2 + 2)) = R at hR ⊢
  generalize transferBound 210 n (mulAddPow2 2 (1000 * k ^ 8)) = D at hD ⊢
  have w₁ : n ^ 2 ≤ P ^ 2 * n ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  generalize P ^ 2 * n ^ 2 = W at *
  have hQ := le_pow5 (b := 2 ^ 32 * W) (mul_le_pow_add (pow_le_pow_mul2 (mul_le_pow_add (show 100 ≤ 2 ^ 7 by norm_num)
    (pow_le_pow_mul2 (mul_le_pow_add (add_one_le_pow_add_one2 hR) (pow_le_pow_mul2 hD 2)) 3)) 200) (pow_le_pow_mul2 (show 3 ≤ 2 ^ 2 by norm_num) (100
        * n ^ 2))) (by omega)
  have hK : E.Lifting.liftExp n * 530 ≤ 2 ^ 17 * n := by
    unfold E.Lifting.liftExp maxDefMulPow
    omega
  have hL : liftBound n ((R + 1) * D ^ 2) ≤ 2 ^ (2 ^ 49 * (W * n)) :=
    le_pow5 (pow_le_pow_mul2 hQ _) ((Nat.mul_le_mul_left _ hK).trans_eq (by ring))
  have w₃ : W ≤ W * n := Nat.le_mul_of_pos_right W (by omega)
  exact le_pow5 (pow_le_pow_mul2 (mul_le_pow_add (mul_le_pow_add (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) x2) (add_one_le_pow_add_one2 (mul_le_pow_add
      (add_one_le_pow_add_one2 hL) hR))) 2)
    (by omega)

theorem mulAdd_le_pow_mul3 {n d t P : ℕ} (hP : 3 ≤ P) (hn : 26 ≤ n) (singleOneTheoremImpEq : n ≤ 2 ^ (5 * P)) (hd : d ≤ 2 ^ P)
    (hdt : d * (t + 1) ≤ 2 ^ P) : mulAddPowAdd n d (mulAddDefImpEq t) ≤ 2 ^ (45 * (P * n)) := by
  have u : 26 * P ≤ P * n := by nlinarith
  have he : mulPowMul2 n d (mulAddDefImpEq t) ≤ 2 ^ (9 + 5 * P + P + P) :=
    (show mulPowMul2 n d (mulAddDefImpEq t) = 384 * n * d * (d * (t + 1)) by unfold mulPowMul2 mulAddDefImpEq; ring).trans_le
      (mul_le_pow_add (mul_le_pow_add (mul_le_pow_add (show 384 ≤ 2 ^ 9 by norm_num) singleOneTheoremImpEq) hd) hdt)
  have x2 := mul_le_pow_add (show 4 ≤ 2 ^ 2 by norm_num) singleOneTheoremImpEq
  have hE : addPowMulAddDef (2 * (n - 1)) (mulPowMul2 n d (mulAddDefImpEq t)) ≤ 2 ^ (44 * (P * n)) :=
    le_pow5 (pow_le_pow_mul2 (le_pow5 (b := 11 * P) ((show _ ≤ _ + 4 * n by omega).trans (add_le_pow_add_one2 he x2 (by
        omega))) (by omega)) _)
      ((Nat.mul_le_mul_left _ (show _ ≤ 4 * n by omega)).trans_eq (by ring))
  have hK : subOneMul n d (mulAddDefImpEq t) ≤ 2 ^ (44 * (P * n)) :=
    le_pow5 (mul_le_pow_add (mul_le_pow_add ((Nat.sub_le d 1).trans hd) ((show n + 2 ≤ 4 * n by omega).trans x2))
        (add_one_le_pow_add_one2 he)) (by omega)
  have h₁ := le_pow5 (b := 44 * (P * n)) x2 (by omega)
  have h₂ := le_pow5 (b := 44 * (P * n)) he (by omega)
  have h₃ := le_pow5 (b := 44 * (P * n)) (mul_le_pow_add (show 8 ≤ 2 ^ 3 by norm_num) (add_one_le_pow_add_one2 (add_one_le_pow_add_one2 hd)))
      (by omega)
  refine le_pow5 (a := 44 * (P * n) + 5) ?_ (by omega)
  unfold mulAddPowAdd addPowMulSub
  rw [pow_add]
  omega

theorem leImp_eq_gt_pow :
    LeImpPolynomialNat fun d t => 2 ^ (2 ^ 64 * (t + 1) ^ 6 * (Nat.log 2 (d * (t + 1)) + 2) ^ 5) := by
  intro d t hd f h₁ h₂ α h₃ x y hy hC
  refine impLe _ (leImp_eq_gt_addOne (J₀ := criterionBound liftBound 3 2) (Q :=
      criterionBound liftBound 3 2)
    (fun n d t hn _ => intCriterion_holds' (Fin 3) Unit (Fin 2) n 2 3 _ (by simp) (by simp) (by simp) (by
        norm_num)
      (le_mulAdd_and_le n d t).2.1 (by omega) (le_mulAdd_and_le n d t).1 (by
          have := (le_mulAdd_and_le n d t).2.1; omega))
    leImp_mulAdd_leAnd3 leImp16 leImp31) d t hd f h₁ h₂ α h₃ x y hy
        (le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ?_) ?_) hC)
  · have hdt := (Nat.lt_pow_succ_log_self one_lt_two (d * (t + 1))).le
    have d₁ : d ≤ d * (t + 1) := Nat.le_mul_of_pos_right d t.succ_pos
    have t₁ : t + 1 ≤ d * (t + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have l₁ : 1 ≤ Nat.log 2 d := Nat.log_pos one_lt_two hd
    have l₂ : Nat.log 2 d ≤ Nat.log 2 (d * (t + 1)) := Nat.log_mono_right d₁
    have sq : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow _ _ t.succ_pos
    obtain ⟨P, h6⟩ : ∃ P, P = Nat.log 2 (d * (t + 1)) + 2 := ⟨_, rfl⟩
    have hP : 3 ≤ P := by omega
    replace hdt : d * (t + 1) ≤ 2 ^ P := le_pow5 hdt (by omega)
    have n₁ : 26 ≤ mulLogAdd d t := by unfold mulLogAdd; nlinarith
    have n₂ : mulLogAdd d t ≤ 12 * P * (t + 1) ^ 2 := by unfold mulLogAdd; nlinarith
    have singleOneTheoremImpEq : mulLogAdd d t ≤ 2 ^ (5 * P) := le_pow5 (n₂.trans (mul_le_pow_add (mul_le_pow_add (show 12 ≤ 2 ^ 4 by
        norm_num) (le_pow16 P))
      (pow_le_pow_mul2 (t₁.trans hdt) 2))) (by omega)
    have hk := mulAdd_le_pow_mul3 hP n₁ singleOneTheoremImpEq (d₁.trans hdt) hdt
    have hB := criterionBound_liftBound_le_pow hP n₁ singleOneTheoremImpEq hk
    have top : P ^ 2 * mulLogAdd d t ^ 2 * mulLogAdd d t ≤ 1728 * ((t + 1) ^ 6 * P ^ 5) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left n₂ 2)) n₂).trans_eq (by ring)
    have low : P * mulLogAdd d t ≤ P ^ 2 * mulLogAdd d t ^ 2 * mulLogAdd d t :=
      Nat.mul_le_mul_right _ ((Nat.le_self_pow two_ne_zero P).trans (Nat.le_mul_of_pos_right _ (by
          positivity)))
    have u : 26 * P ≤ P * mulLogAdd d t := by nlinarith
    have h8 : d + 4 ≤ 2 ^ (P + 1) := add_le_pow_add_one2 (d₁.trans hdt) (show 4 ≤ 2 ^ 2 by norm_num) (by omega)
    have d₂ : d + 2 ≤ 2 ^ (P + 1) := by omega
    change _ ≤ 2 ^ (2 ^ 64 * (t + 1) ^ 6 * (Nat.log 2 (d * (t + 1)) + 2) ^ 5)
    rw [← h6, mul_assoc]
    exact le_pow5 (mul_le_pow_add h8 (add_le_pow_add_one2 (mul_le_pow_add (add_one_le_pow_add_one2 (mul_le_pow_add (add_one_le_pow_add_one2 (add_le_pow_add_one2 hB hB le_rfl)) (pow_le_pow_mul2
        (add_one_le_pow_add_one2 hk) 2)))
      (pow_le_pow_mul2 d₂ 2)) (mul_le_pow_add (mul_le_pow_add (show 8 ≤ 2 ^ 3 by norm_num) d₂) (t₁.trans hdt)) (by omega)))
          (by omega)
  · have : coefficientNorm f = ((∑ i ∈ f.support, |f.coeff i| : ℤ) : ℝ) := by simp [coefficientNorm]
    rw [this]
    exact add_nonneg zero_le_one (Real.log_intCast_nonneg _)

end ExplicitBounds2.RothTheorem2
