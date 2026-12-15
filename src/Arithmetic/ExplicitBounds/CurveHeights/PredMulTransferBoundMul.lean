import Arithmetic.Assembly.Bounds

namespace ExplicitBounds2.CurveHeights2
open Arithmetic2
open Assembly

structure Pred2 (X e a : ℕ) : Prop where
  le : a ≤ X ^ e

namespace Pred2
variable {X e e' a b : ℕ}

theorem mono (hX : 2 ≤ X) (h : Pred2 X e a) (he : e ≤ e') : Pred2 X e' a :=
  ⟨h.le.trans (Nat.pow_le_pow_right (by omega) he)⟩
theorem aux217 (h : Pred2 X e a) (hb : b ≤ a) : Pred2 X e b := ⟨hb.trans h.le⟩
theorem mul (h : Pred2 X e a) (h' : Pred2 X e' b) : Pred2 X (e + e') (a * b) :=
  ⟨(Nat.mul_le_mul h.le h'.le).trans_eq (pow_add _ _ _).symm⟩
theorem pow (h : Pred2 X e a) (b : ℕ) : Pred2 X (e * b) (a ^ b) :=
  ⟨(Nat.pow_le_pow_left h.le b).trans_eq (pow_mul _ _ _).symm⟩
theorem add (hX : 2 ≤ X) (h : Pred2 X e a) (h' : Pred2 X e b) : Pred2 X (e + 1) (a + b) :=
  ⟨(Nat.add_le_add h.le h'.le).trans (by rw [pow_succ, ← mul_two]; exact Nat.mul_le_mul_left _ hX)⟩
theorem aux42 (hX : 2 ≤ X) (h : Pred2 X e a) : Pred2 X (e + 1) (a + 1) :=
  h.add hX ⟨Nat.one_le_pow _ _ (by omega)⟩
theorem const (hX : 30 ≤ X) (e : ℕ) (h : a ≤ 30 ^ e) : Pred2 X e a :=
  ⟨h.trans (Nat.pow_le_pow_left hX e)⟩
end Pred2

variable {X d : ℕ}

theorem pred_pow_mulSqrt_mul (hd : 1 ≤ d) (hX : 30 * d ≤ X) :
    Pred2 X 22 (2 ^ mulSqrtLog (50 * d * 2) ^ 2) := by
  have h6 : 30 ≤ X := by omega
  have h₁ : mulSqrtLog (50 * d * 2) ^ 2 ≤ Nat.log 2 (6 * (50 * d * 2)) * 8 + 26 := by
    unfold mulSqrtLog
    have h := Nat.sqrt_le' (Nat.log 2 (6 * (50 * d * 2)) + 1)
    generalize Nat.sqrt (Nat.log 2 (6 * (50 * d * 2)) + 1) = s at h ⊢
    generalize Nat.log 2 (6 * (50 * d * 2)) = l at h ⊢
    zify at h ⊢
    nlinarith [sq_nonneg (2 * (s : ℤ) - 3)]
  have h₂ : Pred2 X 2 (2 ^ Nat.log 2 (6 * (50 * d * 2))) :=
    ⟨(Nat.pow_log_le_self 2 (by omega)).trans (by nlinarith)⟩
  refine ((h₂.pow 8).mul (Pred2.const (a := 2 ^ 26) h6 6 (by norm_num))).aux217 ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos h₁

theorem pred_mul_transferBound_mul (hd : 1 ≤ d) (hX : 30 * d ≤ X) {E : ℕ} (hE : Pred2 X 4608 E) :
    Pred2 X (1860000 * d) (transferBound (50 * d) 2 E) := by
  have h6 : 30 ≤ X := by omega
  have hc := pred_pow_mulSqrt_mul hd hX
  have hc' : Pred2 X 22 (mulSqrtLog (50 * d * 2) ^ 2) := hc.aux217 Nat.lt_two_pow_self.le
  have hb : Pred2 X 2 (50 * d * 2) := ⟨by nlinarith⟩
  have hl : Nat.log 2 2 = 1 := Nat.log_eq_one_iff'.2 ⟨le_rfl, by norm_num⟩
  unfold transferBound
  rw [hl, mul_comm (50 * d * (1 + 2) * 2 ^ 2), pow_mul 2]
  refine (((Pred2.const (a := 4) h6 1 (by norm_num)).mul (hc.pow _)).mul
    (((((Pred2.const (a := 128 * 2 ^ 3) h6 3 (by norm_num)).mul hc').mul (hb.pow 4)).mul
        (hE.pow 4)).pow _)).mono
    (by omega) ?_
  omega

end ExplicitBounds2.CurveHeights2
