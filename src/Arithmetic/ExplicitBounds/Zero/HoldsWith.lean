import Arithmetic.ExplicitBounds.Zero.HoldsWithBoundIntCriterionCriterionBound
import Arithmetic.Assembly.ThresholdLePow
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldCriterion

namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2

section Sec40
variable {X x z a b : ℕ}

private theorem mul_le_pow_add2 (h : x ≤ X ^ a) (h' : z ≤ X ^ b) : x * z ≤ X ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add X a b).symm

private theorem pow_le_pow_mul (h : x ≤ X ^ a) (k : ℕ) : x ^ k ≤ X ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul X a k).symm

private theorem le_pow2 (hX : 2 ≤ X) (h : x ≤ X ^ a) (hab : a ≤ b) : x ≤ X ^ b :=
  h.trans (Nat.pow_le_pow_right (by omega) hab)

private theorem add_le_pow_add_one (hX : 2 ≤ X) (h : x ≤ X ^ a) (h' : z ≤ X ^ b) (hab : b ≤ a) :
    x + z ≤ X ^ (a + 1) := by
  have h₁ := le_pow2 hX h' hab
  have h₂ : 2 * X ^ a ≤ X ^ (a + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ hX
  omega

private theorem add_one_le_pow_add_one (hX : 2 ≤ X) (h : x ≤ X ^ a) : x + 1 ≤ X ^ (a + 1) :=
  add_le_pow_add_one hX h (b := 0) (by simp) (Nat.zero_le a)

private theorem le_pow15 (hX : 2 ≤ X) (h : x ≤ 2 ^ a) : x ≤ X ^ a :=
  h.trans (Nat.pow_le_pow_left hX a)

end Sec40

private theorem mulAdd_le_add_pow (k : ℕ) : NSOneLeOne.mulAddOne10 k ≤ (k + 2) ^ 23 := by
  have hX : 2 ≤ k + 2 := by omega
  have h₁ : k + 1 ≤ (k + 2) ^ 1 := by simp
  have h₂ : k + 2 ≤ (k + 2) ^ 1 := by simp
  have hR : NSOneLeOne.mulAddPowMulAdd k k ≤ (k + 2) ^ 14 := by
    unfold NSOneLeOne.mulAddPowMulAdd
    exact le_pow2 hX (mul_le_pow_add2 (mul_le_pow_add2
      (le_pow15 hX (show 128 ≤ 2 ^ 7 by norm_num)) (pow_le_pow_mul h₂ 2))
      (pow_le_pow_mul h₂ 5))
      (by norm_num)
  have hN : NSOneLeOne.mulAddPowDefMulAdd k ≤ (k + 2) ^ 9 := by
    unfold NSOneLeOne.mulAddPowDefMulAdd
    exact le_pow2 hX (mul_le_pow_add2 (le_pow15 hX (show 16 ≤ 2 ^ 4 by norm_num))
      (pow_le_pow_mul h₂ 5)) (by norm_num)
  have hT : NSOneLeOne.mulAddOnePowDef k ≤ (k + 2) ^ 7 := by
    unfold NSOneLeOne.mulAddOnePowDef
    exact le_pow2 hX (mul_le_pow_add2 (le_pow15 hX (show 16 ≤ 2 ^ 4 by norm_num))
      (pow_le_pow_mul h₁ 3)) (by norm_num)
  have hS : NSOneLeOne.mulAddPowMulAdd k k + NSOneLeOne.mulAddPowDefMulAdd k +
      NSOneLeOne.mulAddOnePowDef k ≤ (k + 2) ^ 16 :=
    add_le_pow_add_one hX (add_le_pow_add_one hX hR hN (by norm_num)) hT (by norm_num)
  unfold NSOneLeOne.mulAddOne10
  exact le_pow2 hX (mul_le_pow_add2 (mul_le_pow_add2
    (le_pow15 hX (show 32 ≤ 2 ^ 5 by norm_num)) (pow_le_pow_mul h₁ 2)) hS) (by norm_num)

private theorem mulSqrt_pow_le_mul2 {b v : ℕ} (fn94 : 2 ≤ v) (hb : b ≤ 30 * v ^ 5) :
    Assembly.mulSqrtLog b ^ 2 ≤ 85 * v := by
  have h₁ : v ^ 5 ≤ 2 ^ (v * 5) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 5).trans_eq (pow_mul 2 v 5).symm
  have h₂ : 6 * b ≤ 2 ^ (8 + v * 5) := by
    rw [pow_add]
    have : 6 * b ≤ 256 * v ^ 5 := by omega
    exact this.trans (Nat.mul_le_mul_left _ h₁)
  have := Assembly.mulSqrt_pow_le_mul h₂
  omega

private theorem transferBound_le_pow_mul_pow {X v c n E : ℕ} (fn94 : 2 ≤ v) (h6 : v ≤ X)
    (hc : c ≤ 30 * v ^ 4) (hn : n ≤ v) (hE : E ≤ X ^ (3136 * v)) :
    Assembly.transferBound c n E ≤ X ^ (400000 * v ^ 8) := by
  have hX : 2 ≤ X := fn94.trans h6
  have h10 : c * n ≤ 30 * v ^ 5 :=
    (Nat.mul_le_mul hc hn).trans_eq (by ring)
  have hd := mulSqrt_pow_le_mul2 fn94 h10
  have hl : Nat.log 2 n + 2 ≤ 2 * v := by have := Nat.log_le_self 2 n; omega
  have e₁ : c * (Nat.log 2 n + 2) * n ^ 2 * Assembly.mulSqrtLog (c * n) ^ 2 ≤ 5100 * v ^ 8 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc hl) (Nat.pow_le_pow_left hn 2)) hd).trans_eq
      (by ring)
  have h11 : v ≤ X ^ 1 := by simpa using h6
  have h14 : n ≤ X ^ 1 := by simpa using hn.trans h6
  have h₁ : 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * Assembly.mulSqrtLog (c * n) ^ 2) ≤
      X ^ (2 + 5100 * v ^ 8) :=
    mul_le_pow_add2 (le_pow15 hX (show 4 ≤ 2 ^ 2 by norm_num))
      (le_pow15 hX (Nat.pow_le_pow_right two_pos e₁))
  have hd' : Assembly.mulSqrtLog (c * n) ^ 2 ≤ X ^ (7 + 1) :=
    hd.trans (mul_le_pow_add2 (le_pow15 hX (show 85 ≤ 2 ^ 7 by norm_num)) h11)
  have h15 : v ^ 5 ≤ X ^ (1 * 5) := pow_le_pow_mul h11 5
  have h16 : c * n ≤ X ^ (5 + 1 * 5) :=
    h10.trans (mul_le_pow_add2 (le_pow15 hX (show 30 ≤ 2 ^ 5 by norm_num)) h15)
  have h₂ : 128 * n ^ 3 * Assembly.mulSqrtLog (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4 ≤
      X ^ (12600 * v) :=
    le_pow2 hX (mul_le_pow_add2 (mul_le_pow_add2 (mul_le_pow_add2 (mul_le_pow_add2
      (le_pow15 hX (show 128 ≤ 2 ^ 7 by norm_num)) (pow_le_pow_mul h14 3)) hd')
      (pow_le_pow_mul h16 4)) (pow_le_pow_mul hE 4)) (by omega)
  have e₂ : 12600 * v * (c * n) ≤ 378000 * v ^ 6 :=
    (Nat.mul_le_mul_left _ h10).trans_eq (by ring)
  have h₃ := le_pow2 hX (pow_le_pow_mul h₂ (c * n)) e₂
  have h8 : v ^ 6 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h9 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  unfold Assembly.transferBound
  exact le_pow2 hX (mul_le_pow_add2 h₁ h₃) (by omega)

private theorem liftBound_le_pow_mul {X v n m : ℕ} (fn94 : 2 ≤ v) (h6 : v ≤ X) (hn : n ≤ v)
    (hm : m ≤ X ^ (1000000 * v ^ 8)) :
    Assembly.liftBound n m ≤ X ^ (816200000000000 * v ^ 9) := by
  have hX : 2 ≤ X := fn94.trans h6
  have h10 : v ^ 2 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h9 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hn2 : n ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left hn 2
  have h₁ : (100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2) ≤ X ^ (700000000 * v ^ 8) :=
    le_pow2 hX (mul_le_pow_add2 (pow_le_pow_mul (mul_le_pow_add2
      (le_pow15 hX (show 100 ≤ 2 ^ 7 by norm_num)) (pow_le_pow_mul hm 3)) 200)
      (pow_le_pow_mul (le_pow15 hX (show 3 ≤ 2 ^ 2 by norm_num)) _)) (by omega)
  have ho : E.Lifting.liftExp n * 530 ≤ 1166000 * v := by
    unfold E.Lifting.liftExp maxDefMulPow
    omega
  have e : 700000000 * v ^ 8 * (E.Lifting.liftExp n * 530) ≤ 816200000000000 * v ^ 9 :=
    (Nat.mul_le_mul_left _ ho).trans_eq (by ring)
  unfold Assembly.liftBound
  exact le_pow2 hX (pow_le_pow_mul h₁ _) e

private theorem criterionBound_liftBound_pow_add {y s n k : ℕ} (hs : s ≤ y) (hn : n ≤ y) (hyk : y ≤ k) :
    (Assembly.criterionBound Assembly.liftBound (y ^ 2 + 1) s n (NSOneLeOne.mulAddOne10
        k) + 1) * NSOneLeOne.mulAddOne10 k ≤
      (k + 2) ^ (y + 2) ^ 100 := by
  set X := k + 2 with h10
  set v := y + 2 with x2
  have hX : 2 ≤ X := by omega
  have fn94 : 2 ≤ v := by omega
  have h6 : v ≤ X := by omega
  have hK := mulAdd_le_add_pow k
  rw [← h10] at hK
  have h11 : v ≤ v ^ 6 := Nat.le_self_pow (by norm_num) v
  have h14 : v ^ 6 ≤ v ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h8 : v ^ 6 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h9 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  have h15 : v ^ 8 ≤ v ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h16 : 1 ≤ v ^ 9 := Nat.one_le_pow _ _ (by omega)
  have hA : (4 * s + 2) * (y ^ 2 + 1) ≤ 6 * v ^ 3 :=
    (Nat.mul_le_mul (show 4 * s + 2 ≤ 6 * v by omega)
      (show y ^ 2 + 1 ≤ v ^ 2 by nlinarith)).trans_eq
      (by ring)
  have hc : (2 * s + 3) * ((4 * s + 2) * (y ^ 2 + 1)) ≤ 30 * v ^ 4 :=
    (Nat.mul_le_mul (show 2 * s + 3 ≤ 5 * v by omega) hA).trans_eq (by ring)
  have hk₁ : 1000 * NSOneLeOne.mulAddOne10 k ^ 8 ≤ X ^ (10 + 23 * 8) :=
    mul_le_pow_add2 (le_pow15 hX (show 1000 ≤ 2 ^ 10 by norm_num)) (pow_le_pow_mul hK 8)
  have hY : 2 * (1000 * NSOneLeOne.mulAddOne10 k ^ 8) + 2 ≤ X ^ 196 :=
    le_pow2 hX (add_le_pow_add_one hX (mul_le_pow_add2 (show 2 ≤ X ^ 1 by simpa using hX) hk₁)
      (show 2 ≤ X ^ 1 by simpa using hX) (by norm_num)) (by norm_num)
  set k₁ := 1000 * NSOneLeOne.mulAddOne10 k ^ 8 with x3
  set a₁ := (4 * s + 2) * (y ^ 2 + 1) with x4
  have eT : 196 * ((4 * s + 14) * ((2 * s + 3) * a₁ * n) + 10 * (s + 2)) ≤ 109760 * v ^ 6 := by
    have : (4 * s + 14) * ((2 * s + 3) * a₁ * n) ≤ 540 * v ^ 6 :=
      (Nat.mul_le_mul (show 4 * s + 14 ≤ 18 * v by omega) (Nat.mul_le_mul (Nat.mul_le_mul
        (show 2 * s + 3 ≤ 5 * v by omega) hA) (show n ≤ v by omega))).trans_eq (by ring)
    omega
  have hT : AbcSetup.innerBound a₁ s n k₁ ≤ X ^ (109760 * v ^
      6) := by
    unfold AbcSetup.innerBound
    exact le_pow2 hX (pow_le_pow_mul hY _) eT
  have hE : Assembly.mulAddPow2 s k₁ ≤ X ^ (3136 * v) := by
    unfold Assembly.mulAddPow2
    exact le_pow2 hX (pow_le_pow_mul hY _) (by omega)
  have hD := transferBound_le_pow_mul_pow (n := n) fn94 h6 hc (by omega) hE
  have hm : (AbcSetup.innerBound a₁ s n k₁ + 1) *
      Assembly.transferBound ((2 * s + 3) * a₁) n (Assembly.mulAddPow2 s k₁) ^ 2 ≤
      X ^ (1000000 * v ^ 8) :=
    le_pow2 hX (mul_le_pow_add2 (add_one_le_pow_add_one hX hT) (pow_le_pow_mul hD 2)) (by omega)
  have hL := liftBound_le_pow_mul (n := n) fn94 h6 (by omega) hm
  have hloc : Assembly.mulAddMulMulAddInnerBound (Assembly.addOneMulTransferBoundPow Assembly.liftBound) a₁ s n k₁ ≤
      X ^ (817000000000000 * v ^ 9) := by
    unfold Assembly.mulAddMulMulAddInnerBound Assembly.addOneMulTransferBoundPow
    exact le_pow2 hX (mul_le_pow_add2 (add_one_le_pow_add_one hX hL) hT) (by omega)
  have hB : Assembly.criterionBound Assembly.liftBound (y ^ 2 + 1) s n
      (NSOneLeOne.mulAddOne10 k) ≤
      X ^ (1636000000000000 * v ^ 9) := by
    change (10 ^ 4 * NSOneLeOne.mulAddOne10 k ^ 8 *
      (Assembly.mulAddMulMulAddInnerBound (Assembly.addOneMulTransferBoundPow Assembly.liftBound) a₁ s n k₁ + 1)) ^ 2 ≤ _
    exact le_pow2 hX (pow_le_pow_mul (mul_le_pow_add2 (mul_le_pow_add2
      (le_pow15 hX (show 10 ^ 4 ≤ 2 ^ 14 by norm_num)) (pow_le_pow_mul hK 8))
      (add_one_le_pow_add_one hX hloc)) 2) (by omega)
  have hfin : 2 ^ 51 * v ^ 9 ≤ v ^ 100 :=
    calc 2 ^ 51 * v ^ 9 ≤ v ^ 91 * v ^ 9 := Nat.mul_le_mul_right _
          ((Nat.pow_le_pow_left fn94 51).trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
      _ = v ^ 100 := by ring
  norm_num at hfin
  exact le_pow2 hX (mul_le_pow_add2 (add_one_le_pow_add_one hX hB) hK) (by omega)

private theorem le95 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (b : ℕ) : b ≤ G b := by
  have h : b ≤ addPowAdd a b := by
    unfold addPowAdd
    exact (show b ≤ a + b + 2 by omega).trans (Nat.le_self_pow (by positivity) _)
  exact h.trans (hG.2 b)

private theorem le_pow8 {G : ℕ → ℕ} (h : ∀ b, b ≤ G b) : ∀ m b, b ≤ G^[m] b
  | 0, _ => le_rfl
  | m + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (le_pow8 h m b).trans (h _)

private theorem add_pow_le10 {a : ℕ} {G G' : ℕ → ℕ} (h : Pred28 a G G') (y : ℕ) :
    (y + 2) ^ 100 ≤ G' y := by
  have h₁ : (y + 2) ^ 100 ≤ addPowAdd a y := by
    unfold addPowAdd
    exact (Nat.pow_le_pow_left (show y + 2 ≤ a + y + 2 by omega) 100).trans
      (Nat.pow_le_pow_right (by omega)
        (le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)))
  have h₂ : G y ≤ G^[9] y := by
    rw [Function.iterate_succ_apply]
    exact le_pow8 (le95 h.1) 8 _
  exact h₁.trans ((h.1.2 y).trans (h₂.trans (h.2 y)))

private theorem pow_add_one_le_mulAdd {y k : ℕ} (hyk : y ≤ k) : y ^ 2 + 1 ≤
    NSOneLeOne.mulAddOne10 k := by
  have hS : 1 ≤ NSOneLeOne.mulAddPowMulAdd k k + NSOneLeOne.mulAddPowDefMulAdd k +
      NSOneLeOne.mulAddOnePowDef k := by
    have : 0 < NSOneLeOne.mulAddOnePowDef k :=
        by unfold NSOneLeOne.mulAddOnePowDef; positivity
    omega
  have h : (k + 1) ^ 2 ≤ NSOneLeOne.mulAddOne10 k := by
    unfold NSOneLeOne.mulAddOne10
    calc (k + 1) ^ 2 = 1 * (k + 1) ^ 2 * 1 := by ring
      _ ≤ 32 * (k + 1) ^ 2 * (NSOneLeOne.mulAddPowMulAdd     k k +
          NSOneLeOne.mulAddPowDefMulAdd k + NSOneLeOne.mulAddOnePowDef     k) := by
            gcongr; omega
  exact le_trans (by nlinarith) h

theorem holdsWith : HoldsWithBoundIntCriterionCriterionBound := by
  unfold HoldsWithBoundIntCriterionCriterionBound PredImpStructure FintypeAddCardAddCard
  intro x2 pass a G G' step d ι κ _ _ n s y k hy hyk hn
  have hι : Fintype.card ι ≤ y := by omega
  have hκ : Fintype.card κ ≤ y := by omega
  have hd : d ≤ y := by omega
  have hny : n ≤ y := by omega
  have hs : s ≤ y := by omega
  have h10 : k ≤ NSOneLeOne.mulAddOne10 k := (Nat.le_self_pow
      (by norm_num) k).trans (NSOneLeOne.pow_le_mulAdd k)
  have hA := pow_add_one_le_mulAdd hyk
  have h11 : ∀ {α : Type} [Fintype α], Fintype.card α ≤ y →
      Fintype.card (α × Fin d) ≤ y ^ 2 + 1 := fun {α} _ h => by
    rw [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul h hd]
  have hC := x2 (ι × Fin d) (κ × Fin d) Unit n s (y ^ 2 + 1)
      (NSOneLeOne.mulAddOne10 k) (h11 hι) (h11 hκ)
    (by rw [Fintype.card_unit]; omega) (by omega) hA hn (hny.trans (hyk.trans h10))
    (hs.trans (hyk.trans h10))
  have hO := pass.2 d ι κ n s k _ _ (hι.trans hyk) (hκ.trans hyk) (hd.trans hyk) hn (hny.trans hyk)
    (hs.trans hyk) hC
  have hB := (criterionBound_liftBound_pow_add hs hny hyk).trans
    (Nat.pow_le_pow_right (by omega) (add_pow_le10 step y))
  have pos : 0 < NSOneLeOne.mulAddOne10 k := by
    unfold NSOneLeOne.mulAddOne10 NSOneLeOne.mulAddPowDefMulAdd
    positivity
  exact SubspaceTheorem2.fieldCriterion hO
    ((Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ pos).trans hB)) hB

end ExplicitBounds2.NS393.Zero4
