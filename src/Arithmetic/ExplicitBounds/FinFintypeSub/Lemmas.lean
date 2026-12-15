import Arithmetic.ExplicitBounds.FinFintypeSub.FintypeDecidableImpImpFintype

section

namespace ExplicitBounds2.NS393.FinFintypeSub
open NS393.Zero4 NS393.NSAddLePow

namespace LeImpLeImpLe

theorem pow_le_pow6 {B m n : ℕ} (hB : 1 ≤ B) (h : m ≤ n) : B ^ m ≤ B ^ n :=
  Nat.pow_le_pow_right hB h

theorem le_pow15 {B c : ℕ} (k : ℕ) (hB : 2 ≤ B) (hc : c ≤ 2 ^ k) : c ≤ B ^ k :=
  hc.trans (Nat.pow_le_pow_left hB k)

theorem pow_le_pow_mul2 {B k : ℕ} (hB : 1 ≤ B) (hk : 1 ≤ k) : B ≤ B ^ k := by
  simpa using pow_le_pow6 hB hk

theorem add_pow_le5 {a B : ℕ} (h : a + 2 ≤ B) : a ^ 3 + 12 * a + 8 ≤ B ^ 3 := by
  have h3 : (a + 2) ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left h 3
  have h10 : (a + 2) ^ 3 = a ^ 3 + 6 * a ^ 2 + 12 * a + 8 := by ring
  omega

theorem mul_pow_add_mul_add_le_pow {a B : ℕ} (h : a + 2 ≤ B) : 2 * a ^ 3 + 2 * a + 2 ≤ B ^ 4 := by
  have h3 := add_pow_le5 h
  have e : B ^ 4 = B * B ^ 3 := by ring
  have h2 : 2 * B ^ 3 ≤ B * B ^ 3 := Nat.mul_le_mul_right _ (by omega)
  omega

theorem mulAdd_le_pow_mul_add {a B N s' W : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hs : s' ≤ a)
    (hW : W ≤ a ^ 3) :
    mulAddOne3 N s' W ≤ B ^ (6 * a + 4) := by
  unfold mulAddOne3
  have hB1 : 1 ≤ B := by omega
  have h10 : 2 * W + 1 ≤ B ^ 4 := by have := mul_pow_add_mul_add_le_pow hB; omega
  have h1 : (2 * W + 1) ^ N ≤ B ^ (4 * a) :=
    calc (2 * W + 1) ^ N ≤ (B ^ 4) ^ N := Nat.pow_le_pow_left h10 N
      _ = B ^ (4 * N) := by rw [← pow_mul]
      _ ≤ B ^ (4 * a) := pow_le_pow6 hB1 (by omega)
  have h2 : (N + 1) ^ (N + s' + 1) ≤ B ^ (2 * a + 1) :=
    calc (N + 1) ^ (N + s' + 1) ≤ B ^ (N + s' + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ B ^ (2 * a + 1) := pow_le_pow6 hB1 (by omega)
  have h11 : 6 ≤ B ^ 3 := le_pow15 3 (by omega) (by norm_num)
  calc 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) ≤ B ^ 3 * B ^ (4 * a) * B ^ (2 * a + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul h11 h1) h2
    _ = B ^ (6 * a + 4) := by rw [← pow_add, ← pow_add]; ring_nf

theorem mulAdd_le_pow_mul2 {a B N s' W : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hs : s' ≤ a)
    (hW : W ≤ a ^ 3) :
    mulAddOne6 N s' W ≤ B ^ (6 * a + 10) := by
  unfold mulAddOne6
  have hc := mulAdd_le_pow_mul_add hB hN hs hW
  have h1 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : mulAddOne3 N s' W + 1 ≤ 2 * B ^ (6 * a + 4) := by
    have := Nat.one_le_pow (6 * a + 4) B (by omega)
    omega
  have h6 : 16 ≤ B ^ 4 := le_pow15 4 (by omega) (by norm_num)
  calc 8 * (N + 1) ^ 2 * (mulAddOne3 N s' W + 1) ≤ 8 * B ^ 2 * (2 * B ^ (6 * a + 4)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 h1) h2
    _ = 16 * (B ^ 2 * B ^ (6 * a + 4)) := by ring
    _ ≤ B ^ 4 * (B ^ 2 * B ^ (6 * a + 4)) := Nat.mul_le_mul_right _ h6
    _ = B ^ (6 * a + 10) := by rw [← pow_add, ← pow_add]; ring_nf

theorem addMul_le_pow {a B N W D l' : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3) (hD : D ≤ W)
    (hl : l' ≤ D) : addMulAdd4 N W D l' ≤ B ^ 8 := by
  unfold addMulAdd4
  have h2 : W + N + 2 ≤ B ^ 3 := by have := add_pow_le5 hB; omega
  have h3 : D + l' + 2 ≤ B ^ 4 := by have := mul_pow_add_mul_add_le_pow hB; omega
  calc (N + 2) * (W + N + 2) * (D + l' + 2) ≤ B * B ^ 3 * B ^ 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) h2) h3
    _ = B ^ 8 := by ring

theorem addOne_le_pow {a g B N : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) : addOneMulAddDef N g ≤
    B ^ 3 := by
  unfold addOneMulAddDef
  calc (N + 1) * (2 * g + N + 2) ≤ B * (2 * B) := Nat.mul_le_mul (by omega) (by omega)
    _ = 2 * B * B := by ring
    _ ≤ B * B * B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = B ^ 3 := by ring

theorem mulAdd_le_pow {a g B N W D l' : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3)
    (hD : D ≤ W)
    (hl : l' ≤ D) : mulAddMulAddFinFintype N g W D l' ≤ B ^ 12 := by
  unfold mulAddMulAddFinFintype
  have hB1 : 1 ≤ B := by omega
  have hcs := addMul_le_pow (by omega : a + 2 ≤ B) hN hW hD hl
  have x2 := addOne_le_pow hB hN
  have hNN : N * N ≤ B ^ 2 := by
    calc N * N ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
      _ = B ^ 2 := by ring
  have h8 : B ^ 3 ≤ B ^ 8 := pow_le_pow6 hB1 (by norm_num)
  have h10 : B ^ 2 ≤ B ^ 8 := pow_le_pow6 hB1 (by norm_num)
  have h9 : 4 ≤ B ^ 8 := le_pow15 8 (by omega) (by norm_num)
  have h6 : 16 ≤ B ^ 4 := le_pow15 4 (by omega) (by norm_num)
  calc 4 * (addMulAdd4 N W D l' + addOneMulAddDef N g + N * N + 4) ≤ 16 * B ^ 8 := by omega
    _ ≤ B ^ 4 * B ^ 8 := Nat.mul_le_mul_right _ h6
    _ = B ^ 12 := by ring

theorem mulAdd_le_pow3 {a g B N W D l' : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3)
    (hD : D ≤ W)
    (hl : l' ≤ D) : mulAddMul3 N g W D l' ≤ B ^ 23 := by
  unfold mulAddMul3
  have hB1 : 1 ≤ B := by omega
  have hcs := addMul_le_pow (by omega : a + 2 ≤ B) hN hW hD hl
  have x2 := addOne_le_pow hB hN
  have h8 : B ^ 3 ≤ B ^ 8 := pow_le_pow6 hB1 (by norm_num)
  have h9 : 3 ≤ B ^ 8 := le_pow15 8 (by omega) (by norm_num)
  have h1 : addMulAdd4 N W D l' + addOneMulAddDef N g + 3 ≤ 3 * B ^ 8 := by omega
  have h2 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h3 : addOneMulAddDef N g + g + 2 ≤ 2 * B ^ 3 := by
    have := pow_le_pow_mul2 hB1 (by norm_num : 1 ≤ 3)
    omega
  have h10 : 600 ≤ B ^ 10 := le_pow15 10 (by omega) (by norm_num)
  calc 100 * (addMulAdd4 N W D l' + addOneMulAddDef N g + 3) * (N + 1) ^ 2 * (addOneMulAddDef N g + g + 2)
      ≤ 100 * (3 * B ^ 8) * B ^ 2 * (2 * B ^ 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 100 h1) h2) h3
    _ = 600 * B ^ 13 := by ring
    _ ≤ B ^ 10 * B ^ 13 := Nat.mul_le_mul_right _ h10
    _ = B ^ 23 := by ring

end LeImpLeImpLe

open LeImpLeImpLe in
theorem leImp21 : LeImpLeImpLe := by
  intro a g N s' W D l' hN hs hW hD hl
  unfold addPowMul addPowAdd
  obtain ⟨B, h10⟩ : ∃ B, a + g + 2 = B := ⟨_, rfl⟩
  rw [h10]
  have hB : a + g + 2 ≤ B := h10.le
  have h11 : a + 2 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have h14 : 2 ≤ B := by omega
  have hvc := mulAdd_le_pow_mul2 h11 hN hs hW
  have hvs := mulAdd_le_pow3 hB hN hW hD hl
  have x3 := mulAdd_le_pow hB hN hW hD hl
  have hcc := mulAdd_le_pow_mul_add h11 hN hs hW
  have hpos : ∀ k, 1 ≤ B ^ k := fun k => Nat.one_le_pow k B (by omega)
  have h15 : 8 ≤ B ^ 3 := le_pow15 3 h14 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1 : B ^ (6 * a + 10) ≤ B ^ (6 * a + 49) := pow_le_pow6 hB1 (by omega)
    have h2 : 2 * B ^ (6 * a + 49) ≤ B ^ (6 * a + 50) :=
      calc 2 * B ^ (6 * a + 49) ≤ B * B ^ (6 * a + 49) := Nat.mul_le_mul_right _ h14
        _ = B ^ (6 * a + 50) := by rw [← pow_succ']
    have h3 : 2 * B ≤ B ^ (6 * a + 49) :=
      calc 2 * B ≤ B * B := Nat.mul_le_mul_right _ h14
        _ = B ^ 2 := by ring
        _ ≤ B ^ (6 * a + 49) := pow_le_pow6 hB1 (by omega)
    omega
  · exact hvs.trans (pow_le_pow6 hB1 (by omega))
  ·
    have h1 : mulAddMulAddFinFintype N g W D l' + 1 ≤ 2 * B ^ 12 := by have := hpos 12; omega
    have h2 : mulAddOne6 N s' W * mulAddMul3 N g W D l' + 1 ≤ 2 * (B ^ (6 * a + 10) * B ^ 23) := by
      have h := Nat.mul_le_mul hvc hvs
      have := Nat.mul_le_mul (hpos (6 * a + 10)) (hpos 23)
      omega
    calc 2 * (mulAddMulAddFinFintype N g W D l' + 1) * (mulAddOne6 N s' W * mulAddMul3 N g W D l' + 1)
        ≤ 2 * (2 * B ^ 12) * (2 * (B ^ (6 * a + 10) * B ^ 23)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
      _ = 8 * (B ^ 12 * (B ^ (6 * a + 10) * B ^ 23)) := by ring
      _ ≤ B ^ 3 * (B ^ 12 * (B ^ (6 * a + 10) * B ^ 23)) := Nat.mul_le_mul_right _ h15
      _ = B ^ (6 * a + 48) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
      _ ≤ B ^ (6 * a + 50) := pow_le_pow6 hB1 (by omega)
  ·
    have h1 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : B ^ 2 ≤ B ^ (6 * a + 4) := pow_le_pow6 hB1 (by omega)
    have := hpos 2
    calc mulAddOne3 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ 8 * B ^ (6 * a + 4) := by omega
      _ ≤ B ^ 3 * B ^ (6 * a + 4) := Nat.mul_le_mul_right _ h15
      _ = B ^ (6 * a + 7) := by rw [← pow_add]; ring_nf
      _ ≤ B ^ (6 * a + 50) := pow_le_pow6 hB1 (by omega)
  ·
    have hc := add_pow_le5 h11
    have ht := mul_pow_add_mul_add_le_pow h11
    have h16 : W + 1 ≤ B ^ 3 := by omega
    have h1 : D + l' + N + 2 ≤ B ^ 4 := by omega
    have h4 : 4 ≤ B ^ 2 := le_pow15 2 h14 (by norm_num)
    calc 4 * (W + 1) * (D + l' + N + 2) ≤ B ^ 2 * B ^ 3 * B ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul h4 h16) h1
      _ = B ^ 9 := by ring
      _ ≤ B ^ (6 * a + 50) := pow_le_pow6 hB1 (by omega)
  ·
    exact pow_le_pow6 hB1 (by nlinarith)

end ExplicitBounds2.NS393.FinFintypeSub
