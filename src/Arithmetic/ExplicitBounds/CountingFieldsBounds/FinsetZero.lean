import Arithmetic.ExplicitBounds.CountingFieldsBounds.ElimEqGtRenameOne
import Arithmetic.ExplicitBounds.CountingFieldsBounds.CardLePowCard

section

noncomputable section
namespace ExplicitBounds2.CountingFieldsBounds2.TowerConstants2.FinsetZeroImpFintypeImp
open _root_.AbcStatement2
open Fintype (card)

theorem tower2_add_one_le_tower2_add_one (h x : ℕ) : tower2 h x + 1 ≤ tower2 h (x + 1) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    show 2 ^ tower2 h x + 1 ≤ 2 ^ tower2 h (x + 1)
    calc 2 ^ tower2 h x + 1 ≤ 2 ^ (tower2 h x + 1) := by
          rw [pow_succ]; have : 1 ≤ 2 ^ tower2 h x := Nat.one_le_two_pow; omega
      _ ≤ 2 ^ tower2 h (x + 1) := Nat.pow_le_pow_right two_pos ih

theorem tower2_le_tower2_2 {h x y : ℕ} (hxy : x ≤ y) : tower2 h x ≤ tower2 h y := by
  induction h with
  | zero => exact hxy
  | succ h ih => exact Nat.pow_le_pow_right two_pos ih

theorem tower2_le_tower2_add (h k x : ℕ) : tower2 h x ≤ tower2 (h + k) x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    refine ih.trans ?_
    rw [← Nat.add_assoc]
    show tower2 (h + k) x ≤ 2 ^ tower2 (h + k) x
    exact (@Nat.lt_two_pow_self (tower2 (h + k) x)).le

theorem tower2_add_pow_le_tower2_add_one (h x : ℕ) : tower2 (h + 2) x ^ 2 ≤ tower2 (h + 2) (x + 1) := by
  show (2 ^ 2 ^ tower2 h x) ^ 2 ≤ 2 ^ 2 ^ tower2 h (x + 1)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right two_pos ?_
  calc 2 ^ tower2 h x * 2 = 2 ^ (tower2 h x + 1) := (pow_succ 2 _).symm
    _ ≤ 2 ^ tower2 h (x + 1) := Nat.pow_le_pow_right two_pos (tower2_add_one_le_tower2_add_one h x)

theorem mul_add_one_le {G : ℕ} (hG : 3 ≤ G) : 2 * G + 1 ≤ 2 ^ G := by
  induction G, hG using Nat.le_induction with
  | base => norm_num
  | succ G _ ih => rw [pow_succ]; omega

theorem mul_pow_mul_pow_add_pow_add {a k F : ℕ} (hk : k + 1 + 1 ≤ F) (ha : 8 * a ^ 2 ≤ 2 ^ F)
    (hF : 2 * F * F ≤ 2 ^ F) :
    (4 * (2 * a ^ 2) * (2 ^ F + 2) ^ (k + 1) + 2) ^ 2 ^ F ≤ 2 ^ (2 ^ F * 2 ^ F) := by
  have h10 : F < 2 ^ F := @Nat.lt_two_pow_self F
  have h2 : 2 ^ (F + 1) = 2 ^ F * 2 := pow_succ 2 F
  generalize 2 ^ F = E at ha hF h10 h2 ⊢
  have h11 : E + 2 ≤ 2 ^ (F + 1) := by omega
  have hP : 1 ≤ (E + 2) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have hm : 4 * (2 * a ^ 2) * (E + 2) ^ (k + 1) + 2 ≤ (2 ^ (F + 1)) ^ (k + 1 + 1) := by
    calc 4 * (2 * a ^ 2) * (E + 2) ^ (k + 1) + 2 ≤ (E + 2) ^ (k + 1) * (E + 2) := by
          nlinarith [Nat.mul_le_mul_right ((E + 2) ^ (k + 1)) ha]
      _ = (E + 2) ^ (k + 1 + 1) := (pow_succ _ _).symm
      _ ≤ (2 ^ (F + 1)) ^ (k + 1 + 1) := Nat.pow_le_pow_left h11 _
  have h6 : (F + 1) * (k + 1 + 1) * E ≤ E * E := by
    apply Nat.mul_le_mul_right
    nlinarith [Nat.mul_le_mul_left (F + 1) hk]
  calc (4 * (2 * a ^ 2) * (E + 2) ^ (k + 1) + 2) ^ E ≤ ((2 ^ (F + 1)) ^ (k + 1 + 1)) ^ E :=
        Nat.pow_le_pow_left hm _
    _ = 2 ^ ((F + 1) * (k + 1 + 1) * E) := by rw [← pow_mul, ← pow_mul, Nat.mul_assoc]
    _ ≤ 2 ^ (E * E) := Nat.pow_le_pow_right two_pos h6

theorem mul_pow_mul_towerMul {a : ℕ} (ha : 1 ≤ a) :
    (4 * (2 * a ^ 2) * (tower2MulAdd (243 * a ^ 3 + 2) + 2) ^ (40 * a ^ 2 + 1) + 2) ^ tower2MulAdd
      (243 * a ^ 3 + 2) ≤ tower2 4 (10 ^ 7 * a ^ 6) := by
  have hx1 : 100 * (243 * a ^ 3 + 2 + 1) ^ 2 + 1 ≤ 10 ^ 7 * a ^ 6 := by
    have h3 : 1 ≤ a ^ 3 := Nat.one_le_pow _ _ ha
    have h8 : a ^ 6 = a ^ 3 * a ^ 3 := by ring
    rw [h8]
    nlinarith [Nat.mul_le_mul h3 h3, Nat.mul_le_mul_left (a ^ 3) h3]
  have hx2 : 40 * a ^ 2 + 1 + 1 ≤ 100 * (243 * a ^ 3 + 2 + 1) ^ 2 := by
    have h23 : a ^ 2 ≤ a ^ 3 := Nat.pow_le_pow_right ha (by norm_num)
    nlinarith
  have h10 : 8 * a ^ 2 ≤ 100 * (243 * a ^ 3 + 2 + 1) ^ 2 := by omega
  show (4 * (2 * a ^ 2) * (tower2 3 (100 * (243 * a ^ 3 + 2 + 1) ^ 2) + 2) ^ (40 * a ^ 2 + 1) + 2) ^
      tower2 3 (100 * (243 * a ^ 3 + 2 + 1) ^ 2) ≤ tower2 4 (10 ^ 7 * a ^ 6)
  have hsq : tower2 3 (100 * (243 * a ^ 3 + 2 + 1) ^ 2) ^ 2 ≤
      tower2 3 (100 * (243 * a ^ 3 + 2 + 1) ^ 2 + 1) :=
    tower2_add_pow_le_tower2_add_one 1 _
  have hmono : tower2 4 (100 * (243 * a ^ 3 + 2 + 1) ^ 2 + 1) ≤ tower2 4 (10 ^ 7 * a ^ 6) :=
      tower2_le_tower2_2 hx1
  generalize 100 * (243 * a ^ 3 + 2 + 1) ^ 2 = x at hx2 h10 hsq hmono ⊢
  have hG : x < tower2 1 x := @Nat.lt_two_pow_self x
  have hF : tower2 1 x < tower2 2 x := @Nat.lt_two_pow_self (tower2 1 x)
  have h11 : tower2 2 x < 2 ^ tower2 2 x := @Nat.lt_two_pow_self (tower2 2 x)
  have h14 : 2 * tower2 2 x * tower2 2 x ≤ 2 ^ tower2 2 x := by
    show 2 * 2 ^ tower2 1 x * 2 ^ tower2 1 x ≤ 2 ^ 2 ^ tower2 1 x
    calc 2 * 2 ^ tower2 1 x * 2 ^ tower2 1 x = 2 ^ (2 * tower2 1 x + 1) := by ring
      _ ≤ 2 ^ 2 ^ tower2 1 x := Nat.pow_le_pow_right two_pos (mul_add_one_le            (by omega))
  have key := mul_pow_mul_pow_add_pow_add (a := a) (k := 40 * a ^ 2) (F := tower2 2 x) (by omega) (by omega) h14
  calc _ ≤ 2 ^ (tower2 3 x * tower2 3 x) := key
    _ = 2 ^ (tower2 3 x ^ 2) := by rw [sq]
    _ ≤ 2 ^ tower2 3 (x + 1) := Nat.pow_le_pow_right two_pos hsq
    _ = tower2 4 (x + 1) := rfl
    _ ≤ tower2 4 (10 ^ 7 * a ^ 6) := hmono

theorem mul_factorial_mul_pow {a : ℕ} (ha : 1 ≤ a) :
    (2 * a).factorial * (16 * 2 ^ a * a) * (4 * a) ^ 2 ≤ tower2 4 (10 ^ 7 * a ^ 6) := by
  have hf : (2 * a).factorial ≤ 2 ^ (4 * a ^ 2) := by
    calc (2 * a).factorial ≤ (2 * a) ^ (2 * a) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (2 * a)) ^ (2 * a) := Nat.pow_le_pow_left (@Nat.lt_two_pow_self (2 * a)).le _
      _ = 2 ^ (4 * a ^ 2) := by ring
  have hA : a ≤ 2 ^ a := (@Nat.lt_two_pow_self a).le
  have h10 : 16 * 2 ^ a * a ≤ 2 ^ (2 * a + 4) := by
    calc 16 * 2 ^ a * a ≤ 16 * 2 ^ a * 2 ^ a := Nat.mul_le_mul_left _ hA
      _ = 2 ^ (2 * a + 4) := by ring
  have h4 : (4 * a) ^ 2 ≤ 2 ^ (2 * a + 4) := by
    calc (4 * a) ^ 2 ≤ (4 * 2 ^ a) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ (2 * a + 4) := by ring
  have h6 : 4 * a ^ 2 + (2 * a + 4) + (2 * a + 4) ≤ 10 ^ 7 * a ^ 6 := by
    have h2 : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
    have h8 : a ^ 2 ≤ a ^ 6 := Nat.pow_le_pow_right ha (by norm_num)
    omega
  calc (2 * a).factorial * (16 * 2 ^ a * a) * (4 * a) ^ 2
      ≤ 2 ^ (4 * a ^ 2) * 2 ^ (2 * a + 4) * 2 ^ (2 * a + 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul hf h10) h4
    _ = 2 ^ (4 * a ^ 2 + (2 * a + 4) + (2 * a + 4)) := by rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ (10 ^ 7 * a ^ 6) := Nat.pow_le_pow_right two_pos h6
    _ = tower2 1 (10 ^ 7 * a ^ 6) := rfl
    _ ≤ tower2 (1 + 3) (10 ^ 7 * a ^ 6) := tower2_le_tower2_add 1 3 _

theorem mul_le6 {a s p : ℕ} {J B C : ℝ} (ha : 1 ≤ a) (hs : s ≤ a) (hp : p ≤ a) (hJ1 : 1 ≤ J)
    (hK : ((2 * a).factorial : ℝ) * (16 * 2 ^ a * a) * (4 * a) ^ 2 ≤ J)
    (hB0 : 0 ≤ B) (hB : B ≤ Real.exp (J / (2 * a ^ 2))) (h10 : 0 ≤ C)
    (hC : C ≤ ((4 * 2 ^ a * (a * J + 1) + 3) * Real.exp (J / (4 * a ^ 2))) ^ p) :
    B ^ s * C ≤ Real.exp (J / a) := by
  have h11 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (a : ℝ) ≠ 0 := by positivity
  have h9 : 0 ≤ J := by linarith
  have h1 : 1 ≤ Real.exp (J / (2 * a ^ 2)) := Real.one_le_exp (by positivity)
  have h2 : 1 ≤ Real.exp (J / (4 * a ^ 2)) := Real.one_le_exp (by positivity)
  have hu : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
  have haJ : 1 ≤ (a : ℝ) * J := by nlinarith
  have hP : 4 * 2 ^ a * (a * J + 1) + 3 ≤ 16 * 2 ^ a * a * J := by
    have := mul_le_mul_of_nonneg_left haJ (by positivity : (0 : ℝ) ≤ 2 ^ a)
    nlinarith
  have hP0 : (0 : ℝ) ≤ 4 * 2 ^ a * (a * J + 1) + 3 := by positivity
  have hBs : B ^ s ≤ Real.exp (J / (2 * a)) := by
    calc B ^ s ≤ Real.exp (J / (2 * a ^ 2)) ^ s := pow_le_pow_left₀ hB0 hB s
      _ ≤ Real.exp (J / (2 * a ^ 2)) ^ a := pow_le_pow_right₀ h1 hs
      _ = Real.exp (J / (2 * a)) := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h14 : C ≤ Real.exp (J / (4 * a)) * Real.exp (J / (4 * a)) := by
    calc C ≤ ((4 * 2 ^ a * (a * J + 1) + 3) * Real.exp (J / (4 * a ^ 2))) ^ p := hC
      _ ≤ ((4 * 2 ^ a * (a * J + 1) + 3) * Real.exp (J / (4 * a ^ 2))) ^ a :=
        pow_le_pow_right₀ (by nlinarith) hp
      _ = (4 * 2 ^ a * (a * J + 1) + 3) ^ a * Real.exp (J / (4 * a)) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; field_simp
      _ ≤ (16 * 2 ^ a * a * J) ^ a * Real.exp (J / (4 * a)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP0 hP a) (Real.exp_pos _).le
      _ ≤ Real.exp (J / (4 * a)) * Real.exp (J / (4 * a)) :=
        mul_le_mul_of_nonneg_right
          (CountingFieldsBounds2.NSCardLePow.pow_le_exp_mul (by omega) (by positivity) (by positivity) hK)
          (Real.exp_pos _).le
  calc B ^ s * C ≤ Real.exp (J / (2 * a)) * (Real.exp (J / (4 * a)) * Real.exp (J / (4 * a))) :=
        mul_le_mul hBs h14 h10 (Real.exp_pos _).le
    _ = Real.exp (J / a) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring

end ExplicitBounds2.CountingFieldsBounds2.TowerConstants2.FinsetZeroImpFintypeImp

namespace ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
open _root_.AbcStatement2 CountingFieldsBounds2.TowerConstants2.FinsetZeroImpFintypeImp
open Fintype (card)

theorem finsetZero : FinsetZeroImpFintypeImp := by
  classical
  intro x2 x3 x4 a c M σ Φ _ _ ξ J T hσ hξ hc hM x5 tendstoAtTop hT
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have h10 : card σ = 0 := by omega
    have : IsEmpty σ := Fintype.card_eq_zero_iff.mp h10
    have h1 : T.card ≤ 1 := Finset.card_le_one.mpr fun x _ y _ => funext fun l => isEmptyElim l
    have h11 : (T.card : ℝ) ≤ 1 := by exact_mod_cast h1
    simpa using h11
  have h14 : 1 ≤ a := ha
  have h15 : (((4 * (2 * a ^ 2) * (tower2MulAdd (243 * a ^ 3 + 2) + 2) ^ (40 * a ^ 2 + 1) + 2) ^
      tower2MulAdd (243 * a ^ 3 + 2) : ℕ) : ℝ) ≤ J :=
      (Nat.cast_le.mpr (mul_pow_mul_towerMul h14)).trans tendstoAtTop
  have h16 : tower2MulAdd (243 * a ^ 3 + 2) ≠ 0 := by
    have : 1 ≤ tower2MulAdd (243 * a ^ 3 + 2) := Nat.one_le_two_pow
    omega
  have h17 : ((4 * (2 * a ^ 2) * (tower2MulAdd (243 * a ^ 3 + 2) + 2) ^ (40 * a ^ 2 + 1) : ℕ) :
      ℝ) ≤ J :=
    (Nat.cast_le.mpr ((Nat.le_add_right _ 2).trans (Nat.le_self_pow h16 _))).trans h15
  have hK : ((2 * a).factorial : ℝ) * (16 * 2 ^ a * a) * (4 * a) ^ 2 ≤ J := by
    have h' : (((2 * a).factorial * (16 * 2 ^ a * a) * (4 * a) ^ 2 : ℕ) : ℝ) ≤ J :=
      (Nat.cast_le.mpr (mul_factorial_mul_pow h14)).trans tendstoAtTop
    push_cast at h'
    exact h'
  have hJ1 : (1 : ℝ) ≤ J := by
    have : 1 ≤ tower2 4 (10 ^ 7 * a ^ 6) := Nat.one_le_two_pow
    exact le_trans (by exact_mod_cast this) tendstoAtTop
  have h9 : 0 ≤ J := by linarith
  obtain ⟨C, cell, hC, x6⟩ := x3 (2 ^ a) σ Φ ξ (a * J) (J / (4 * a ^ 2)) hξ
    (mul_nonneg (Nat.cast_nonneg a) h9) (div_nonneg h9 (by positivity))
  have hC' := hC
  push_cast at hC'
  have hcell : ∀ c', (T.filter fun e => cell e = c').card ≤
      ⌊Real.exp (J / (2 * a ^ 2))⌋₊ ^ card σ := by
    intro c'
    by_contra hlt
    push Not at hlt
    have h18 : ∀ {q}, q ∈ T.filter (fun e => cell e = c') → q ∈ T ∧ cell q = c' := fun hq =>
      Finset.mem_filter.mp hq
    obtain ⟨i, hi⟩ : ∃ i, ⌊Real.exp (J / (2 * a ^ 2))⌋₊ <
        ((T.filter fun e => cell e = c').image fun p => p i).card := by
      by_contra hno
      push Not at hno
      have := CountingFieldsBounds2.NSCardLePow.card_le_pow_card
          (T.filter fun e => cell e = c') _ hno
      omega
    have hV : ((((T.filter fun e => cell e = c').image fun p => p i).image fun z : ℤ =>
        (z : ℚ)).card) = ((T.filter fun e => cell e = c').image fun p => p i).card :=
      Finset.card_image_of_injective _ Int.cast_injective
    have hT' : Real.exp (J / ((2 * a ^ 2 : ℕ) : ℝ)) ≤
        ((((T.filter fun e => cell e = c').image fun p => p i).image fun z : ℤ => (z : ℚ)).card :
            ℝ) := by
      rw [hV]
      push_cast
      exact ((Nat.floor_lt (Real.exp_pos _).le).mp hi).le
    obtain ⟨t, htT, hnot⟩ := x2 (2 * a ^ 2) (40 * a ^ 2) (tower2MulAdd (243 * a ^ 3 + 2)) J _
      (Nat.mul_pos two_pos (pow_pos ha 2)) h17 hT'
    have h19 : ∀ j, ∃ p ∈ T.filter (fun e => cell e = c'), ((p i : ℤ) : ℚ) = t j := by
      intro j
      obtain ⟨z, hz, hzt⟩ := Finset.mem_image.mp (htT j)
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨p, hp, hzt⟩
    choose p hpS x7 using h19
    obtain ⟨e₀, he₀⟩ : (T.filter fun e => cell e = c').Nonempty := Finset.card_pos.mp (by omega)
    have hex := x4 a c M (4 * (2 * a ^ 2) * (tower2MulAdd (243 * a ^ 3 + 2) + 2) ^ (40 * a ^ 2 + 1))
        σ Φ ξ i J
      (fun o => o.elim e₀ p) hσ hξ hc hM x5 h15
      (fun j l => by
        rcases j with _ | j
        · exact (hT e₀ (h18 he₀).1).1 l
        · exact (hT (p j) (h18 (hpS j)).1).1 l)
      (fun j => by
        rcases j with _ | j
        · exact (hT e₀ (h18 he₀).1).2
        · exact (hT (p j) (h18 (hpS j)).1).2)
      (fun j => x6 (p j) e₀ (fun l =>
        ⟨(hT (p j) (h18 (hpS j)).1).1 l, (hT e₀ (h18 he₀).1).1 l⟩)
            (by rw [(h18 (hpS j)).2, (h18 he₀).2]))
    have ht : (fun j => ((p j i : ℤ) : ℚ)) = t := funext x7
    apply hnot
    rw [← ht]
    exact hex
  have hTcard : T.card ≤ ⌊Real.exp (J / (2 * a ^ 2))⌋₊ ^ card σ * C :=
    calc T.card ≤ ⌊Real.exp (J / (2 * a ^ 2))⌋₊ ^ card σ * (T.image cell).card :=
          Finset.card_le_mul_card_image T _ fun c' _ => hcell c'
      _ ≤ ⌊Real.exp (J / (2 * a ^ 2))⌋₊ ^ card σ * C :=
          Nat.mul_le_mul_left _ (by simpa using Finset.card_le_univ (T.image cell))
  have hTR : (T.card : ℝ) ≤ (⌊Real.exp (J / (2 * a ^ 2))⌋₊ : ℝ) ^ card σ * C := by
    exact_mod_cast hTcard
  exact hTR.trans (mul_le6 h14 (by omega) (by omega) hJ1 hK (Nat.cast_nonneg _)
    (Nat.floor_le (Real.exp_pos _).le) (Nat.cast_nonneg _) hC')

end ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
