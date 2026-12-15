module

public import Arithmetic.CoreLib.ImpZero.GeodPtEqAbsSubAbsMul

@[expose] public section

open Set

namespace CoreLib

namespace NSEq29
variable {P : Type}

theorem add_mul_pow_le (F : ImpZeroImp P) {x c v : P} {p q : ℝ} (h₁ : F.d x c = p) (h₂ : F.d c v = q) (h : F.d x v = p + q)
    (z : P) : (p + q) * F.d c z ^ 2 ≤ q * F.d x z ^ 2 + p * F.d v z ^ 2 - p * q * (p + q) := by
  have hp : 0 ≤ p := h₁ ▸ F.zero_le22 _ _
  have hq : 0 ≤ q := h₂ ▸ F.zero_le22 _ _
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · obtain rfl : p = 0 := by linarith
    obtain rfl : q = 0 := by linarith
    simp
  have hr : p / (p + q) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h0).2 (by linarith)⟩
  have key := F.fn50 (x := x) (v := v) (c := c) hr (by rw [h₁, h]; field_simp)
    (by rw [h₂, h]; field_simp; ring) z
  have := mul_le_mul_of_nonneg_left key h0.le
  refine this.trans_eq ?_
  rw [h]
  field_simp
  ring

structure EqPowEq (F : ImpZeroImp P) (L : ℝ) (A B C D : P) : Prop where
  field15 : F.d A B = L
  field31 : F.d B C = L
  cd : F.d C D = L
  eq64 : F.d D A = L
  ac : F.d A C ^ 2 = 2 * L ^ 2
  field34 : F.d B D ^ 2 = 2 * L ^ 2

theorem eqPow2 (F : ImpZeroImp P) {L : ℝ} {A B C D : P} (field15 : F.d A B ≤ L) (field31 : F.d B C ≤ L)
    (cd : F.d C D ≤ L) (eq64 : F.d D A ≤ L) (h : 2 * √2 * L ≤ F.d A C + F.d B D) : EqPowEq F L A B C D := by
  have hL : 0 ≤ L := (F.zero_le22 _ _).trans field15
  have hq := F.aux22 A B C D
  have hs : 8 * L ^ 2 ≤ (F.d A C + F.d B D) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, show (2 : ℝ) ^ 2 * 2 = 8 by norm_num] at this
  have h1 := pow_le_pow_left₀ (F.zero_le22 _ _) field15 2
  have h2 := pow_le_pow_left₀ (F.zero_le22 _ _) field31 2
  have h3 := pow_le_pow_left₀ (F.zero_le22 _ _) cd 2
  have h4 := pow_le_pow_left₀ (F.zero_le22 _ _) eq64 2
  have hd : (F.d A C - F.d B D) ^ 2 ≤ 0 := by nlinarith
  have he : F.d A C = F.d B D := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hd (sq_nonneg _)))
  rw [he] at hq hs
  have side : ∀ {s : ℝ}, 0 ≤ s → s ≤ L → L ^ 2 ≤ s ^ 2 → s = L := fun h0 h1 h2 =>
    le_antisymm h1 (le_of_sq_le_sq h2 h0)
  refine ⟨side (F.zero_le22 _ _) field15 ?_, side (F.zero_le22 _ _) field31 ?_, side (F.zero_le22 _ _) cd ?_,
    side (F.zero_le22 _ _) eq64 ?_, ?_, ?_⟩
  all_goals try rw [he]
  all_goals nlinarith

namespace EqPowEq
variable {F : ImpZeroImp P} {G : ImpZero P} {L : ℝ} {A B C D : P}

theorem zero_le29 (h : EqPowEq F L A B C D) : 0 ≤ L := h.field15 ▸ F.zero_le22 _ _

theorem aux344 (h : EqPowEq F L A B C D) : EqPowEq F L B C D A :=
  ⟨h.field31, h.cd, h.eq64, h.field15, h.field34, F.eq137 A C ▸ h.ac⟩

theorem aux218 (h : EqPowEq F L A B C D) : EqPowEq F L B A D C :=
  ⟨F.eq137 A B ▸ h.field15, F.eq137 D A ▸ h.eq64, F.eq137 C D ▸ h.cd, F.eq137 B C ▸ h.field31, h.field34, h.ac⟩

theorem pow_div_le_geodPt (h : EqPowEq G.toImpZeroImp L A B C D) : L ^ 2 / 2 ≤ G.d (G.geodPt A C (1 / 2)) B ^ 2 := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨h₁, h₂⟩ := G.memIccZero A C _ hr
  have hD := G.fn50 hr h₁ h₂ D
  have ht := G.le_add4 B (G.geodPt A C (1 / 2)) D
  rw [G.eq137 A D, h.eq64, h.cd, h.ac] at hD
  rw [G.eq137 B (G.geodPt A C (1 / 2))] at ht
  have := pow_le_pow_left₀ (G.zero_le22 _ _) ht 2
  rw [h.field34] at this
  nlinarith [sq_nonneg (G.d (G.geodPt A C (1 / 2)) B - G.d (G.geodPt A C (1 / 2)) D)]

theorem one_sub_mul_le_geodPt (h : EqPowEq G.toImpZeroImp L A B C D) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 - t) * L ≤ G.d (G.geodPt A C t) B := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have hL := h.zero_le29
  rcases hL.eq_or_lt with rfl | hL'
  · simpa using G.zero_le22 _ _
  have he : 0 < G.d A C := by
    refine (G.zero_le22 _ _).lt_of_ne' fun h0 => ?_
    have := h.ac
    rw [h0] at this
    nlinarith
  have e₁ : G.d (G.geodPt A C t) (G.geodPt A C (1 / 2)) = (1 / 2 - t) * G.d A C := by
    rw [G.geodPt_eq_abs_sub_abs_mul A C ht hr, abs_of_nonpos (by linarith), neg_sub]
  have key := add_mul_pow_le G.toImpZeroImp e₁ (G.memIccZero A C _ hr).2 (by rw [(G.memIccZero A C t ht).2]; ring) B
  rw [G.eq137 C B, h.field31] at key
  have hm := mul_le_mul_of_nonneg_left h.pow_div_le_geodPt (show 0 ≤ 1 - t by linarith)
  have h6 : (1 - t) * G.d (G.geodPt A C (1 / 2)) B ^ 2 ≤ G.d (G.geodPt A C t) B ^ 2 / 2 + (1 / 2 - t) * L ^ 2 -
      (1 / 2 - t) * (1 - t) * G.d A C ^ 2 / 2 := le_of_mul_le_mul_left (by linarith) he
  rw [h.ac] at h6
  refine le_of_sq_le_sq ?_ (G.zero_le22 _ _)
  nlinarith [sq_nonneg (t * L)]

theorem pow_mul_one_sub (h : EqPowEq G.toImpZeroImp L A B C D) {u : P} {r : ℝ} (hr : 0 ≤ r) (h₁ : G.d A u = r * L)
    (h₂ : G.d u B = (1 - r) * L) : L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 := by
  have hL := h.zero_le29
  have key : ∀ t, 0 < t → t ≤ 1 / 2 → L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 + t * (2 * L ^ 2) := fun t h0 h1 => by
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0.le, by linarith⟩
    have h6 := G.fn50 ht (G.memIccZero A C t ht).1 (G.memIccZero A C t ht).2 u
    have x2 := G.le_add4 (G.geodPt A C t) u B
    have hB := h.one_sub_mul_le_geodPt h0.le h1
    rw [h₁, h.ac, G.eq137 C u] at h6
    have hu : (r - t) * L ≤ G.d (G.geodPt A C t) u := by linarith
    have := mul_le_mul_of_nonneg_left hu (mul_nonneg hr hL)
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith [sq_nonneg (G.d (G.geodPt A C t) u - r * L)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : 0 < 2 * L ^ 2 + 1 := by positivity
  refine (key (min (1 / 2) (ε / (2 * L ^ 2 + 1))) (by positivity) (min_le_left ..)).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  nlinarith

theorem le203 (h : EqPowEq G.toImpZeroImp L A B C D) {z u : P} {r : ℝ} (hr : r ≤ 1) (z₁ : G.d A z = r * L)
    (z₂ : G.d z B = (1 - r) * L) (u₁ : G.d D u = r * L) (powMulAddPowAdd : G.d u C = (1 - r) * L) : L ≤ G.d z u := by
  have hz := h.aux218.pow_mul_one_sub (u := z) (r := 1 - r) (by linarith) (G.eq137 z B ▸ z₂)
    (by rw [G.eq137, z₁]; ring)
  have hu := h.aux344.aux344.pow_mul_one_sub (u := u) (r := 1 - r) (by linarith) (G.eq137 u C ▸ powMulAddPowAdd)
    (by rw [G.eq137, u₁]; ring)
  have hq := G.aux22 A z u D
  rw [z₁, G.eq137 u D, u₁, h.eq64, G.eq137 A u] at hq
  refine le_of_sq_le_sq ?_ (G.zero_le22 _ _)
  nlinarith

end EqPowEq

end NSEq29

end CoreLib
