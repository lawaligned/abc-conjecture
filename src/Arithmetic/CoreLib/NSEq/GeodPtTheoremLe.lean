module

public import Arithmetic.CoreLib.NSEq.OneSubMulLeGeodPt

@[expose] public section

open Set

namespace CoreLib

namespace NSEq29
variable {P : Type} {F : ImpZeroImp P} {G : ImpZero P} {L : ℝ} {A B C D : P}

def geodPtTheoremLe (G : ImpZero P) (A B C D : P) (x y : ℝ) : P := G.geodPt (G.geodPt A B x) (G.geodPt D C x) y

theorem geodPt_le (field31 : G.d B C ≤ L) (eq64 : G.d D A ≤ L) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.geodPt A B x) (G.geodPt D C x) ≤ L := by
  have h := G.geodPt_le_one_sub_mul_add_mul A B D C hx
  rw [G.eq137 A D] at h
  nlinarith [hx.1, hx.2]

theorem geodPt_le_abs_sub (field15 : G.d A B ≤ L) (field31 : G.d B C ≤ L) (cd : G.d C D ≤ L) (eq64 : G.d D A ≤ L)
    {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1)
    (hy' : y' ∈ Icc (0 : ℝ) 1) :
    G.d (geodPtTheoremLe G A B C D x y) (geodPtTheoremLe G A B C D x' y') ≤ |x - x'| * L + |y - y'| * L := by
  refine (G.le_add4 _ (geodPtTheoremLe G A B C D x' y) _).trans (add_le_add ?_ ?_)
  · have h := G.geodPt_le_one_sub_mul_add_mul (G.geodPt A B x) (G.geodPt D C x) (G.geodPt A B x') (G.geodPt D C x') hy
    rw [G.geodPt_eq_abs_sub_abs_mul A B hx hx', G.geodPt_eq_abs_sub_abs_mul D C hx hx', G.eq137 D C] at h
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left field15 (abs_nonneg (x - x'))) (sub_nonneg.2 hy.2)
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cd (abs_nonneg (x - x'))) hy.1
    unfold geodPtTheoremLe
    linarith
  · rw [geodPtTheoremLe, geodPtTheoremLe, G.geodPt_eq_abs_sub_abs_mul _ _ hy hy']
    exact mul_le_mul_of_nonneg_left (geodPt_le field31 eq64 hx') (abs_nonneg _)

theorem geodPt_pow_le_pow_mul_sub_pow {u v p : P} {r s h : ℝ} (hL : 0 ≤ L) (huv : L ≤ G.d u v) (hr : r ∈ Icc (0 : ℝ) 1)
    (hu : G.d u p ^ 2 ≤ L ^ 2 * (s ^ 2 + h)) (fn94 : G.d v p ^ 2 ≤ L ^ 2 * ((1 - s) ^ 2 + h)) :
    G.d (G.geodPt u v r) p ^ 2 ≤ L ^ 2 * ((r - s) ^ 2 + h) := by
  have x2 := G.fn50 hr (G.memIccZero u v r hr).1 (G.memIccZero u v r hr).2 p
  have h₁ := mul_le_mul_of_nonneg_left hu (sub_nonneg.2 hr.2)
  have h₂ := mul_le_mul_of_nonneg_left fn94 hr.1
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL huv 2) (mul_nonneg hr.1 (sub_nonneg.2 hr.2))
  linarith

structure Eq7 (F : ImpZeroImp P) (L : ℝ) (A B C D p : P) (ξ η : ℝ) : Prop where
  a : F.d A p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + η ^ 2)
  b : F.d B p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + η ^ 2)
  c : F.d C p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + (1 - η) ^ 2)
  d : F.d D p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + (1 - η) ^ 2)

namespace EqPowEq

theorem geodPt_eq2 (h : EqPowEq G.toImpZeroImp L A B C D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.geodPt A B x) (G.geodPt D C x) = L := by
  have sumMemRangeNatDegreeAdd : G.d D C = L := G.eq137 C D ▸ h.cd
  refine le_antisymm (geodPt_le h.field31.le h.eq64.le hx) (h.le203 hx.2 ?_ ?_ ?_ ?_)
  exacts [h.field15 ▸ (G.memIccZero A B x hx).1, h.field15 ▸ (G.memIccZero A B x hx).2, sumMemRangeNatDegreeAdd ▸ (G.memIccZero D C x hx).1,
    sumMemRangeNatDegreeAdd ▸ (G.memIccZero D C x hx).2]

theorem geodPt_pow_le_pow2 (h : EqPowEq G.toImpZeroImp L A B C D) {p : P} {ξ η x y : ℝ} (hp : Eq7 G.toImpZeroImp L A B C D p ξ η)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (geodPtTheoremLe G A B C D x y) p ^ 2 ≤ L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  have h₁ := geodPt_pow_le_pow_mul_sub_pow h.zero_le29 h.field15.ge hx hp.a hp.b
  have h₂ := geodPt_pow_le_pow_mul_sub_pow h.zero_le29 (G.eq137 C D ▸ h.cd.ge) hx hp.d hp.c
  rw [add_comm] at h₁ h₂ ⊢
  exact geodPt_pow_le_pow_mul_sub_pow h.zero_le29 (h.geodPt_eq2 hx).ge hy h₁ h₂

theorem zero12 (h : EqPowEq F L A B C D) : Eq7 F L A B C D A 0 0 :=
  ⟨by simp [F.eq_zero44], by simp [F.eq137 B A, h.field15], by rw [F.eq137, h.ac]; linarith, by simp [h.eq64]⟩

theorem one_zero (h : EqPowEq F L A B C D) : Eq7 F L A B C D B 1 0 :=
  ⟨by simp [h.field15], by simp [F.eq_zero44], by simp [F.eq137 C B, h.field31], by rw [F.eq137, h.field34]; linarith⟩

theorem one17 (h : EqPowEq F L A B C D) : Eq7 F L A B C D C 1 1 :=
  ⟨by rw [h.ac]; linarith, by simp [h.field31], by simp [F.eq_zero44], by simp [F.eq137 D C, h.cd]⟩

theorem zero_one2 (h : EqPowEq F L A B C D) : Eq7 F L A B C D D 0 1 :=
  ⟨by simp [F.eq137 A D, h.eq64], by rw [h.field34]; linarith, by simp [h.cd], by simp [F.eq_zero44]⟩

theorem tov412880_geodPt (h : EqPowEq G.toImpZeroImp L A B C D) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    Eq7 G.toImpZeroImp L A B C D (geodPtTheoremLe G A B C D x y) x y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [G.eq137]
  · exact (h.geodPt_pow_le_pow2 h.zero12 hx hy).trans_eq (by ring)
  · exact (h.geodPt_pow_le_pow2 h.one_zero hx hy).trans_eq (by ring)
  · exact (h.geodPt_pow_le_pow2 h.one17 hx hy).trans_eq (by ring)
  · exact (h.geodPt_pow_le_pow2 h.zero_one2 hx hy).trans_eq (by ring)

theorem le_geodPt_zero_one (h : EqPowEq G.toImpZeroImp L A B C D) :
    L ≤ G.d (geodPtTheoremLe G A B C D 0 (1 / 2)) (geodPtTheoremLe G A B C D 1 (1 / 2)) := by
  have hL := h.zero_le29
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hl := h.tov412880_geodPt (left_mem_Icc.2 zero_le_one) hm
  have hr := h.tov412880_geodPt (right_mem_Icc.2 zero_le_one) hm
  have fn230 : ∀ {u v m : P}, G.d u v = L → G.d u m ^ 2 ≤ (L / 2) ^ 2 → G.d v m ^ 2 ≤ (L / 2) ^ 2 →
      G.d u m = 1 / 2 * L ∧ G.d m v = (1 - 1 / 2) * L := fun {u v m} huv hu fn94 => by
    have h₁ := le_of_sq_le_sq hu (by positivity)
    have h₂ := le_of_sq_le_sq fn94 (by positivity)
    have h₃ := G.le_add4 u m v
    rw [G.eq137 v m] at h₂
    constructor <;> linarith
  obtain ⟨l₁, l₂⟩ := fn230 h.eq64 (hl.d.trans_eq (by ring)) (hl.a.trans_eq (by ring))
  obtain ⟨r₁, r₂⟩ := fn230 (G.eq137 B C ▸ h.field31) (hr.c.trans_eq (by ring)) (hr.b.trans_eq (by ring))
  exact h.aux344.aux344.aux344.le203 (by norm_num) l₁ l₂ r₁ r₂

theorem pow_mul_sub_pow (h : EqPowEq G.toImpZeroImp L A B C D) {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * (x - x') ^ 2 ≤ G.d (geodPtTheoremLe G A B C D x (1 / 2)) (geodPtTheoremLe G A B C D x' (1 / 2)) ^ 2 := by
  wlog hle : x ≤ x' generalizing x x'
  · rw [G.eq137, ← neg_sub, neg_sq]
    exact this hx' hx (not_le.1 hle).le
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h₀ := geodPt_le_abs_sub h.field15.le h.field31.le h.cd.le h.eq64.le (left_mem_Icc.2 zero_le_one) hm hx hm
  have h₁ := geodPt_le_abs_sub h.field15.le h.field31.le h.cd.le h.eq64.le hx' hm (right_mem_Icc.2 zero_le_one) hm
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx.1])] at h₀
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx'.2])] at h₁
  have t₁ := G.le_add4 (geodPtTheoremLe G A B C D 0 (1 / 2)) (geodPtTheoremLe G A B C D x (1 / 2)) (geodPtTheoremLe G A B C D 1 (1 / 2))
  have t₂ := G.le_add4 (geodPtTheoremLe G A B C D x (1 / 2)) (geodPtTheoremLe G A B C D x' (1 / 2)) (geodPtTheoremLe G A B C D 1 (1 / 2))
  have := pow_le_pow_left₀ (mul_nonneg h.zero_le29 (sub_nonneg.2 hle))
    (show L * (x' - x) ≤ G.d (geodPtTheoremLe G A B C D x (1 / 2)) (geodPtTheoremLe G A B C D x' (1 / 2)) by linarith [h.le_geodPt_zero_one]) 2
  linarith

theorem pow_mul_sub_pow_add_sub_pow (h : EqPowEq G.toImpZeroImp L A B C D) {p : P} {ξ η x y : ℝ} (hp : Eq7 G.toImpZeroImp L A B C D p ξ η)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hmid : L ^ 2 * ((x - ξ) ^ 2 + (1 / 2 - η) ^ 2) ≤ G.d (geodPtTheoremLe G A B C D x (1 / 2)) p ^ 2) :
    L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) ≤ G.d (geodPtTheoremLe G A B C D x y) p ^ 2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have col : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      G.d (geodPtTheoremLe G A B C D x s) (geodPtTheoremLe G A B C D x t) = |s - t| * L := fun hs ht => by
    rw [geodPtTheoremLe, geodPtTheoremLe, G.geodPt_eq_abs_sub_abs_mul _ _ hs ht, h.geodPt_eq2 hx]
  rcases h.zero_le29.eq_or_lt with rfl | hL
  · simpa using sq_nonneg _
  obtain ⟨e, he, s, hs, h₁, h₂, h₃, fn99⟩ : ∃ e ∈ Icc (0 : ℝ) 1, ∃ s ≥ 0, |y - 1 / 2| = s ∧ |1 / 2 - e| = 1 / 2 ∧
      |y - e| = s + 1 / 2 ∧
      (s + 1 / 2) * (1 / 2 - η) ^ 2 = (y - η) ^ 2 / 2 + s * (e - η) ^ 2 - s * (s + 1 / 2) / 2 := by
    rcases le_total y (1 / 2) with hle | hle
    · refine ⟨1, right_mem_Icc.2 zero_le_one, 1 / 2 - y, by linarith, ?_, by norm_num, ?_, by ring⟩
      · rw [abs_of_nonpos (by linarith), neg_sub]
      · rw [abs_of_nonpos (by linarith [hy.2])]; ring
    · refine ⟨0, left_mem_Icc.2 zero_le_one, y - 1 / 2, by linarith, abs_of_nonneg (by linarith), by norm_num, ?_,
        by ring⟩
      rw [abs_of_nonneg (by linarith [hy.1])]; ring
  have key := add_mul_pow_le G.toImpZeroImp (col hy hm) (col hm he) (by rw [col hy he, h₁, h₂, h₃]; ring) p
  rw [h₁, h₂] at key
  have h6 : (s + 1 / 2) * G.d (geodPtTheoremLe G A B C D x (1 / 2)) p ^ 2 ≤ G.d (geodPtTheoremLe G A B C D x y) p ^ 2 / 2 +
      s * G.d (geodPtTheoremLe G A B C D x e) p ^ 2 - s * (s + 1 / 2) * L ^ 2 / 2 := le_of_mul_le_mul_left (by linarith) hL
  have h₄ := mul_le_mul_of_nonneg_left (h.geodPt_pow_le_pow2 hp hx he) hs
  have h₅ := mul_le_mul_of_nonneg_left hmid (show 0 ≤ s + 1 / 2 by linarith)
  have h₆ := congrArg (L ^ 2 * ·) fn99
  beta_reduce at h₆
  linarith

theorem pow_mul_sub_pow2 (h : EqPowEq G.toImpZeroImp L A B C D) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) ≤ G.d (geodPtTheoremLe G A B C D x y) (geodPtTheoremLe G A B C D x' y') ^ 2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine h.pow_mul_sub_pow_add_sub_pow (h.tov412880_geodPt hx' hy') hx hy ?_
  have := h.pow_mul_sub_pow_add_sub_pow (h.tov412880_geodPt hx hm) hx' hy' (by simpa using h.pow_mul_sub_pow hx' hx)
  rw [G.eq137]
  linarith

theorem geodPt_pow_eq_pow (h : EqPowEq G.toImpZeroImp L A B C D) {p : P} {ξ η x y : ℝ} (hp : Eq7 G.toImpZeroImp L A B C D p ξ η)
    (hξ : ξ ∈ Icc (0 : ℝ) 1) (hη : η ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (geodPtTheoremLe G A B C D x y) p ^ 2 = L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  refine le_antisymm (h.geodPt_pow_le_pow2 hp hx hy) ((h.pow_mul_sub_pow2 hx hy hξ hη).trans (pow_le_pow_left₀ (G.zero_le22 _ _) ?_ 2))
  have h0 : G.d (geodPtTheoremLe G A B C D ξ η) p = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using h.geodPt_pow_le_pow2 hp hξ hη) (sq_nonneg _))
  have := G.le_add4 (geodPtTheoremLe G A B C D x y) p (geodPtTheoremLe G A B C D ξ η)
  rwa [G.eq137 p, h0, add_zero] at this

end EqPowEq

end NSEq29

end CoreLib
