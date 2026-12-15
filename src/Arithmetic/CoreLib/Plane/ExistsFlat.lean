module

public import Arithmetic.CoreLib.Plane.GeodPtPowAddMul

@[expose] public section

open Finset Filter Topology

namespace CoreLib.Plane2

variable {P : Type} (G : ImpZero P)

def MemIooZero : Prop :=
  ∀ (a b q : P) (r k : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 → 0 < G.d a b → 0 < G.d q (G.geodPt a b r) →
    HasDerivAt (fun s => G.d q (G.geodPt a b s)) (-k * G.d a b) r → 1 ≤ |k|

variable {G}

private theorem MemIooZero.geodPt_le_max_sub (h : MemIooZero G) (a b q : P) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hab : 0 < G.d a b) (hd : DifferentiableAt ℝ (fun s => G.d q (G.geodPt a b s)) r) :
    G.d q (G.geodPt a b r) ≤ max (G.d q a - r * G.d a b) (G.d q b - (1 - r) * G.d a b) := by
  rcases (G.zero_le22 q (G.geodPt a b r)).eq_or_lt with h0 | h0
  · have h1 := G.le_add4 a q (G.geodPt a b r)
    rw [(G.memIccZero a b r (Set.Ioo_subset_Icc_self hr)).1, G.eq137 a q] at h1
    exact le_max_of_le_left (by linarith)
  obtain ⟨k, hk⟩ := eq_sub_sub G hab hd
  have ht := sub_mul_le_zero (G.convexOn_icc_zero_one_eq_gt_geodPt a b q) hr hk
  simp only [geodPt_zero_eq2, geodPt_one_eq] at ht
  rcases le_abs.1 (h a b q r k hr hab h0 hk) with h1 | h1
  · have := mul_le_mul_of_nonneg_left h1 (mul_pos hr.1 hab).le
    exact le_max_of_le_left (by linarith [ht.1])
  · have := mul_le_mul_of_nonneg_left h1 (mul_pos (sub_pos.2 hr.2) hab).le
    exact le_max_of_le_right (by linarith [ht.2])

theorem MemIooZero.field125 (h : MemIooZero G) (a b q : P) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.geodPt a b s) ≤ max (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b) := by
  rcases (G.zero_le22 a b).eq_or_lt with hab | hab
  · have h1 := G.le_add4 q a (G.geodPt a b s)
    rw [(G.memIccZero a b s hs).1] at h1
    rw [← hab] at h1 ⊢
    exact le_max_of_le_left (by linarith)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, x2⟩ : ∃ η > 0, 2 * (η * G.d a b) = ε := ⟨ε / (2 * G.d a b), by positivity, by field_simp⟩
  obtain ⟨r, hr, hd⟩ := G.differentiableAt_eq_gt_geodPt a b q (r₀ := max 0 (s - η)) (r₁ := min 1 (s + η))
    (le_max_left ..) (by simp only [max_lt_iff, lt_min_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hs.1, hs.2])
    (min_le_left ..)
  simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hr
  have h6 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1.1, hr.2.1⟩
  have hrs : |r - s| ≤ η := abs_le.2 ⟨by linarith [hr.1.2], by linarith [hr.2.2]⟩
  have h1 := G.le_add4 q (G.geodPt a b r) (G.geodPt a b s)
  rw [G.geodPt_eq_abs_sub_abs_mul a b (Set.Ioo_subset_Icc_self h6) hs] at h1
  have h2 := mul_le_mul_of_nonneg_right hrs hab.le
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self (r - s)) hab.le
  have h4 := mul_le_mul_of_nonneg_right (neg_abs_le (r - s)) hab.le
  rcases le_max_iff.1 (h.geodPt_le_max_sub a b q h6 hab hd) with h5 | h5
  · linarith [le_max_left (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b)]
  · linarith [le_max_right (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b)]

theorem MemIooZero.add_le5 (h : MemIooZero G) (a p b q : P) :
    G.d a b + G.d p q ≤ max (G.d a p + G.d b q) (G.d a q + G.d p b) := by
  have hap := G.le_add4 p a b
  have h6 := G.le_add4 p b a
  rw [G.eq137 b a] at h6
  obtain ⟨s, hs, h8⟩ : ∃ s ∈ Set.Icc (0 : ℝ) 1, G.d p a - s * G.d a b = G.d p b - (1 - s) * G.d a b := by
    rcases (G.zero_le22 a b).eq_or_lt with hab | hab
    · exact ⟨0, Set.left_mem_Icc.2 zero_le_one, by linarith⟩
    · refine ⟨(G.d a b + G.d p a - G.d p b) / 2 / G.d a b,
        ⟨div_nonneg (by linarith) hab.le, (div_le_one hab).2 (by linarith)⟩, ?_⟩
      rw [sub_mul, div_mul_cancel₀ _ hab.ne']
      ring
  have hp := h.field125 a b p hs
  rw [← h8, max_self] at hp
  have hpq := G.le_add4 p (G.geodPt a b s) q
  rw [G.eq137 (G.geodPt a b s) q] at hpq
  rw [G.eq137 a p, G.eq137 b q, G.eq137 a q]
  rcases le_max_iff.1 (h.field125 a b q hs) with hq | hq
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

theorem existsFlat (h : ¬MemIooZero G) {O : MemSetImp} (hG : G.Struct19 O) : ExistsFlatStruct O := by
  simp only [MemIooZero, not_forall, not_le] at h
  obtain ⟨a, b, q, r, k, hr, hab, hq, hd, hk⟩ := h
  obtain ⟨θ, hθ, rfl⟩ := eq114 hk
  obtain ⟨F, -, hF, -⟩ := G.eq_gt_sum_smul_of_exists_flat a b q r θ hr hθ hab hq hd _ _ _ !₂[0, 1] rfl rfl rfl (by simp)
  exact ⟨F, hF O hG⟩

end CoreLib.Plane2
