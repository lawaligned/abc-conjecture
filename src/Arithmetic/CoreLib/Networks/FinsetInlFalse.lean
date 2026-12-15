module

public import Arithmetic.CoreLib.Networks.InlFalseMemEqEq
public import Arithmetic.CoreLib.Networks.HalfPerimeterEqMulRange

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSFinsetInlFalse
open Flat (halfPerimeter)
variable {E : Finset ℝ}

structure Zero4 (E : Finset ℝ) (n : ℕ) (e : Fin (n + 1) → ℝ) : Prop where
  mono : StrictMono e
  zero : e 0 = 0
  image : (univ.image fun α : Fin n => e α.succ) = E

theorem zero_zero (hE : ∀ a ∈ E, 0 < a) : ∃ n e, Zero4 E n e := by
  refine ⟨#E, Fin.cons 0 (E.orderEmbOfFin rfl), Fin.strictMono_cons.2 ⟨fun _ => hE _ (by simp), ?_⟩, rfl, ?_⟩
  · exact (E.orderEmbOfFin rfl).strictMono
  · simp

namespace Zero4
variable {n : ℕ} {e : Fin (n + 1) → ℝ} (h : Zero4 E n e)
include h

theorem eq217 {a : ℝ} (ha : a ∈ E) : ∃ α : Fin n, e α.succ = a := by simpa [← h.image] using ha

theorem zero_le29 (k : Fin (n + 1)) : 0 ≤ e k := h.zero ▸ h.mono.monotone (Fin.zero_le k)

theorem aux9 (a : ℝ) (ha : a ∈ E) : 0 < a := by
  obtain ⟨α, rfl⟩ := h.eq217 ha
  exact h.zero ▸ h.mono (Fin.succ_pos α)

theorem le_last2 (a : ℝ) (ha : a ∈ E) : a ≤ e (Fin.last n) := by
  obtain ⟨α, rfl⟩ := h.eq217 ha
  exact h.mono.monotone (Fin.le_last _)

theorem eq_zero_or_mem (k : Fin (n + 1)) : e k = 0 ∨ e k ∈ E := by
  cases k using Fin.cases with
  | zero => exact .inl h.zero
  | succ α => exact .inr (h.image ▸ mem_image_of_mem _ (mem_univ α))

theorem sum_sub_eq : ∑ α : Fin n, (e α.succ - e α.castSucc) = e (Fin.last n) := by
  have h1 := Fin.sum_univ_succ e
  have h2 := Fin.sum_univ_castSucc e
  rw [sum_sub_distrib]
  linarith [h.zero]

theorem abel (l : Fin (n + 2) → ℝ) (hl : l (Fin.last _) = 0) :
    ∑ k : Fin (n + 1), e k * (l k.castSucc - l k.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * l α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc fun k => e k * l k.succ, h.zero, Fin.succ_last, hl]
  simp only [zero_mul, mul_zero, zero_add, add_zero, Fin.succ_castSucc]

end Zero4

open Classical in
def absEqInr (E : Finset ℝ) (y : ℝ) : Finset (BoolAbbrevFinset E) := {p | ∀ a, p = .inr a → (a : ℝ) ≤ y}

theorem inl_mem_absEq {y : ℝ} (b : Bool) : .inl b ∈ absEqInr E y := by simp [absEqInr]

theorem inr_mem_absEq_iff {y : ℝ} {a : E} : .inr a ∈ absEqInr E y ↔ (a : ℝ) ≤ y := by
  simp only [absEqInr, mem_filter, mem_univ, true_and, Sum.inr.injEq, forall_eq']

theorem eq401 (hE : ∀ a ∈ E, 0 < a) : fn156 E = absEqInr E 0 := by
  ext (b | a)
  · cases b <;> simp [fn156, inl_mem_absEq]
  · simp [fn156, inr_mem_absEq_iff, hE a a.2]

theorem univ_eq_absEq {y : ℝ} (hy : ∀ a ∈ E, a ≤ y) : univ = absEqInr E y := by
  ext (b | a)
  · simp [inl_mem_absEq]
  · simp [inr_mem_absEq_iff, hy a a.2]

theorem zero_le_logRatio (j : ℕ) : 0 ≤ logRatio j := Real.sqrt_nonneg _

private theorem plane_mem_segment_zero {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) (w : ℝ) :
    (!₂[a * w, 0] : Plane) ∈ segment ℝ 0 !₂[y * w, 0] := by
  have h0 : 0 < y := ha.trans_le hy
  refine ⟨1 - a / y, a / y, sub_nonneg.2 ((div_le_one h0).2 hy), by positivity, by ring, ?_⟩
  ext i
  fin_cases i
  · simp
    field_simp
  · simp

private theorem dist_eq_dist3 (a b c d : ℝ) : dist (!₂[a, b] : Plane) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Real.dist_eq]

private theorem zero_plane_eq_zero : (0 : Plane) = !₂[0, 0] := by
  ext i
  fin_cases i <;> rfl

variable (hE : ∀ a ∈ E, 0 < a) (j : ℕ) {L y : ℝ}
include hE

theorem halfPerimeter_absEq_eq_gt (hL : 0 ≤ L) (hy : y = 0 ∨ y ∈ E) :
    halfPerimeter (fun v : absEqInr E y => absInlFalse6 E j L v) = (L + y * logRatio j + √(L ^ 2 + (y * logRatio j) ^ 2)) / 2 := by
  have hy0 : 0 ≤ y * logRatio j := mul_nonneg (hy.elim ge_of_eq fun h => (hE y h).le) (zero_le_logRatio j)
  have h1 : halfPerimeter (fun v : absEqInr E y => absInlFalse6 E j L v) = halfPerimeter ![0, !₂[0, L], !₂[y * logRatio j, 0]] := by
    refine le_antisymm (halfPerimeter_le_halfPerimeter _ _ ?_) (halfPerimeter_le_halfPerimeter _ _ fun v => subset_convexHull _ _ ?_)
    · rintro ⟨(_ | _) | a, fn94⟩
      · exact subset_convexHull _ _ ⟨0, rfl⟩
      · exact subset_convexHull _ _ ⟨1, rfl⟩
      · exact segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 2)
          (plane_mem_segment_zero (hE a a.2) (inr_mem_absEq_iff.1 fn94) _)
    · fin_cases v
      · exact ⟨⟨_, inl_mem_absEq false⟩, rfl⟩
      · exact ⟨⟨_, inl_mem_absEq true⟩, rfl⟩
      · rcases hy with rfl | hy
        · exact ⟨⟨_, inl_mem_absEq false⟩, by simpa [absInlFalse6] using zero_plane_eq_zero⟩
        · exact ⟨⟨.inr ⟨y, hy⟩, inr_mem_absEq_iff.2 le_rfl⟩, rfl⟩
  rw [h1, halfPerimeter_eq_dist_add, zero_plane_eq_zero, dist_eq_dist3, dist_eq_dist3, dist_eq_dist3]
  simp only [sub_self, zero_sub, sub_zero, even_two, Even.neg_pow, zero_pow two_ne_zero, zero_add, add_zero]
  rw [Real.sqrt_sq hL, Real.sqrt_sq hy0, add_comm (_ ^ 2)]
  ring

theorem halfPerimeter_eqEq_eq_gt (hy0 : 0 ≤ y) (hy : ∀ a ∈ E, a ≤ y) :
    halfPerimeter (fun v : eqEq16 E => absInlFalse6 E j L v) ≤ y * logRatio j := by
  refine (halfPerimeter_le_halfPerimeter _ ![0, !₂[y * logRatio j, 0]] ?_).trans_eq ?_
  · rintro ⟨(_ | _) | a, fn94⟩
    · exact subset_convexHull _ _ ⟨0, rfl⟩
    · simp [eqEq16] at fn94
    · exact segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 1)
        (plane_mem_segment_zero (hE a a.2) (hy a a.2) _)
  · rw [halfPerimeter_eq_dist, zero_plane_eq_zero, dist_eq_dist3]
    simpa using Real.sqrt_sq (mul_nonneg hy0 (zero_le_logRatio j))

omit hE

def FinsetInlFalse (φ : ImpFintypeImp (BoolAbbrevFinset E)) (j : ℕ) (L : ℝ) : Prop :=
  ∀ S : Finset (BoolAbbrevFinset E), .inl false ∈ S → φ.g S = halfPerimeter fun v : S => absInlFalse6 E j L v

namespace FinsetInlFalse
variable {j} {φ : ImpFintypeImp (BoolAbbrevFinset E)} (h : FinsetInlFalse φ j L) {n : ℕ} {e : Fin (n + 1) → ℝ} (he : Zero4 E n e) (hL : 0 < L)
include h he hL

theorem add_mul_logRatio_div (k : Fin (n + 1)) : L + e k * logRatio j / 2 ≤ φ.g (absEqInr E (e k)) ∧
    φ.g (absEqInr E (e k)) ≤ L + e k * logRatio j / 2 + (e (Fin.last n) * logRatio j) ^ 2 / (4 * L) := by
  rw [h _ (inl_mem_absEq _), halfPerimeter_absEq_eq_gt he.aux9 j hL.le (he.eq_zero_or_mem k)]
  have h1 : L ≤ √(L ^ 2 + (e k * logRatio j) ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (e k * logRatio j)])
  have h2 := (add_pow_div_mul (x := e k * logRatio j) hL).2
  have h3 : (e k * logRatio j) ^ 2 / (2 * L) ≤ (e (Fin.last n) * logRatio j) ^ 2 / (2 * L) := by
    have := he.zero_le29 k
    have := zero_le_logRatio j
    have := he.mono.monotone (Fin.le_last k)
    gcongr
  have h4 : (e (Fin.last n) * logRatio j) ^ 2 / (2 * L) = 2 * ((e (Fin.last n) * logRatio j) ^ 2 / (4 * L)) := by
    field_simp
    ring
  constructor <;> linarith

theorem eq401 : φ.g (fn156 E) = L := by
  rw [NSFinsetInlFalse.eq401 he.aux9, h _ (inl_mem_absEq _), halfPerimeter_absEq_eq_gt he.aux9 j hL.le (.inl rfl)]
  simp [Real.sqrt_sq hL.le]

theorem univ_le_add_last : φ.g univ ≤ L + e (Fin.last n) * logRatio j := by
  rw [univ_eq_absEq he.le_last2, h _ (inl_mem_absEq _), halfPerimeter_absEq_eq_gt he.aux9 j hL.le (he.eq_zero_or_mem _)]
  have h0 := mul_nonneg (he.zero_le29 (Fin.last n)) (zero_le_logRatio j)
  have : √(L ^ 2 + (e (Fin.last n) * logRatio j) ^ 2) ≤ L + e (Fin.last n) * logRatio j :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  linarith

omit hL in
theorem le138 : φ.g (eqEq16 E) ≤ e (Fin.last n) * logRatio j :=
  (h _ inl_false_mem_eqEq).trans_le (halfPerimeter_eqEq_eq_gt he.aux9 j (he.zero_le29 _) he.le_last2)

end FinsetInlFalse
end CoreLib.Networks.NSFinsetInlFalse
