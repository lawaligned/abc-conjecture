module

public import Arithmetic.CoreLib.FixedPointsOmitMetricSpace

@[expose] public section

open Filter Topology
noncomputable section
namespace CoreLib
open Convexity
namespace NSDivMulPow

structure BddBddAboveMid {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ) : Prop where
  bdd : BddAbove (Ψ '' 𝓕)
  mid : ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, ∃ u ∈ 𝓕, (Ψ y + Ψ z) / 2 + Λ * dist (π y) (π z) ^ 2 / 8 - ε ≤ Ψ u

structure MemLeAdd {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ) (y : F) : Prop where
  mem : y ∈ 𝓕
  le : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + ε
  aux50 : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + 4 * ε - Λ * dist (π y) (π z) ^ 2 / 4

section Metric
variable {F X : Type} [MetricSpace X] {𝓕 : Set F} {π : F → X} {Λ ε a : ℝ} {Ψ f3 : F → ℝ} {y y' : F}

theorem BddBddAboveMid.memLe (h : BddBddAboveMid 𝓕 π Λ ε Ψ) (ne : 𝓕.Nonempty) (hε : 0 < ε) :
    ∃ y, MemLeAdd 𝓕 π Λ ε Ψ y := by
  obtain ⟨_, ⟨y, hy, rfl⟩, imp2⟩ := exists_lt_of_lt_csSup (ne.image Ψ) (sub_lt_self (sSup (Ψ '' 𝓕)) hε)
  have le : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + ε := fun z hz => by linarith [le_csSup h.bdd ⟨z, hz, rfl⟩]
  refine ⟨y, hy, le, fun z hz => ?_⟩
  obtain ⟨u, hu, mid⟩ := h.mid y hy z hz
  linarith [le u hu]

theorem MemLeAdd.dist_le_mul_sqrt (h : MemLeAdd 𝓕 π Λ ε Ψ y) (hΛ : 0 < Λ) {z : F} (hz : z ∈ 𝓕) (e : Ψ z = Ψ y) :
    dist (π y) (π z) ≤ 4 * √(ε / Λ) := by
  have aux50 := h.aux50 z hz
  have : (dist (π y) (π z) / 4) ^ 2 ≤ ε / Λ := by rw [le_div_iff₀ hΛ]; linarith
  linarith [Real.le_sqrt_of_sq_le this]

theorem MemLeAdd.dist_le4 (h : MemLeAdd 𝓕 π Λ ε Ψ y) (h' : MemLeAdd 𝓕 π Λ ε f3 y') (hΛ : 0 < Λ) (hε : 0 ≤ ε)
    (ha : 0 ≤ a) (subLe : (Ψ y - f3 y) - (Ψ y' - f3 y') ≤ a * dist (π y) (π y')) :
    dist (π y) (π y') ≤ 2 * a / Λ + 4 * √(ε / Λ) := by
  have s₁ := h.aux50 y' h'.mem
  have s₂ := h'.aux50 y h.mem
  rw [dist_comm] at s₂
  set t := dist (π y) (π y')
  set e := √(ε / Λ)
  set α := a / Λ
  have he : e ^ 2 * Λ = ε := by rw [Real.sq_sqrt (div_nonneg hε hΛ.le), div_mul_cancel₀ _ hΛ.ne']
  have hα : α * Λ = a := div_mul_cancel₀ _ hΛ.ne'
  have aux22 : t ^ 2 ≤ 2 * α * t + (4 * e) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hΛ
    rw [show (2 * α * t + (4 * e) ^ 2) * Λ = 2 * (α * Λ) * t + 16 * (e ^ 2 * Λ) by ring, he, hα]
    linarith
  have e0 : 0 ≤ e := Real.sqrt_nonneg _
  have α0 : 0 ≤ α := div_nonneg ha hΛ.le
  rw [mul_div_assoc]
  by_contra! le24
  nlinarith [mul_pos (sub_pos.2 le24) (show 0 < t + 4 * e by linarith), mul_nonneg α0 e0]
end Metric

variable {X : Type} [MetricSpace X] [Convexity X] [MulAction (RenamingGroup CoordIdx) X] [IsIsometricSMul (RenamingGroup CoordIdx) X]
  (fix : (MulAction.fixedPoints (RenamingGroup CoordIdx) X).Nonempty)
include fix

theorem proj_fixedPoints_mem_fixedPoints2 (Z : VarT CoordIdx) (p : X) : proj (fixedPointsOmitMetricSpace X Z) p ∈ fixedPointsOmitMetricSpace X Z :=
  ((and_of_exists _ p).choose_spec (isClosedConvex_fixedPoints2 fix Z)).1

theorem dist_proj_fixedPoints_le_dist_add_dist (Z : VarT CoordIdx) (p q : X) :
    dist p (proj (fixedPointsOmitMetricSpace X Z) p) ≤ dist p q + dist q (proj (fixedPointsOmitMetricSpace X Z) q) := by
  have imp2 := ((and_of_exists _ p).choose_spec (isClosedConvex_fixedPoints2 fix Z)).2 _ (proj_fixedPoints_mem_fixedPoints2 fix Z q)
  refine le_trans ((sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_) (dist_triangle p q _)
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) imp2

theorem dist_proj_fixedPoints_ofCoords {β : Type} (J : β → Finset CoordIdx) (p : X) {s : Finset β} (hs : s.Nonempty) :
    dist p (proj (fixedPointsOmitMetricSpace X (ofCoords (s.inf' hs J))) p) ^ 2 ≤ ∑ i ∈ s, dist p (proj (fixedPointsOmitMetricSpace X (ofCoords (J i))) p) ^ 2 := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [Finset.inf'_cons hs, Finset.sum_cons]
    exact (dist_proj_fixedPoints_ofCoords_inter_pow_le fix _ _ p).trans (add_le_add le_rfl ih)

omit fix in
theorem inf'_univ_nonempty_eq_gt {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {I : β → Finset CoordIdx}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => (Finset.univ.erase i).biUnion I) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun n hn => ?_
  have all : ∀ i, ∃ j ≠ i, n ∈ I j := fun i => by
    simpa using Finset.inf'_le (fun i => (Finset.univ.erase i).biUnion I) (Finset.mem_univ i) hn
  obtain ⟨j, -, hj⟩ := all (Classical.arbitrary β)
  obtain ⟨k, ne, hk⟩ := all j
  exact Finset.disjoint_left.1 (hI ne) hk hj

theorem mem_univ_le_univ {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {I : β → Finset CoordIdx}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) {𝓕 : Set X} (ne : 𝓕.Nonempty) {π : X → X}
    (smul_mem : ∀ g : RenamingGroup CoordIdx, ∀ y ∈ 𝓕, g • y ∈ 𝓕) (h6 : ∀ (g : RenamingGroup CoordIdx) y, π (g • y) = g • π y)
    {Λ ε a : ℝ} (hΛ : 0 < Λ) (hε : 0 < ε) (ha : 0 ≤ a) {Ψ : Finset β → X → ℝ}
    (h8 : ∀ s, BddBddAboveMid 𝓕 π Λ ε (Ψ s))
    (inv : ∀ s, ∀ g ∈ fn26 (ofCoords (s.biUnion I)), ∀ y ∈ 𝓕, Ψ s (g • y) = Ψ s y)
    (subLe : ∀ i, ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, (Ψ .univ y - Ψ (Finset.univ.erase i) y) -
      (Ψ .univ z - Ψ (Finset.univ.erase i) z) ≤ a * dist (π y) (π z)) :
    ∃ y ∈ 𝓕, (∀ z ∈ 𝓕, Ψ .univ z ≤ Ψ .univ y + ε) ∧ ∃ q ∈ MulAction.fixedPoints (RenamingGroup CoordIdx) X,
      dist (π y) q ^ 2 ≤ Fintype.card β * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 := by
  choose y hy using fun s => (h8 s).memLe ne hε
  have orbit : ∀ s, dist (π (y s)) (proj (fixedPointsOmitMetricSpace X (ofCoords (s.biUnion I))) (π (y s))) ≤ 4 * √(ε / Λ) := fun s =>
    dist_proj_fixedPoints_le fix _ _ _ fun g hg => by
      rw [← h6, dist_comm]
      exact (hy s).dist_le_mul_sqrt hΛ (smul_mem g _ (hy s).mem) (inv s g hg _ (hy s).mem)
  refine ⟨y .univ, (hy _).mem, (hy _).le, proj (fixedPointsOmitMetricSpace X (ofCoords ∅)) (π (y .univ)),
    fixedPoints_ofCoords_empty_eq (X := X) ▸ proj_fixedPoints_mem_fixedPoints2 fix _ _, ?_⟩
  rw [← inf'_univ_nonempty_eq_gt hI, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (dist_proj_fixedPoints_ofCoords fix _ _ _).trans (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg ?_ 2)
  have imp2 := (hy .univ).dist_le4 (hy (Finset.univ.erase i)) hΛ hε.le ha (subLe i _ (hy _).mem _ (hy _).mem)
  linarith [dist_proj_fixedPoints_le_dist_add_dist fix (ofCoords ((Finset.univ.erase i).biUnion I)) (π (y .univ))
    (π (y (Finset.univ.erase i))), orbit (Finset.univ.erase i)]

end NSDivMulPow
end CoreLib
