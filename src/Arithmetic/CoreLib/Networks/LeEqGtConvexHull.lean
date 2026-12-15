module

public import Arithmetic.CoreLib.Networks.NonemptyAndEqGtConvexHull

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSAbsEqFinite
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat) {T : fn2 B Z W V X} {y : V → Plane}
  (h0 : T ≠ 0) (hy : 0 < Flat.halfPerimeter y) {D : FintypeDecidableEqFintypeDecidableEqFintype B} {ε γ₀ : ℝ} (hD : D.And3 ε γ₀)
include h0 hy hD

theorem fintypeImp_tov412880_powerOf_tensorProd (hR : ∀ b, D.absEqNodePos b ⊆ convexHullRangeDef y) (N n : ℕ) :
    FintypeImpFinsetImpMemAnd F.toImpZeroImp ((T.powerOf N).tensorProd (T.powerOf n)) y D.node D.pos
      ((N + n) * fn257 F T y fun b => convexHull ℝ (D.absEqNodePos b)) fun b => mul6 (D.absEqNodePos b) := by
  have hP : NonemptyAndIsCompact (convexHullRangeDef y) fun b => convexHull ℝ (D.absEqNodePos b) := fun b =>
    ⟨(nonempty8 hD b).convexHull, (absEq_finite D b).isCompact_convexHull ℝ, convex_convexHull ℝ _,
      convexHull_min (hR b) (convex_convexHull ℝ _)⟩
  obtain ⟨ψ, hψ, h6⟩ := aux291 F h0 hy hP
  have hmem : ∀ a, D.pos a ∈ D.absEqNodePos (D.node a) := fun a => ⟨a, rfl, rfl⟩
  have h := hψ.fintypeImp_tov412880_comp_eq F hy (tensorProd_ne_zero (powerOf_ne_zero h0 N) (powerOf_ne_zero h0 n)) (subset_convexHullDefSet y) D.node
    (fun a => ⟨D.pos a, hR _ (hmem a)⟩) fun a => subset_convexHull ℝ _ (hmem a)
  rw [ψ.mul _ (powerOf_ne_zero h0 N) (powerOf_ne_zero h0 n), ψ.pow, ψ.pow, h6, ← add_mul] at h
  simpa only [mul_convexHull_eq_mul (absEq_finite D _).isBounded] using! h

theorem sub_mul_add_mul (hγ : 0 < γ₀) {K : B → Set Plane} (hK : NonemptyAndIsCompact (convexHullRangeDef y) K) (h9 : ∀ b, D.absEqNodePos b ⊆ K b)
    {δ θ κ : ℝ} (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (κ1 : κ * ∑ b, mul6 (K b) ≤ θ)
    (hθ : ∀ K' : B → Set Plane, NonemptyAndIsCompact (convexHullRangeDef y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (mul6 (K b) - mul6 (K' b)) →
      fn257 F T y K + θ ≤ fn257 F T y K') (t : D.J → ℝ) (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) :
    fn257 F T y K - κ * δ + κ * ∑ b, (mul6 (D.absEqNodePos b) - mul6 (D.absNodeEqAnd t b)) ≤
      fn257 F T y fun b => convexHull ℝ (D.absNodeEqAnd t b) := by
  obtain ⟨hX, h10⟩ := nonemptyAnd_eq_gt_convexHull hK (absNode_finite D t) (absNode_nonempty hD hγ t) fun b =>
    (absNode_subset_convexHull_absEq hD ht b).trans (convexHull_min (h9 b) (hK b).2.2.1)
  have x2 : ∑ b, (mul6 (D.absEqNodePos b) - mul6 (D.absNodeEqAnd t b)) ≤ ∑ b, (mul6 (K b) - mul6 (convexHull ℝ (D.absNodeEqAnd t b))) :=
    sum_le_sum fun b _ => by
      rw [mul_convexHull_eq_mul (absNode_finite D t b).isBounded]
      linarith [mul_le_mul10 (h9 b) (hK b).2.1.isBounded]
  rcases le_total δ (∑ b, (mul6 (K b) - mul6 (convexHull ℝ (D.absNodeEqAnd t b)))) with hle | hle
  · have x3 : ∑ b, (mul6 (K b) - mul6 (convexHull ℝ (D.absNodeEqAnd t b))) ≤ ∑ b, mul6 (K b) :=
      sum_le_sum fun b _ => sub_le_self _ (zero_le_mul (hX b).2.1.isBounded)
    linarith [hθ _ hX h10 hle, mul_le_mul_of_nonneg_left (x2.trans x3) hκ, mul_nonneg hκ hδ]
  · linarith [le208 F h0 hy hX hK h10, mul_le_mul_of_nonneg_left (x2.trans hle) hκ]

theorem add_mul_sub_le [Nonempty V] (hγ : 0 < γ₀) (hR : ∀ b, D.absEqNodePos b ⊆ convexHullRangeDef y) {s κ e₀ : ℝ} {q : ℕ}
    (hq : 0 < q) (hκ : 0 ≤ κ) (h9 : Flat.halfPerimeter y * Real.log (Fintype.card Z) ≤ κ * q * γ₀)
    (hs : s + (∑ b, mul6 (D.absEqNodePos b)) * Real.log (Fintype.card W) ≤
      F.val (defSumLogStruct (T.sumImpSum D.node) (Sum.elim y D.pos)))
    (he : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (mul6 (D.absEqNodePos b) - mul6 (D.absNodeEqAnd t b)) ≤ fn257 F T y fun b => convexHull ℝ (D.absNodeEqAnd t b))
    {ε' : ℝ} (hε' : 0 < ε') :
    s + q * (e₀ - ε') ≤ (q + 1) * (fn257 F T y fun b => convexHull ℝ (D.absEqNodePos b)) +
      (1 + Fintype.card B) * ε * Real.log (Fintype.card Z) := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨r, hr⟩ := exists_nat_gt (max 0 (Fintype.card D.C * (Flat.halfPerimeter y * Real.log 2) / η))
  obtain ⟨N, hN, ⟨m, rfl⟩, t, hact, x2, h6⟩ := dvd_and_exists_imp F h0 hy hD hγ hR hκ he hε' (q * r)
    (mul_pos hq (by exact_mod_cast (le_max_left _ _).trans_lt hr))
  obtain ⟨n, hn⟩ : ∃ n, n = r * m := ⟨_, rfl⟩
  have h10 : ((q * r * m : ℕ) : ℝ) = q * n := by rw [hn, mul_assoc, Nat.cast_mul]
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hn ▸ Nat.le_mul_of_pos_right r (Nat.pos_of_mul_pos_left hN)
  have h11 : (0 : ℝ) < n := ((le_max_left _ _).trans_lt hr).trans_le hrn
  have h14 : ∀ (L : Type) [Fintype L], Real.log (Fintype.card (Fin n → L)) = n * Real.log (Fintype.card L) :=
    fun L _ => by rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have h8 := defSum_sumImp_node_elim F hD (T.powerOf (q * r * m)) (T.powerOf n) (powerOf_ne_zero h0 n) y (halfPerimeter_elimPos_le_halfPerimeter hD hR) t hact
    (fintypeImp_tov412880_powerOf_tensorProd F h0 hy hD hR _ n) fun i => le_trans (by
      rw [h14, h10]
      have h1 := mul_le_mul_of_nonneg_left h9 h11.le
      have h2 := mul_le_mul_of_nonneg_left (hD.leSumEq i) (by positivity : 0 ≤ κ * (q * n))
      linarith) (x2 i)
  have x3 := (mul_le_mul_of_nonneg_left hs h11.le).trans (mul_defSum_sumImp_le F T D.node n _)
  have h15 : Fintype.card D.C * (Flat.halfPerimeter y * Real.log 2) ≤ n * η :=
    (div_le_iff₀ hη).1 (((le_max_right _ _).trans hr.le).trans hrn)
  rw [h14, h14, h10] at h8
  rw [h10] at h6
  refine le_of_mul_le_mul_left ?_ h11
  linarith

omit hD in
theorem le_eq_gt_convexHull [Nonempty V] {s : ℝ}
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → Plane), Function.Surjective node →
      s + (∑ b, mul6 (absEqVariable node pos b)) * Real.log (Fintype.card W) ≤
        F.val (defSumLogStruct (T.sumImpSum node) (Sum.elim y pos))) : s ≤ fn257 F T y fun _ => convexHullRangeDef y := by
  obtain ⟨K, hK, hE, hθ⟩ := add_le_of_exists F h0 hy
  have eqGt5 := Real.log_natCast_nonneg (Fintype.card Z)
  suffices main : ∀ ε > 0, s ≤ fn257 F T y K + ε * (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z)) by
    refine hE ▸ le_of_forall_pos_le_add fun η hη => ?_
    have hc : 0 < 2 + (1 + Fintype.card B) * Real.log (Fintype.card Z) := by positivity
    exact div_mul_cancel₀ η hc.ne' ▸ main _ (div_pos hη hc)
  intro ε hε
  obtain ⟨γ₀, hγ, x2⟩ := and_set_plane_subset K (fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1⟩) hε
  obtain ⟨c, hc, x3⟩ : ∃ c > 0, c * γ₀ = Flat.halfPerimeter y * (1 + Real.log (Fintype.card Z)) :=
    ⟨_, by positivity, div_mul_cancel₀ _ hγ.ne'⟩
  obtain ⟨θ, h9, hθ⟩ := hθ (ε / c) (div_pos hε hc)
  obtain ⟨q, hq⟩ := exists_nat_gt (max 0 (c * (∑ b, mul6 (K b)) / θ))
  have h10 : (0 : ℝ) < q := (le_max_left _ _).trans_lt hq
  have κ1 : c / q * ∑ b, mul6 (K b) ≤ θ := by
    rw [div_mul_eq_mul_div, div_le_iff₀' h10]
    exact (div_le_iff₀ h9).1 ((le_max_right _ _).trans hq.le)
  have hε' : 0 < ε / (2 * q + 1) := by positivity
  obtain ⟨S, hS, x4⟩ := finset_plane_nonempty_and F h0 hy hK hε'
  obtain ⟨D, hD, x5⟩ := x2 S fun b => (hS b).2
  have hΦ := (le208 F h0 hy
    (nonemptyAnd_eq_gt_convexHull hK (fun b => (S b).finite_toSet) (fun b => (hS b).1) fun b => (hS b).2).1
    (nonemptyAnd_eq_gt_convexHull hK (absEq_finite D) (nonempty8 hD) fun b => (x5 b).2).1
    fun b => convexHull_mono (x5 b).1).trans x4
  have h8 := add_mul_sub_le F h0 hy hD hγ (fun b => (x5 b).2.trans (hK b).2.2.2) (Nat.cast_pos.1 h10)
    (div_pos hc h10).le (by rw [div_mul_cancel₀ c h10.ne', x3]; linarith) (h D.A D.node D.pos hD.field49)
    (sub_mul_add_mul F h0 hy hD hγ hK (fun b => (x5 b).2) (div_pos hε hc).le (div_pos hc h10).le κ1 hθ) hε'
  have h1 : q * (c / q * (ε / c)) = ε := by field_simp
  have h2 := mul_div_cancel₀ ε (by positivity : (2 * q + 1 : ℝ) ≠ 0)
  linarith [mul_le_mul_of_nonneg_left hΦ (by positivity : (0 : ℝ) ≤ q + 1)]

end CoreLib.Networks.NSAbsEqFinite
