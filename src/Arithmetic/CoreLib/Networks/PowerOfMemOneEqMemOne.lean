module

public import Arithmetic.CoreLib.Networks.AbsEqOmit
public import Arithmetic.CoreLib.Networks.Defs

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSAbsEqOmit
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : (∀ v, X v) → ℚ} {S : Finset V} {c : ∀ v, X v → M}

theorem existsImp_memOne (hS : S.Nonempty) (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    ExistsImpEq T (memOneEq2 S q c T) := by
  obtain ⟨u₀, x2⟩ := hS
  let G : M → (∀ v, X v) → ℚ := fun m x => if ∀ u ∈ S, c u (x u) = m then T x else 0
  have h : T = fun x => ∑ m, 1 * G m x := by
    funext x
    rw [sum_eq_single (c u₀ (x u₀)) (fun m _ hm => ?_) fun h => (h (mem_univ _)).elim, one_mul]
    · by_cases hx : T x = 0
      · simp only [G, hx, ite_self]
      · exact (ite_eq_left fun u hu => hc _ hx u hu u₀ x2).symm
    · rw [one_mul]
      exact ite_eq_right fun h => hm (h u₀ x2).symm
  have h' : ExistsImpEq T (eqGt18 q G) := h ▸ ExistsImpEq.existsImp_eq_gt_sum_mul_eqGt q (fun _ _ => 1) G
  exact h'

omit [∀ v, Fintype (X v)] [Fintype M] in
theorem powerOf_memOne_eq_memOne (q : V) (n : ℕ) (z : ∀ v, Fin n → X v × M) : powerOf n (memOneEq2 S q c T) z =
    memOneEq2 S q (fun v a i => c v (a i)) (powerOf n T) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  simp only [memOneEq2, powerOf, Fintype.prod_ite_zero, funext_iff]
  exact ite_congr (propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩) (fun _ => rfl) fun _ => rfl

omit [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V] [Fintype M] [DecidableEq M] in
theorem eq_gt_eq_gt5 (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {n : ℕ} {x : ∀ v, Fin n → X v}
    (hx : powerOf n T x ≠ 0) : ∀ u ∈ S, ∀ v ∈ S, (fun i => c u (x u i)) = fun i => c v (x v i) :=
  fun u hu v fn94 => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v fn94

variable (F : ImpZeroImp P)

theorem eqGt_sSup_memOne_eq_gt_one_le (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (eqGtG_nonneg F y).sSupAbsExistsImpZero (memOneEq2 S q c T) (fun v a => wt v a.1) ≤ (eqGtG_nonneg F y).sSupAbsExistsImpZero T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  refine ImpFintypeImp.sSup_le2 _ ((existsImp_memOne hS hc q).ne_zero14 h0) _ fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ a : X v × M, wt v a.1 * τ v a
  have hres : ExistsImpEq (eq7 (fun _ a => a) (memOneEq2 S q c T) n τ)
      (memOneEq2 S q (fun v a i => c v (a i)) (zero3 T wt n b)) := by
    refine existsImp4 (fun v a => AbsEqOmit a (τ v)) (fun _ a => (fun i => (a i).1, fun i => (a i).2))
      (fun z hz => ?_) fun z hz => (absEq_and_eq_gt hz).1
    have hz' : ∀ v, ∑ i, wt v (z v i).1 = b v := fun v => (hz v).sum_eq_sum4 fun a => wt v a.1
    rw [eq_gt_eq_absEq, ite_eq_left hz, powerOf_memOne_eq_memOne]
    simp only [memOneEq2, zero3, hz', implies_true, ite_true]
  have h6 : zero3 T wt n b ≠ 0 := fun h1 => hres.ne_zero14 hτ (by
    funext z
    simp only [h1, memOneEq2, Pi.zero_apply, ite_self])
  have h1 := (eqGtG_nonneg F y).zero_add_sum_le h0 wt h6
  have h2 := (F.eq52 hres y).trans (F.defSum_eq_gt_mem (zero3 T wt n b) y S hS (fun v a i => c v (a i))
    (fun x hx => eq_gt_eq_gt5 hc (ite_ne_right_iff.1 hx).2) q)
  have h3 : sumMulNamespace (fun v (a : X v × M) => wt v a.1) τ = ∑ v, b v := rfl
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  simp only [eqGt_eq_defSum] at h1 ⊢
  linarith

end CoreLib.Networks.NSAbsEqOmit
