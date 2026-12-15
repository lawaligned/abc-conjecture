module

public import Arithmetic.CoreLib.Networks.Defs
import Arithmetic.CoreLib.Networks.EqGtSSupPushEqGtSumEq
import Arithmetic.CoreLib.Networks.PowerOfMemOneEqMemOne
import Arithmetic.CoreLib.Networks.SumEqGtSSupEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
open NSAbsEqOmit
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section Sec150
variable (F : ImpZeroImp P)

theorem eqGt_sSup_tensorProd_eq {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : (eqGtG_nonneg F y).sSupAbsExistsImpZero (tensorProd S T) (fun v a => ws v a.1 + wt v a.2) =
      (eqGtG_nonneg F y).sSupAbsExistsImpZero S ws + (eqGtG_nonneg F y).sSupAbsExistsImpZero T wt :=
  le_antisymm ((eqGtG_nonneg F y).sSup_tensorProd_eq_gt hS hT ws wt) (eqGt_sSup_add_eqGt F y hS hT ws wt)

theorem eqGt_sSup_le_eqGt_sSup {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : LeSumProd A e S T)
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (eqGtG_nonneg F y).sSupAbsExistsImpZero S ws ≤ (eqGtG_nonneg F y).sSupAbsExistsImpZero T wt := NSAbsEqOmit.eqGt_sSup_le_eqGt_sSup F y A e h h0 hw

theorem eq_gt_mul_log_sum_exp_eqGt {M : Type} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) (y : V → P) (S : Finset V)
    (hT : ∀ m, T m ≠ 0) (hg : 0 < F.g fun v : S => y v) (m₀ : M) (wt : ∀ v, X v × M → ℝ) :
    (F.g fun v : S => y v) * Real.log (∑ m, Real.exp
      ((eqGtG_nonneg F y).sSupAbsExistsImpZero (T m) (fun v a => wt v (a, if v ∈ S then m else m₀)) / F.g fun v : S => y v)) ≤
      (eqGtG_nonneg F y).sSupAbsExistsImpZero (sumMemEq S m₀ T) wt := NSAbsEqOmit.eq_gt_mul_log_sum_exp_eqGt F y hT hg wt

theorem eqGt_sSup_push_eq {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0)
    (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (eqGtG_nonneg F y).sSupAbsExistsImpZero (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) = (eqGtG_nonneg F (y ∘ h)).sSupAbsExistsImpZero T wt :=
  le_antisymm (eqGt_sSup_push_eq_gt_sum_eq F h h0 y wt) (eqGt_comp_sSup_le F h h0 y wt)

theorem eqGt_update_sSup_le {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (v : V) (q : P) (A : Finset (X v))
    (hA : ∀ x, T x ≠ 0 → x v ∈ A) : (eqGtG_nonneg F (Function.update y v q)).sSupAbsExistsImpZero T wt ≤
      (eqGtG_nonneg F y).sSupAbsExistsImpZero T wt + Real.log A.card * F.d (y v) q := by
  refine ImpFintypeImp.sSup_le2 _ h0 wt fun n τ hτ => ?_
  have h1 := (eqGtG_nonneg F y).add_sumMul_le_mul (fun _ a => a) wt T n τ hτ
  have h2 := F.move (eq7 (fun _ a => a) T n τ) y v q (Fintype.piFinset fun _ => A)
    fun x hx => Fintype.mem_piFinset.2 fun i => hA _ ((absEq_and_eq_gt hx).2 i)
  rw [Fintype.card_piFinset_const, Nat.cast_pow, Real.log_pow] at h2
  simp only [eqGt_eq_defSum] at h1 ⊢
  linarith

theorem eqGt_sSup_memOne_eq_gt_one_le {M : Type} [Fintype M] [DecidableEq M] {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (y : V → P)
    (wt : ∀ v, X v → ℝ) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (eqGtG_nonneg F y).sSupAbsExistsImpZero (memOneEq2 S q c T) (fun v a => wt v a.1) ≤ (eqGtG_nonneg F y).sSupAbsExistsImpZero T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) :=
  NSAbsEqOmit.eqGt_sSup_memOne_eq_gt_one_le F h0 y wt hS hc q

end Sec150

section flat
variable (F : Flat)

theorem convexOn_univ_imp_plane {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) :
    ConvexOn ℝ Set.univ fun p : (V → Plane) × (∀ v, X v → ℝ) => (eqGtG_nonneg F.toImpZeroImp p.1).sSupAbsExistsImpZero T p.2 := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => ImpFintypeImp.sSup_le2 _ h0 _ fun n τ hτ => ?_⟩
  have hp := mul_le_mul_of_nonneg_left ((eqGtG_nonneg F.toImpZeroImp p.1).add_sumMul_le_mul (fun _ a => a) p.2 T n τ hτ) ha
  have hq := mul_le_mul_of_nonneg_left ((eqGtG_nonneg F.toImpZeroImp q.1).add_sumMul_le_mul (fun _ a => a) q.2 T n τ hτ) hb
  have h1 := (F.plane_eq_gt_defSum (eq7 (fun _ a => a) T n τ)).2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  have h2 : sumMulNamespace (a • p + b • q).2 τ = a * sumMulNamespace p.2 τ + b * sumMulNamespace q.2 τ := by
    simp [sumMulNamespace, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  simp only [eqGt_eq_defSum, smul_eq_mul, Prod.fst_add, Prod.smul_fst] at hp hq h1 ⊢
  linarith

theorem eqGt_tov412880_eq_gt_add_sSup_eq {T : (∀ v, X v) → ℚ} (y : V → Plane) (wt : ∀ v, X v → ℝ) (c : Plane) :
    (eqGtG_nonneg F.toImpZeroImp fun v => y v + c).sSupAbsExistsImpZero T wt = (eqGtG_nonneg F.toImpZeroImp y).sSupAbsExistsImpZero T wt := by
  have h (n : ℕ) (R : (∀ v, Fin n → X v) → ℚ) : F.val (defSumLogStruct R fun v => y v + c) = F.val (defSumLogStruct R y) :=
    F.eq_gt_add_eq2 (defSumLogStruct R y) c
  simp only [ImpFintypeImp.sSupAbsExistsImpZero, eqGt_eq_defSum, h]

theorem eqGt_tov412880_eq_gt (hF : F.Pred35) {T : (∀ v, X v) → ℚ} (y : V → Plane) (wt : ∀ v, X v → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (eqGtG_nonneg F.toImpZeroImp fun v => t • y v).sSupAbsExistsImpZero T (fun v a => t * wt v a) = t * (eqGtG_nonneg F.toImpZeroImp y).sSupAbsExistsImpZero T wt := by
  have h (n : ℕ) (τ : ∀ v, X v → ℕ) (R : (∀ v, Fin n → X v) → ℚ) :
      (F.val (defSumLogStruct R fun v => t • y v) + sumMulNamespace (fun v a => t * wt v a) τ) / n =
        t * ((F.val (defSumLogStruct R y) + sumMulNamespace wt τ) / n) := by
    have h1 : F.val (defSumLogStruct R fun v => t • y v) = t * F.val (defSumLogStruct R y) := hF (defSumLogStruct R y) t ht
    have h2 : sumMulNamespace (fun v a => t * wt v a) τ = t * sumMulNamespace wt τ := by simp only [sumMulNamespace, mul_sum, mul_assoc]
    rw [h1, h2, ← mul_add, mul_div_assoc]
  simp only [ImpFintypeImp.sSupAbsExistsImpZero, eqGt_eq_defSum, h]
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg ht]
  congr 1
  ext r
  constructor
  · rintro ⟨n, τ, hn, hτ, rfl⟩
    exact ⟨_, ⟨n, τ, hn, hτ, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨n, τ, hn, hτ, rfl⟩, rfl⟩
    exact ⟨n, τ, hn, hτ, rfl⟩
end flat

end CoreLib.Networks
