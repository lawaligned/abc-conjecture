module

public import Arithmetic.CoreLib.Networks.AbsEqOmit

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSAbsEqOmit
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  (F : ImpZeroImp P)

theorem eqGt_sSup_add_eqGt {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : (eqGtG_nonneg F y).sSupAbsExistsImpZero S ws + (eqGtG_nonneg F y).sSupAbsExistsImpZero T wt ≤
      (eqGtG_nonneg F y).sSupAbsExistsImpZero (tensorProd S T) (fun v a => ws v a.1 + wt v a.2) := by
  refine le32
    (C := F.g y * ∑ v, (Fintype.card (X v) : ℝ) + F.g y * ∑ v, (Fintype.card (Y v) : ℝ)) fun n => ?_
  obtain ⟨σ, hσ, h1⟩ := (eqGtG_nonneg F y).zero_and_eq (fun _ a => a) ws hS n
  obtain ⟨τ, hτ, h2⟩ := (eqGtG_nonneg F y).zero_and_eq (fun _ a => a) wt hT n
  have h3 := (eqGtG_nonneg F y).add_le_mul_sSup (tensorProd_ne_zero hS hT) (fun v a => ws v a.1 + wt v a.2) (tensorProd_ne_zero hσ hτ)
    (fun v a => AbsEqOmit a.1 (σ v) ∧ AbsEqOmit a.2 (τ v)) (fun _ a i => (a.1 i, a.2 i))
    (fun z hz => by
      simp only [tensorProd, eq_gt_eq_absEq, powerOf]
      rw [ite_eq_left fun v => (hz v).1, ite_eq_left fun v => (hz v).2, prod_mul_distrib])
    (fun z hz v => ⟨(absEq_and_eq_gt (left_ne_zero_of_mul hz)).1 v, (absEq_and_eq_gt (right_ne_zero_of_mul hz)).1 v⟩)
    (w := sumMulNamespace ws σ + sumMulNamespace wt τ) fun z hz => by
      rw [← sum_eq_sumMul (left_ne_zero_of_mul hz), ← sum_eq_sumMul (right_ne_zero_of_mul hz)]
      simp only [sum_add_distrib, le_refl]
  rw [eqGt_eq_defSum, F.mul _ _ y hσ hτ] at h3
  simp only [eqGt_eq_defSum, eqGt_eq5] at h1 h2
  linarith

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem eq_smul_eq_smul_eq (c : ℚ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ) :
    eq7 (fun _ a => a) (c • T) n τ = c ^ n • eq7 (fun _ a => a) T n τ := by
  funext z
  simp only [eq_gt_eq_absEq, powerOf, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, card_fin, mul_ite, mul_zero]

theorem eqGt_sSup_le_eqGt {c : ℚ} (hc : c ≠ 0) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) :
    (eqGtG_nonneg F y).sSupAbsExistsImpZero T wt ≤ (eqGtG_nonneg F y).sSupAbsExistsImpZero (c • T) wt := by
  refine (eqGtG_nonneg F y).sSup_le2 hT wt fun n τ h => ?_
  have h1 := (eqGtG_nonneg F y).add_sumMul_le_mul (fun _ a => a) wt (c • T) n τ
    (by rw [eq_smul_eq_smul_eq]; exact smul_ne_zero (pow_ne_zero n hc) h)
  rwa [eq_smul_eq_smul_eq, eqGt_eq_defSum, F.smul (pow_ne_zero n hc)] at h1

theorem ne_zero_and_map {ι : Type} [Fintype ι] (A : ι → Polynomial ℚ) : ∃ (q : ℚ) (B : ι → Polynomial ℤ),
    q ≠ 0 ∧ ∀ i, (B i).map (Int.castRingHom ℚ) = Polynomial.C q * A i := by
  classical
  choose b hb hb' using fun i => IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (A i)
  refine ⟨∏ i, (b i : ℚ), fun i => Polynomial.C (∏ j ∈ univ.erase i, b j) *
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i), ?_, fun i => ?_⟩
  · exact prod_ne_zero_iff.2 fun i _ => Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero (hb i))
  · have h : (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i)).map (Int.castRingHom ℚ) =
        Polynomial.C (b i : ℚ) * A i := by
      rw [Polynomial.C_mul', Int.cast_smul_eq_zsmul]
      exact hb' i
    rw [Polynomial.map_mul, h, Polynomial.map_C, ← mul_assoc, ← Polynomial.C_mul, ← prod_erase_mul _ _ (mem_univ i)]
    simp

theorem eqGt_sSup_le_eqGt_sSup {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : LeSumProd A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (eqGtG_nonneg F y).sSupAbsExistsImpZero S ws ≤ (eqGtG_nonneg F y).sSupAbsExistsImpZero T wt := by
  obtain ⟨q, B, hq, hB⟩ := ne_zero_and_map fun p : Σ v, X v × Y v => A p.1 p.2.1 p.2.2
  have hc : q ^ Fintype.card V ≠ 0 := pow_ne_zero _ hq
  refine (eqGt_sSup_le_eqGt F hc h0 y ws).trans ((eqGtG_nonneg F y).sSup_le_sSup2 (A := fun v a b => B ⟨v, a, b⟩) (e := e)
    (fun x i hi => ?_) (smul_ne_zero hc h0) fun x z hz hB' => hw x z hz fun v fn94 => hB' v ?_)
  · simp only [hB, prod_mul_distrib, prod_const, card_univ, mul_assoc, ← mul_sum, ← Polynomial.C_pow,
      Polynomial.coeff_C_mul, h x i hi, mul_ite, mul_zero, Pi.smul_apply, smul_eq_mul]
  · apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [hB, Polynomial.map_zero]
    simp [fn94]

section push
variable {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ}

omit [DecidableEq V] in
theorem sum_eq_sum2 {n : ℕ} (f : V → Fin n → ℝ) : ∑ v', ∑ i, ∑ v with h v = v', f v i = ∑ v, ∑ i, f v i := by
  rw [sum_comm, sum_comm (s := (univ : Finset V))]
  exact sum_congr rfl fun i _ => sum_fiberwise univ h fun v => f v i

theorem eqGt_comp_sSup_le (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) : (eqGtG_nonneg F (y ∘ h)).sSupAbsExistsImpZero T wt ≤
    (eqGtG_nonneg F y).sSupAbsExistsImpZero (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) := by
  refine (eqGtG_nonneg F (y ∘ h)).sSup_le2 h0 wt fun n τ hτ => ?_
  rw [eqGt_eq_defSum, ← F.push' h, ← eqGt_eq_defSum]
  refine (eqGtG_nonneg F y).add_le_mul_sSup (push_ne_zero h0 h) _ (push_ne_zero hτ h)
    (fun v' a => ∀ v, h v = v' → AbsEqOmit (a v) (τ v)) (fun _ a i v => a v i) (fun z hz => ?_) (fun z hz => ?_)
    fun z hz => ?_
  · simp only [push, eq_gt_eq_absEq, powerOf]
    rw [ite_eq_left fun v => hz (h v) v rfl]
  · rintro _ v rfl
    exact (absEq_and_eq_gt hz).1 v
  · rw [← sum_eq_sumMul hz wt, ← sum_eq_sum2 h]
    refine (sum_congr rfl fun v' _ => sum_congr rfl fun i _ => sum_congr rfl fun v fn94 => ?_).le
    rw [(mem_filter.1 fn94).2]

theorem eqGt_sSup_push_eq_gt_sum_eq (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (eqGtG_nonneg F y).sSupAbsExistsImpZero (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) ≤ (eqGtG_nonneg F (y ∘ h)).sSupAbsExistsImpZero T wt := by
  refine (eqGtG_nonneg F y).sSup_le2 (push_ne_zero h0 h) _ fun n τ hτ => ?_
  set c : V → ℝ := fun v => ∑ a : ∀ v, X v, wt v (a v) * τ (h v) a with hc
  have hres : ExistsImpEq (eq7 (fun _ a => a) (push h T) n τ) (push h (zero3 T wt n c)) := by
    refine existsImp4 (fun v' a => AbsEqOmit a (τ v')) (fun _ a v i => a i v) (fun z hz => ?_)
      fun z hz => (absEq_and_eq_gt hz).1
    simp only [push, eq_gt_eq_absEq, zero3, powerOf]
    rw [ite_eq_left hz, ite_eq_left fun v => (hz (h v)).sum_eq_sum4 fun a => wt v (a v)]
  have h6 : zero3 T wt n c ≠ 0 := fun h1 => hres.ne_zero14 hτ (by rw [h1]; rfl)
  have h1 := (eqGtG_nonneg F (y ∘ h)).zero_add_sum_le h0 wt h6
  have h2 := F.eq52 hres y
  have h3 : sumMulNamespace (fun v' (a : ∀ v, X v) => ∑ v with h v = v', wt v (a v)) τ = ∑ v, c v := by
    rw [sumMulNamespace, ← sum_fiberwise univ h c]
    refine sum_congr rfl fun v' _ => ?_
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun v fn94 => by simp only [hc, (mem_filter.1 fn94).2]
  rw [F.push'] at h2
  simp only [eqGt_eq_defSum] at h1 ⊢
  linarith

end push
end CoreLib.Networks.NSAbsEqOmit
