module

public import Arithmetic.CoreLib.ModP.LamLeUpperEndInvPow

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSLam
open MetricCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : Lam s n C₀ p)
  {T : TowerConstants2 W n s.lam s.invPow} {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q']
  (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {δ : ℝ} {yo : (Omega → ZMod q) → W.M.F} (hS : Struct49 T j δ yo)
  (hP : Pred38 T s j δ q' yo)
  (fn218 : ∀ Y : Omega → ZMod q', IsUniform Y →
    ∃ E : Omega → ZMod (p ^ n), IsUniform E ∧ prOf (fun ω => E ω ≠ zModDefOmega _ (toInt Y) ω) ≤ 2 * s.J⁻¹ ^ 5)
include h hq hS hP fn218

theorem isUniform_and_isUniform_and {Δ : Type} {X₁ : Omega → ZMod q} {A : Omega → Δ} {Z : Omega → ℤ} (hX : IsUniform X₁) (hi : Indep X₁ A)
    (eqGt5 : FactorsThru Z A) {m : ℝ} (hm : ∀ ω, |(Z ω : ℝ)| ≤ m) (h6 : m / q' ≤ s.J⁻¹ ^ 5) :
    ∃ (X : Omega → ZMod q) (E : Omega → ZMod (p ^ n)), IsUniform X ∧ IsUniform E ∧ Indep X (paired E A) ∧ Indep E (paired X₁ A) ∧
      dist (yo (fn210 X₁ fun ω => p * Z ω) ⊞₂ upperEndToNNRealDefToNNGe s.invPow s.lam • T.G j (fn210 E Z))
        (yo X ⊞₂ upperEndToNNRealDefToNNGe s.invPow s.lam • T.G j (fn210 E Z)) ≤ 3 * δ + 1 ∧
      dist (yo X₁ ⊞₂ upperEndToNNRealDefToNNGe s.invPow s.lam • T.G j E) (yo X ⊞₂ upperEndToNNRealDefToNNGe s.invPow s.lam • T.G j E) ≤ δ := by
  obtain ⟨Y, hY, iY⟩ := isUniform_and_indep_of_exists_omega (ZMod q') (hX.1.paired hi.2.1)
  obtain ⟨E₀, x3, dist_le_mul5⟩ := fn218 Y hY
  obtain ⟨E, hE, h8, h11⟩ := isUniform_and_indep_paired (V := zModDefOmega (p ^ n) (toInt Y)) iY (by tac4) x3
  have hat := h11.trans dist_le_mul5
  have i1 : Indep X₁ (paired (paired E Y) A) := (h8.eq520 hi).2
  obtain ⟨h9, iX⟩ := isUniform_and_indep (V := fun ω => -(p * toInt Y ω)) hX i1 (by tac4)
  set X := fn210 X₁ fun ω => -(p * toInt Y ω) with i2
  have i3 : Indep Y A := indep4 iY (factorsThru_paired _ _)
  have i4 : Indep E (paired X₁ A) := indep7 h8 (factorsThru_paired3 _ _)
  obtain ⟨x4, -⟩ := isUniform_and_indep hY i3 eqGt5
  obtain ⟨x5, -⟩ := isUniform_and_indep hE (indep4 i4 (factorsThru_paired _ _)) eqGt5
  have wrap := (prOf_eq_gt_ne3 hY (indep4 i3 eqGt5) hm).trans h6
  obtain ⟨x6, x7⟩ := h.fn71 4
  obtain ⟨-, x8⟩ := h.fn71 3
  have f3 : FactorsThru (fn210 Y Z) (paired (paired E Y) A) := fun ω ω' e => by
    simp only [paired, Prod.mk.injEq] at e
    simp only [fn210, e.1.2, eqGt5 ω ω' e.2]
  have i5 : IsUniformEqGtAnd s (fn210 E Z) (toInt (fn210 Y Z)) := by
    refine ⟨x5, (prOf_le_prOf_add_prOf hat wrap fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)⟩
    simp only [zModDefOmega, not_not] at h₁ h₂ ⊢
    rw [h₂, fn210, h₁, Int.cast_add]
  have x9 := hP X (fn210 Y Z) (fn210 E Z) (isUniform_paired3 h9 x4 (indep4 iX f3)) i5
  have h14 := hP X Y E (isUniform_paired3 h9 hY (indep4 iX (by tac4))) ⟨hE, hat.trans (by linarith)⟩
  have back : (fn210 X fun ω => p * toInt Y ω) = X₁ := funext fun ω => by simp [i2, fn210]
  rw [back] at h14
  refine ⟨X, E, h9, hE, indep4 iX (by tac4), i4, ?_, h14⟩
  have u₁ := (isUniform_and_indep (V := fun ω => p * Z ω) hX hi fun ω ω' e => by simp only [eqGt5 ω ω' e]).1
  have powMulAddPowAdd := (isUniform_and_indep (V := fun ω => p * toInt (fn210 Y Z) ω) h9 iX fun ω ω' e => by
    simp only [toInt, f3 ω ω' e]).1
  have up := imp2 h.le232 hq hS.eqv hS.up u₁ powMulAddPowAdd ((prOf_le_prOf fun ω x10 hw => x10 (by
    simp only [fn210, i2] at hw ⊢
    rw [hw]; push_cast; ring)).trans (wrap.trans (by linarith)))
  have := h.mul_pow_le_one h.lam_le_upperEnd_invPow.2
  have := dist_le_dist3 (yo (fn210 X₁ fun ω => p * Z ω)) (yo (fn210 X fun ω => p * toInt (fn210 Y Z) ω))
    (upperEndToNNRealDefToNNGe s.invPow s.lam • T.G j (fn210 E Z))
  linarith [dist_triangle (yo (fn210 X₁ fun ω => p * Z ω) ⊞₂ upperEndToNNRealDefToNNGe s.invPow s.lam • T.G j (fn210 E Z))
    (yo (fn210 X fun ω => p * toInt (fn210 Y Z) ω) ⊞₂ upperEndToNNRealDefToNNGe s.invPow s.lam • T.G j (fn210 E Z))
    (yo X ⊞₂ upperEndToNNRealDefToNNGe s.invPow s.lam • T.G j (fn210 E Z))]

include hj
theorem dist_le_mul_add {m : ℝ} (h6 : m / q' ≤ s.J⁻¹ ^ 5) {X₁ : Omega → ZMod q} {V : Omega → ℤ} (hX : IsUniform X₁) (hi : Indep X₁ V)
    (hV : ∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) : dist (yo (fn210 X₁ V)) (yo X₁) ≤ 4 * δ + 1 := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have div : ∀ ω, (p : ℤ) * (V ω / p) = V ω := fun ω =>
    Int.mul_ediv_cancel' ((dvd_pow_self _ j.succ_ne_zero).trans (hV ω).1)
  have small : ∀ ω, |((V ω / p : ℤ) : ℝ)| ≤ m := fun ω => by
    refine le_trans ?_ (hV ω).2
    exact_mod_cast Int.abs_ediv_le_abs _ _
  have h10 : FactorsThru (fun ω => V ω / p) V := by tac4
  obtain ⟨X, E, -, x2, -, h8, d₁, d₀⟩ := isUniform_and_isUniform_and h hq hS hP fn218 hX hi h10 small h6
  have statement_eq : T.G j (fn210 E fun ω => V ω / p) = T.G j E := by
    refine T.le26 j hj.le _ _ (isUniform_and_indep x2 (indep4 h8 (factorsThru_paired _ _)) h10).1 x2 fun ω => ?_
    have : (p : ℤ) ^ j ∣ V ω / p := by
      rw [← mul_dvd_mul_iff_left hp, div, ← pow_succ']
      exact (hV ω).1
    simpa [fn210] using (Int.castRingHom (ZMod (p ^ n))).map_dvd this
  simp only [statement_eq, div] at d₁
  have eqvIsEqvIsEqvIs := T.eqvIs3 j hj.le
  have cancel := (dist_eq_dist_and_eq h8 ((eqvIsEqvIsEqvIs.inPolar E x2).smul (upperEndToNNRealDefToNNGe s.invPow s.lam)) (dependsOnRV_smul eqvIsEqvIsEqvIs.eqv x2 (factorsThru3 _) _)
    ((hS.eqv.dependsOnRV (isUniform_and_indep hX hi (factorsThru3 V)).1).mono (by tac4)) ((hS.eqv.dependsOnRV hX).mono (factorsThru_paired3 _ _))).1
  rw [← cancel, eq70 _ (yo (fn210 X₁ V)), eq70 _ (yo X₁)]
  linarith [dist_triangle_right (yo (fn210 X₁ V) ⊞₂ upperEndToNNRealDefToNNGe s.invPow s.lam • T.G j E) (yo X₁ ⊞₂ upperEndToNNRealDefToNNGe s.invPow s.lam • T.G j E)
    (yo X ⊞₂ upperEndToNNRealDefToNNGe s.invPow s.lam • T.G j E)]

theorem dist_eq_gt_sub_mul_toInt_upperEnd (h6 : (p : ℝ) ^ n / q' ≤ s.J⁻¹ ^ 5) {X₁ : Omega → ZMod q} {E' : Omega → ZMod (p ^ n)}
    (hu : IsUniform (paired X₁ E')) : dist (yo (fn210 X₁ fun ω => -(p * toInt E' ω)) ⊞₂ upperEndToNNRealDefToNNGe s.invPow s.lam • T.G j E')
      (yo X₁ ⊞₂ upperEndToNNRealDefToNNGe s.invPow s.lam • T.G j E') ≤ 4 * δ + 1 := by
  obtain ⟨hX, x3, hi⟩ := isUniform_paired_iff_isUniform.1 hu
  have h10 : FactorsThru (fun ω => -toInt E' ω) E' := by tac4
  obtain ⟨X, E, h9, x2, iX, h8, d₁, d₀⟩ := isUniform_and_isUniform_and h hq hS hP fn218 hX hi h10
    (m := (p : ℝ) ^ n) (fun ω => by simpa using abs_toInt_abs_le2 E' ω) h6
  simp only [mul_neg] at d₁
  set R := upperEndToNNRealDefToNNGe s.invPow s.lam
  have eqvIsEqvIsEqvIs := T.eqvIs3 j hj.le
  have i1 : Indep E E' := indep4 h8 (factorsThru_paired _ _)
  obtain ⟨uD, addOneMulDefStruct⟩ := isUniform_and_indep x2 i1 h10
  have h11 : ∀ {L}, IsUniform L → InPolar (R • T.G j L) := fun hL => (eqvIsEqvIsEqvIs.inPolar _ hL).smul R
  have h14 : ∀ {L}, IsUniform L → DependsOnRV L (R • T.G j L) := fun hL => dependsOnRV_smul eqvIsEqvIsEqvIs.eqv hL (factorsThru3 _) R
  have flat : R • T.G j (fn210 E fun ω => -toInt E' ω) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ R • T.G j E' := by
    have := T.le15 j hj.le _ _ (isUniform_paired3 uD x3 addOneMulDefStruct)
    rw [show (fun ω => fn210 E (fun ω => -toInt E' ω) ω + E' ω) = E from funext fun ω => by simp [fn210, toInt_zMod_eq]] at this
    rw [← smul_eq_smul, ← smul_eq_smul, this]
  have move : ∀ {X₂ : Omega → ZMod q}, IsUniform X₂ → Indep E (paired X₂ E') →
      (yo X₂ ⊞₂ R • T.G j (fn210 E fun ω => -toInt E' ω)) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ (yo X₂ ⊞₂ R • T.G j E') ∧
      (yo X₂ ⊞₂ R • T.G j E) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ (yo X₂ ⊞₂ R • T.G j E') := fun {X₂} powMulAddPowAdd i₂ => by
    have x4 := (hS.eqv.dependsOnRV powMulAddPowAdd).mono (factorsThru_paired3 X₂ E')
    have fb := (h14 x3).mono (factorsThru_paired X₂ E')
    have i₃ := (isUniform_and_indep x2 i₂ (factorsThru2 h10 (factorsThru_paired _ _))).2
    constructor
    · rw [eq70 (yo X₂), ← (dist_eq_dist_and_eq i₃ (h11 uD) (h14 uD) x4 fb).2, eq504 i₃ (h11 uD) (h14 uD) x4 fb, flat,
        eq504 i₂ (h11 x2) (h14 x2) x4 fb]
    · rw [eq70 (yo X₂), ← (dist_eq_dist_and_eq i₂ (h11 x2) (h14 x2) x4 fb).2]
  have u₁ := (isUniform_and_indep (V := fun ω => -(p * toInt E' ω)) hX hi (by tac4)).1
  have i₁ : Indep E (paired (fn210 X₁ fun ω => -(p * toInt E' ω)) E') := indep4 h8 (by tac4)
  have i2 : Indep E (paired X E') := (iX.eq520 i1).2
  have e₁ := (dist_le_dist3 _ _ (R • T.G j E')).trans d₁
  have e₀ := (dist_le_dist3 _ _ (R • T.G j E')).trans d₀
  rw [(move u₁ i₁).1, (move h9 i2).1] at e₁
  rw [(move hX h8).2, (move h9 i2).2] at e₀
  have fb := (h14 x3).mono (factorsThru_paired X₁ E')
  rw [← (dist_eq_dist_and_eq h8 (h11 x2) (h14 x2) (dependsOnRV2 ((hS.eqv.dependsOnRV u₁).mono (by tac4)) fb)
    (dependsOnRV2 ((hS.eqv.dependsOnRV hX).mono (factorsThru_paired3 _ _)) fb)).1]
  exact (dist_triangle_right _ _ _).trans ((add_le_add e₁ e₀).trans_eq (by ring))

end CoreLib.ModP.NSLam
