import Arithmetic.ExplicitBounds.NSFactPrimeAnd.GlobalSystemFintypeDecidableEq5
import Arithmetic.CoreLib.SubUnitFintype.SubUnitFintype

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds2.NSFactPrimeAnd

open CoreLib CoreLib.NSAbsFinEq MetricCone ExplicitBounds2.NSEqGtExists

def GlobalSystemFintypeDecidableEq3 : Prop :=
  ∀ {A : GlobalSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → omegaImpVariable} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : TranslationFinImp Z α γ y ρ k N H π') {d : DegreeFn A} {n : ℕ}
        (S : FinsetPrimesMem d n),
    A.RangeStepFinite y → 2 ≤ k → (∀ v, N v < 0) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
      (∀ t : Finset Nat.Primes, ∑ ℓ ∈ t, τ₀ ℓ * Real.log (ℓ : ℕ) ≤ F.mulAddMul4 S) ∧
      ∀ (ℓ : Nat.Primes) (u : ℕ), 0 < u →
        let m : ℝ≥0 := padicValInt ℓ u
        dist ((A.pl ℓ).eq55 (m • (k : ℝ≥0)⁻¹ • F.oneNamespaceDefPred (0, 1)))
            ((A.pl ℓ).eq55 (m • (k : ℝ≥0)⁻¹ • F.oneNamespaceDefPred ((u : ℤ), 1))) ≤
          2 * m + √(m ^ 2 * (8 * (nrm (F.oneNamespaceDefPred (0, 1)).average2 / k) + 4) + 4 * m * (ρ + 1) * τ₀ ℓ / k)

private theorem dist_smul_le_mul_add_sqrt_pow {L : Type} [ValLattice L] (v : Place2 L) (x₀ x₁ z : RFiltration L)
    (m : ℝ≥0) (X c : ℝ) (h6 : nrm x₀.average2 = X) (hX₁ : nrm x₁.average2 = X) (hz : dist z x₀ ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x₁ (v.eq55 (m • z))) :
    dist (v.eq55 (m • x₀)) (v.eq55 (m • x₁)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have hX : 0 ≤ X := h6 ▸ zero_le_nrm _
  have hm : (0 : ℝ) ≤ m := m.2
  have imp2 : dist (v.eq55 (m • x₀)) (v.eq55 (m • z)) ≤ 2 * m := by
    refine (v.of_dist_le _ _).1.trans ?_
    rw [RFiltration.smul_average_eq_smul, RFiltration.smul_average_eq_smul, MetricCone.dist_smul_eq_mul_dist]
    have h : dist x₀.average2 z.average2 ≤ 2 :=
      (RFiltration.dist_average_le_dist_average v.totalOf_eq_one x₀ z).trans ((dist_comm x₀ z).le.trans hz)
    nlinarith
  have e₀ : dist (v.eq55 (m • x₀)) PosPath.o = m * X := by
    rw [v.dist_eq_nrm_average, RFiltration.smul_average_eq_smul, MetricCone.nrm_smul_eq_mul_nrm, h6]
  have ho : dist (v.eq55 (m • z)) PosPath.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.eq55 (m • z)) (v.eq55 (m • x₀)) PosPath.o,
      dist_comm (v.eq55 (m • z)) (v.eq55 (m • x₀))]
  have field5 := (v.dist_pow_le_dist_of_inner__average (m • x₁) (m • z)).2 _ (v.of_dist_le (m • z) (m • z)).2.1
  have bs : v.b (m • x₁) (v.eq55 (m • z)) = m * v.b x₁ (v.eq55 (m • z)) := by
    simpa [RFiltration.aux_zero_eq2] using v.smulEq m 0 x₁ (v.eq55 (m • z))
  rw [bs, RFiltration.smul_average_eq_smul, MetricCone.nrm_smul_eq_mul_nrm, hX₁] at field5
  have sq : dist (v.eq55 (m • z)) PosPath.o ^ 2 ≤ (m * (X + 2)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg ho 2
  have key : dist (v.eq55 (m • z)) (v.eq55 (m • x₁)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb hm]
  linarith [dist_triangle (v.eq55 (m • x₀)) (v.eq55 (m • z)) (v.eq55 (m • x₁))]

theorem globalSystem10 : GlobalSystemFintypeDecidableEq3 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have adm : ∀ u : ℤ, 0 ≤ u → F.Pred6 (u, 1) := fun u hu =>
    ⟨isCoprime_one_right, one_ne_zero, fun v h => by have := hN v; rw [mul_one] at h; omega⟩
  have x2 := globalSystem55 F (0, 1) (adm 0 le_rfl)
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.structField.mulAdd_sub_one F.fn159 (by simpa [oneNamespaceGlobalSystem] using x2)
  have h8 : F.fn159.eq_add = k * ρ := by simp [ProjLine.Data2.eq_add, F.eq74]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.fn159.z v) = d.D y := fun v => by
      rw [F.eqTranslationSmul]; exact d.eqEq_eq5 _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h8,
      F.eq69, TranslationFinImp.mulAddMul4]
    push_cast
    ring
  dsimp only
  obtain ⟨x3, integralIn3, -, -⟩ := globalSystem94 F S (0, 1) hy (adm 0 le_rfl)
  obtain ⟨z, x4, -, x5, x6⟩ := NSAbsDivLam.aux477 d x3 ((k : ℝ≥0)⁻¹)
  have i1 : ProjLine.IntegralIn z (ρ + 1) := by
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    have h := x6 _ integralIn3
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne')
    (by simpa [oneNamespaceGlobalSystem] using globalSystem55 F _ (adm u u.cast_nonneg)) x4 i1
  have fn82 := ProjLine.fn82 A.mass F.fn159.toData2 hk 1 (by simp) (by simpa [oneNamespaceGlobalSystem] using x2) k (by simp)
    (by positivity) z (ρ + 1) i1
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
    neg_zero, NNReal.coe_natCast] at fn82
  have short := RFiltration.dist_average_le_dist_average (A.pl ℓ).totalOf_eq_one z ((k : ℝ≥0)⁻¹ • F.oneNamespaceDefPred (0, 1))
  rw [RFiltration.smul_average_eq_smul] at short
  have e₀ : F.oneNamespaceDefPred (0, 1) = F.fn159.eq20 (0, 1) := by
    simp only [TranslationFinImp.oneNamespaceDefPred, oneNamespaceGlobalSystem, Int.cast_zero, Int.cast_one]
  have e₁ : F.oneNamespaceDefPred ((u : ℤ), 1) = F.fn159.eq20 (((u : ℤ) : ℚ), 1) := by
    simp only [TranslationFinImp.oneNamespaceDefPred, oneNamespaceGlobalSystem, Int.cast_one]
  rw [← e₀] at fn82
  set X := nrm (F.oneNamespaceDefPred (0, 1)).average2 with hX
  have h6 : 0 ≤ X := zero_le_nrm _
  clear_value X
  have hQ : X ^ 2 / k - 2 * X ≤
      (F.fn159.h A.mass).sub3 1 z (ρ + 1) - z.average * ∑ v, (F.fn159.z v).average := by
    nlinarith [fn82, mul_le_mul_of_nonneg_right (short.trans x5) h6]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by
    rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((X / k) ^ 2 - 2 * (X / k)) - 2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤
      (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.oneNamespaceDefPred ((u : ℤ), 1)) ((A.pl ℓ).eq55 (m • z)) := by
    have h := (A.pl ℓ).smulEq (k : ℝ≥0)⁻¹ 0 (F.oneNamespaceDefPred ((u : ℤ), 1)) ((A.pl ℓ).eq55 (m • z))
    rw [RFiltration.aux_zero_eq2, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e₁]
    rw [← mm] at G
    have hG := (sub_le_sub_right (mul_le_mul_of_nonneg_left hQ m.coe_nonneg)
      (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le))
    field_simp
  have h9 : nrm ((k : ℝ≥0)⁻¹ • F.oneNamespaceDefPred (0, 1)).average2 = X / k := by
    rw [RFiltration.smul_average_eq_smul, MetricCone.nrm_smul_eq_mul_nrm, ← hX, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX₁ : nrm ((k : ℝ≥0)⁻¹ • F.oneNamespaceDefPred ((u : ℤ), 1)).average2 = X / k := by
    rw [RFiltration.smul_average_eq_smul, MetricCone.nrm_smul_eq_mul_nrm,
      globalSystem86 F _ _ (adm u u.cast_nonneg) (adm 0 le_rfl), ← hX,
      NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  refine (dist_smul_le_mul_add_sqrt_pow (A.pl ℓ) _ _ z m _ _ h9 hX₁ x5 hb).trans (le_of_eq ?_)
  congr 2
  ring

end ExplicitBounds2.NSFactPrimeAnd
