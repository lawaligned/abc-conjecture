module

public import Arithmetic.CoreLib.ModP.LamLeUpperEndInvPow

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSLam
open MetricCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : Lam s n C₀ p)

omit [NeZero p] in
theorem condProj_smul_eq_gt_eq_gt {Γ Δ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] {y : (Omega → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0)
    {E L : Omega → Γ} {Q : Omega → Δ} (hu : IsUniform (paired E Q)) (hL : IsUniform L) (hi : Indep (paired E Q) L) :
    condProj L (y (fun ω => E ω - L ω) ⊞₂ l • ofRV W (paired E Q)) = aux28 W l y L := by
  obtain ⟨x7, h10, h6⟩ := isUniform_paired_iff_isUniform.1 hu
  have i2 : Indep Q (paired E L) := (indep_paired hi.symm h6).mono (factorsThru3 _) (by tac4)
  obtain ⟨uD, addOneMulDefStruct⟩ := isUniform_eq_gt_sub x7 (indep7 hi (factorsThru_paired3 _ _)) (factorsThru3 L)
  have h11 : DependsOnRV (paired E L) (y fun ω => E ω - L ω) := (hy.dependsOnRV uD).mono (by tac4)
  have linFormEvensAbbrev : DependsOnRV (paired E L) (l • ofRV W E) := dependsOnRV_smul eqv_ofRV_omega_imp x7 (factorsThru_paired3 _ _) l
  have x8 := (inPolar_ofRV3 (W := W) h10.1).smul l
  have d4 : DependsOnRV Q (l • ofRV W Q) := dependsOnRV_smul2 (dependsOnRV_ofRV h10.1) l
  rw [(ofRV_paired_eq_ofRV h6).1, smul_eq_smul, eq70 (l • ofRV W E), ← eq504 i2 x8 d4 h11 linFormEvensAbbrev,
    condProj_eq_condProj4 i2 (factorsThru_paired _ _) x8 d4 (dependsOnRV2 h11 linFormEvensAbbrev), aux_eq_condProj_smul hy l (isUniform_paired3 hL uD addOneMulDefStruct.symm)]
  simp

include h
omit [NeZero p] [W.IsDense] in
theorem ofRV_ofRV_ofRV {q m : ℕ} [NeZero q] [NeZero m] (hq : Real.log q ≤ s.J) {X : Omega → ZMod q} {E : Omega → ZMod m}
    {Q : Omega → Fin (q / m)} (hX : Loc X) (hu : Loc (paired E Q))
    (hpr : prOf (fun ω => toInt X ω ≠ toInt E ω + m * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 3) :
    dist (ofRV W X) (ofRV W (paired E Q)) ≤ 2 * pow2 s := by
  have back : FactorsThru (paired E Q) fun ω => toInt E ω + m * (Q ω : ℕ) := fun ω ω' e => by
    have h10 : E ω = E ω' := by simpa [toInt_zMod_eq] using congrArg (Int.cast : ℤ → ZMod m) e
    have m0 : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
    simp only [toInt, h10, add_right_inj, mul_eq_mul_left_iff, m0, or_false, Nat.cast_inj] at e
    exact Prod.ext h10 (Fin.ext e)
  have h11 : FactorsThru (fun ω => toInt E ω + m * (Q ω : ℕ)) (paired E Q) := by tac4
  have card : ∀ {Γ : Type} [Fintype Γ] (Z : Omega → Γ) (f : Γ → ℤ), (Set.range (f ∘ Z)).ncard ≤ Fintype.card Γ :=
    fun Z f => by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, Set.range_comp]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard (Set.subset_univ _))
  rw [ofRV_eq_ofRV3 (factorsThru_toInt2 X) (by tac4 : FactorsThru (toInt X) X), ofRV_eq_ofRV3 back h11]
  refine dist_ofRV_le_mul h.le232 (hX.aux405 (by tac4)) (hu.aux405 h11) (N := q) ?_ ?_ hq hpr
  · exact (card X fun x => x.val).trans_eq (ZMod.card q)
  · refine (card (paired E Q) fun a => a.1.val + m * (a.2 : ℕ)).trans ?_
    simpa using Nat.mul_div_le q m

theorem add_one_of_exists {T : TowerConstants2 W n s.lam s.invPow} {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] (hq : Real.log q ≤ s.J)
    (h10 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hle : p ^ n ≤ q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (h11 : ρ ≤ s.lam)
    {X' : Omega → ZMod q} {V : Omega → ℤ} (hX : IsUniform X') (hi : Indep X' V) {m : ℝ} (hm : ∀ ω, |(V ω : ℝ)| ≤ m)
    (h14 : m / q ≤ s.J⁻¹ ^ 5) {X₀ L₀ : Omega → ZMod (p ^ n)} (i2 : IsUniform X₀)
    (h15 : prOf (fun ω => X₀ ω ≠ zModDefOmega _ (toInt X') ω) ≤ 2 * s.J⁻¹ ^ 5) (i1 : IsUniform L₀)
    (h8 : prOf (fun ω => L₀ ω ≠ zModDefOmega _ V ω) ≤ 2 * s.J⁻¹ ^ 5) : ∃ E₀, IsUniformEqGtAnd s E₀ (toInt X') ∧ ∀ E, IsUniformEqGtAnd s E V →
      dist (condProj V (ρ • T.q j E₀ ⊞₂ s.eq24 • ofRV W (fn210 X' V))) (s.eq24 • T.G (j + 1) E) ≤ √(s.lam ^ 2 / ρ) + 3 := by
  obtain ⟨x2, x3⟩ := h.fn71 4
  obtain ⟨x4, x5⟩ := h.fn71 3
  obtain ⟨L, x6, iL, h9⟩ := isUniform_and_indep_paired (V := zModDefOmega (p ^ n) V) hi.symm (by tac4) i1
  obtain ⟨E₀, x7, x8, h16⟩ := isUniform_and_indep_paired (V := zModDefOmega (p ^ n) (toInt X')) iL.symm (by tac4) i2
  replace h9 := h9.trans h8
  replace h16 := h16.trans h15
  refine ⟨E₀, ⟨x7, h16.trans (by linarith)⟩, fun E hE => ?_⟩
  obtain ⟨h17, x9⟩ := isUniform_and_indep hX iL.symm (factorsThru_paired _ _)
  obtain ⟨E'', Q, h18, h6, split⟩ := aux238 hle h17 x9
  replace split := split.trans (by exact_mod_cast h10)
  have wrap := (prOf_eq_gt_ne3 hX hi hm).trans h14
  have x10 := (isUniform_paired_iff_isUniform.1 h18).1
  have uD := (isUniform_eq_gt_sub x10 (h6.mono (factorsThru_paired3 _ _) (factorsThru_paired3 _ _)) (factorsThru3 L)).1
  have h19 : prOf (fun ω => E₀ ω ≠ E'' ω - L ω) ≤ s.J⁻¹ ^ 3 := by
    refine (prOf_le_prOf_add_prOf (prOf_eq_gt_or h16 h9) (prOf_eq_gt_or split wrap) fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)
    simp only [not_or, not_not, zModDefOmega] at h₁ h₂
    have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) (h₂.1.symm.trans h₂.2)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, toInt_zMod_eq] at this
    rw [h₁.1, h₁.2, this, add_sub_cancel_right]
  have eqvIsEqvIsEqvIs := T.ltEqvIs j hj
  have dq := imp2 h.le232 h.log_card_zMod_pow_le eqvIsEqvIsEqvIs.eqv (le_iff_le3.1 (T.field141 j hj)) x7 uD h19
  have x11 := ofRV_ofRV_ofRV (W := W) h hq h17.1 h18.1 (split.trans (by linarith))
  have x12 := imp2 h.le232 h.log_card_zMod_pow_le (T.eqvIs3 (j + 1) hj).eqv (isUniform_zero_eq_gt_one_ge_zero (T.field126 (j + 1) hj)) x6 hE.1
    ((prOf_le_prOf_add_prOf h9 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  set u := ρ • T.q j E₀ ⊞₂ s.eq24 • ofRV W (fn210 X' V) with hu
  set u' := ρ • T.q j (fun ω => E'' ω - L ω) ⊞₂ s.eq24 • ofRV W (paired E'' Q) with hu'
  have e₁ : condProj (paired L V) u = condProj V u := condProj_eq_condProj2 x8 (factorsThru_paired _ _)
    (dependsOnRV2 (dependsOnRV_smul eqvIsEqvIsEqvIs.eqv x7 (by tac4) ρ) (dependsOnRV_smul eqv_ofRV_omega_imp h17 (by tac4) _))
  have e₂ : condProj (paired L V) u' = condProj L u' := condProj_eq_condProj2 h6 (factorsThru_paired3 _ _)
    (dependsOnRV2 (dependsOnRV_smul eqvIsEqvIsEqvIs.eqv uD (by tac4) ρ) (dependsOnRV_smul eqv_ofRV_omega_imp h18 (factorsThru_paired3 _ _) _))
  have e₃ : condProj L u' = aux28 W s.eq24 (fun E' => ρ • T.q j E') L :=
    condProj_smul_eq_gt_eq_gt (eqv_smul eqvIsEqvIsEqvIs.eqv ρ) s.eq24 h18 x6 (indep4 h6 (factorsThru_paired3 _ _))
  have x13 := Real.le_sqrt_of_sq_le (T.ltGeZeroOneLe j hj ρ hρ L x6).2
  have h20 : dist u u' ≤ 2 := by
    refine (dist_dist2 _ _ _ _).trans ?_
    rw [MetricCone.dist_smul_eq_mul_dist, MetricCone.dist_smul_eq_mul_dist, h.eq_lam]
    have h₁ : (ρ : ℝ) * dist (T.q j E₀) (T.q j fun ω => E'' ω - L ω) ≤ s.lam * (4 * (2 * s.lam) * pow2 s) := by
      refine mul_le_mul h11 (dq.trans ?_) dist_nonneg h.zero_lt_lam.le
      have := h.lam_le_upperEnd_invPow.2
      have := zero_le_pow2 s
      rw [mul_zero, zero_add]
      gcongr
    have h₂ := mul_le_mul_of_nonneg_left x11 h.zero_lt_lam.le
    nlinarith [h.mulLamPowMulPow, h.mul_pow_le_one (ϱ := s.lam) (by linarith [h.zero_lt_lam]), zero_le_pow2 s, h.zero_lt_lam]
  have h22 : dist (s.eq24 • T.G (j + 1) L) (s.eq24 • T.G (j + 1) E) ≤ 1 := by
    rw [MetricCone.dist_smul_eq_mul_dist, h.eq_lam]
    refine (mul_le_mul_of_nonneg_left x12 h.zero_lt_lam.le).trans ?_
    simpa [mul_left_comm, mul_assoc] using h.mul_pow_le_one (ϱ := s.lam) (by linarith [h.zero_lt_lam])
  have subLe := (dist_condProj_le_dist (paired L V) u u').trans h20
  rw [e₁, e₂, e₃] at subLe
  linarith [dist_triangle4 (condProj V u) (aux28 W s.eq24 (fun E' => ρ • T.q j E') L) (s.eq24 • T.G (j + 1) L)
    (s.eq24 • T.G (j + 1) E), show dist (aux28 W s.eq24 (fun E' => ρ • T.q j E') L) (s.eq24 • T.G (j + 1) L) ≤ _ from x13]

theorem eqEq7 {x x' : (Omega → ZMod (p ^ n)) → W.M.F} {X Y : Omega → ℤ} {Q : ℤ} {E' L₀ : Omega → ZMod (p ^ n)} (hx : EqvIsUniformImp x)
    (hx' : EqvIsUniformImp x') (le : Le x (ofRV W)) (i1 : IsUniform L₀)
    (h8 : prOf (fun ω => L₀ ω ≠ zModDefOmega _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (i2 : IsUniform E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (h10 : prOf (fun ω => E' ω ≠ zModDefOmega _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, IsUniform (paired E₁ E₂) ∧ prOf (fun ω => E₁ ω ≠ zModDefOmega _ X ω ∨ E₂ ω ≠ zModDefOmega _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, IsUniformEqGtAnd s E (fun ω => X ω + Q * Y ω) →
        dist (condProj (fun ω => X ω + Q * Y ω) (x (addMul E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * pow2 s := by
  obtain ⟨x2, x3⟩ := h.fn71 4
  obtain ⟨x4, x5⟩ := h.fn71 3
  set V := fun ω => X ω + Q * Y ω with hV
  have f3 : FactorsThru (zModDefOmega (p ^ n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, x6, iL, h9⟩ := isUniform_and_indep_paired hi.symm f3 i1
  replace h9 := h9.trans h8
  obtain ⟨u₁, i₁⟩ := isUniform_eq_gt_sub (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) x6 (indep7 iL (factorsThru_paired3 _ _))
    (by tac4)
  refine ⟨_, E', isUniform_paired3 u₁ i2 i₁, ?_, fun E hE => ?_⟩
  · refine (prOf_le_prOf_add_prOf h9 h10 fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, zModDefOmega, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show addMul (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L from funext fun ω => by simp [addMul], eq70,
    condProj_eq_condProj4 iL.symm (factorsThru_paired _ _) (hx'.inPolar _ i2) (hx'.eqv.dependsOnRV i2) ((hx.eqv.dependsOnRV x6).mono (factorsThru_paired3 _ _))]
  have d₁ := dist_condProj_le_mul h.le232 h.log_card_zMod_pow_le hx.eqv (isUniform_zero_eq_gt_one_ge_zero le) x6 hi.2.1 f3 h9 (by linarith)
  have d₂ := imp2 h.le232 h.log_card_zMod_pow_le hx.eqv (isUniform_zero_eq_gt_one_ge_zero le) x6 hE.1
    ((prOf_le_prOf_add_prOf h9 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (condProj V (x L)) (x E) (x L)]

end CoreLib.ModP.NSLam
