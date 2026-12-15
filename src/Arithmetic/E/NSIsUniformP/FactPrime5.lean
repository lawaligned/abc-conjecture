import Arithmetic.E.NSIsUniformP.EqCastSuccAdd

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid CoreLib.ModP.NSLam MetricCone

namespace FactPrimeNeZero

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {Q : ℕ} [NeZero Q] {Δ Γ Θ : Type}

omit [NeZero p] in
theorem smul_ofRV_smul_ofRV {D : Omega → Γ} {T : Omega → Θ} {V : Omega → Δ} (h : Indep D T) (hV : FactorsThru V T) {a : W.M.F}
    (ha : ModP.DependsOnRV T a) (l : ℝ≥0) : l • ofRV W D ⊞₂ (a ⊞₂ l • ofRV W V) = a ⊞₂ l • ofRV W (paired D V) := by
  have x2 := (inPolar_ofRV3 (W := W) h.1).smul l
  have mulVarWtZero : ModP.DependsOnRV D (l • ofRV W D) := dependsOnRV_smul2 (dependsOnRV_ofRV h.1) l
  have d4 : ModP.DependsOnRV T (l • ofRV W V) := (dependsOnRV_smul2 (dependsOnRV_ofRV (h.2.1.aux405 hV)) l).mono hV
  rw [(ofRV_paired_eq_ofRV (indep4 h hV)).1, smul_eq_smul, eq70 a, (dist_eq_dist_and_eq h x2 mulVarWtZero d4 ha).2]
  exact eq70 _ _

omit [NeZero Q] in
theorem smul_ofRV_eq_condProj {j : ℕ} {Z : Omega → Δ} {x : Δ → ZMod Q} {a : W.M.F} {l : ℝ≥0} {Y : OmegaImpZMod W j}
    (hY : EqvAndIsUniformImpIndep Z x a l Y) (ha : ModP.DependsOnRV Z a) {D E : Omega → ZMod (p ^ j)} (hu : IsUniform (paired D E))
    (hi : Indep (paired D E) Z) :
    l • ofRV W D ⊞₂ Y E = condProj (paired D E) (a ⊞₂ l • ofRV W (paired D (fn210 (x ∘ Z) (toInt E)))) := by
  obtain ⟨-, h6, h8⟩ := isUniform_paired_iff_isUniform.1 hu
  have addOneMulDefStruct : Indep D (paired Z E) := indep4 (indep6 h8 hi) (factorsThru_paired4 (factorsThru_paired _ _) (factorsThru_paired3 _ _))
  have d4 : FactorsThru (fn210 (x ∘ Z) (toInt E)) (paired Z E) := by tac4
  have d5 : ModP.DependsOnRV (paired Z E) (a ⊞₂ l • ofRV W (fn210 (x ∘ Z) (toInt E))) :=
    dependsOnRV2 (ha.mono (factorsThru_paired3 _ _)) (dependsOnRV_smul2 (dependsOnRV_ofRV ((addOneMulDefStruct.2.1).aux405 d4)) l |>.mono d4)
  rw [hY.2 E h6 (indep7 hi (factorsThru_paired _ _)), condProjSmulOfRV, condProj_eq_condProj (by tac4) (factorsThru_toInt2 E),
    ← condProj_paired_eq_condProj addOneMulDefStruct (factorsThru_paired _ _) ((inPolar_ofRV3 (W := W) addOneMulDefStruct.1).smul l) (dependsOnRV_smul2 (dependsOnRV_ofRV addOneMulDefStruct.1) l) d5,
    smul_ofRV_smul_ofRV addOneMulDefStruct d4 (ha.mono (factorsThru_paired3 _ _))]

theorem le_mul6 {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : LeSumAdd p n l θ R t J) (hj : j ≤ n) (hQ : Real.log Q ≤ J) :
    J⁻¹ ^ 3 ≤ 1 / 2 ∧
      4 * l * √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤ 1 := by
  obtain ⟨hn, ht, htJ⟩ := hN.entropy
  have tendstoAtTop : 16 ≤ J := by nlinarith
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by exact_mod_cast NeZero.ne Q), Real.log_pow]
    have : (j : ℝ) * Real.log p ≤ n * Real.log p := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) lp
    linarith
  have h9 : 0 < J⁻¹ ^ 3 := by positivity
  have h10 : 2 * J⁻¹ ^ 3 ≤ 2⁻¹ := by
    have : J⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) tendstoAtTop
    have : J⁻¹ ^ 3 ≤ 16⁻¹ ^ 3 := pow_le_pow_left₀ (by positivity) this 3
    norm_num at this ⊢
    linarith
  have mono : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h9.le, by linarith⟩ ⟨by linarith, h10⟩ (by linarith)
  have inner : J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J⁻¹ ^ 3 * J := by
    nlinarith
  have root := Real.sqrt_le_sqrt (add_le_add mono inner)
  have := hN.field119
  have relAlgDef : (0 : ℝ) ≤ l := l.2
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left root relAlgDef]⟩

end FactPrimeNeZero

open FactPrimeNeZero in
theorem factPrime109 : FactPrimeNeZero := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN hj hs hY hP
  obtain ⟨E, h6, x2⟩ := isUniform_and_indep_of_exists_omega (ZMod (p ^ j)) hs.loc
  obtain ⟨D, uD, addOneMulDefStruct⟩ := isUniform_and_indep_of_exists_omega (ZMod (p ^ j)) (h6.1.paired hs.loc)
  have h8 : Indep D E := indep4 addOneMulDefStruct (factorsThru_paired3 _ _)
  have i1 : Indep (paired D E) Z := (indep_paired addOneMulDefStruct x2).symm
  set E' : Omega → ZMod (p ^ j) := fun ω => E ω + D ω with f3
  have f4 : FactorsThru E' (paired D E) := by rw [f3]; tac4
  obtain ⟨x3, h9⟩ := shift h6 h8.symm (factorsThru3 D)
  have part : FactorsThru (paired D E) (paired D E') := fun ω ω' e => by
    simp only [paired, Prod.mk.injEq, f3] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have i2 : Indep (paired D E') Z := indep7 i1 (factorsThru_paired4 (factorsThru_paired3 _ _) f4)
  refine isUniform8 hY.1 (eqv_smul eqv_ofRV_omega_imp l) (isUniform_paired3 h6 uD h8.symm) ?_
  rw [eq70 (Y _), eq70 (Y E), smul_ofRV_eq_condProj hY hs.fix (isUniform_paired3 uD x3 h9.symm) i2,
    smul_ofRV_eq_condProj hY hs.fix (isUniform_paired3 uD h6 h8) i1, condProj_eq_condProj (factorsThru_paired4 (factorsThru_paired3 _ _) f4) part]
  set S : ZMod (p ^ j) × ZMod (p ^ j) → ℤ := fun c => (c.1.val : ℤ) + c.2.val - ((c.2 + c.1).val : ℤ) with hS
  have size : ∀ ω, |(S (paired D E ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (paired D E ω) := fun ω => by
    refine ⟨?_, ?_⟩
    · have h₁ := (ZMod.val_lt (D ω)); have h₂ := ZMod.val_lt (E ω); have h₃ := ZMod.val_lt (E ω + D ω)
      have b₁ : ((D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₁.le
      have b₂ : ((E ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₂.le
      have b₃ : ((E ω + D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₃.le
      simp only [hS, paired]
      push_cast
      rw [abs_le]
      constructor <;> linarith [hs.size.1, (Nat.cast_nonneg (D ω).val : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (E ω).val : (0 : ℝ) ≤ _), (Nat.cast_nonneg (E ω + D ω).val : (0 : ℝ) ≤ _)]
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [hS, paired]
      push_cast
      simp
      abel
  obtain ⟨g, ⟨x4, permuteCoordOfFieldEqCoordOf⟩, ga⟩ := hP (paired D E) S i1 size
  have mulAddSubMulAdd : permute g D = D := permute_eq3 x4 (factorsThru_paired3 _ _)
  have h10 : permute g E' = E' := permute_eq3 x4 f4
  set V := paired D (fn210 (x ∘ Z) (toInt E')) with hV
  have d4 : FactorsThru V (paired Z (paired D E)) := by rw [hV, f3]; tac4
  have l2 : Loc V := (hs.loc.paired i1.1).aux405 d4
  rw [← dependsOnRV_condProj (paired D E) _ g x4, smul_condProj_eq_condProj, x4]
  refine (dist_condProj_le_dist _ _ _).trans ?_
  have h11 : permute g V = paired D (fn210 (permute g (x ∘ Z)) (toInt E')) := by
    show paired (permute g D) (fn210 (permute g (x ∘ Z)) (toInt (permute g E'))) = _
    rw [mulAddSubMulAdd, h10]
  rw [smulEqSmul, smul_comm, smul_ofRV_eq_ofRV g l2, h11]
  refine (dist_dist2 _ _ _ _).trans ?_
  have iX : Indep (x ∘ Z) (paired D E) := indep7 i1.symm fun ω ω' e => by simp only [Function.comp, e]
  obtain ⟨u₁, i₁⟩ := isUniform_and_indep (V := toInt E') hs.isUniform iX (by rw [f3]; tac4)
  obtain ⟨powMulAddPowAdd, i₂⟩ := isUniform_and_indep (V := toInt E) hs.isUniform iX (by tac4)
  obtain ⟨u₃, i₃⟩ := isUniform_and_indep (V := toInt D) powMulAddPowAdd i₂ (by tac4)
  have i3 : IsUniform V := isUniform_paired3 uD u₁ (indep4 i₁ (factorsThru_paired3 _ _)).symm
  have h14 := i3.permute g
  rw [h11] at h14
  have x5 := isUniform_paired3 uD u₃ (indep4 i₃ (factorsThru_paired3 _ _)).symm
  have statement_eq : ofRV W (paired D (fn210 (x ∘ Z) (toInt E))) = ofRV W (paired D (fn210 (fn210 (x ∘ Z) (toInt E)) (toInt D))) := by
    refine ofRV_eq_ofRV3 (fun ω ω' e => ?_) fun ω ω' e => ?_ <;> simp only [paired, fn210, toInt, Prod.mk.injEq] at e ⊢ <;>
      obtain ⟨e₁, e₂⟩ := e
    · rw [e₁] at e₂
      exact ⟨e₁, add_right_cancel e₂⟩
    · exact ⟨e₁, by rw [e₂, e₁]⟩
  have hpr : prOf (fun ω => paired D (fn210 (permute g (x ∘ Z)) (toInt E')) ω ≠ paired D (fn210 (fn210 (x ∘ Z) (toInt E)) (toInt D)) ω) ≤
      J⁻¹ ^ 3 := by
    refine (prOf_le_prOf fun ω x6 => ?_).trans permuteCoordOfFieldEqCoordOf
    intro heq
    apply x6
    simp only [paired, fn210, Prod.mk.injEq, true_and]
    rw [heq]
    simp only [fn210, hS, toInt, f3, paired, Function.comp]
    push_cast
    ring
  obtain ⟨fn230, fn224⟩ := le_mul6 hN hj hs.size.2.2
  have imp2 := dist_le_mul_add2 (eqv_smul (eqv_ofRV_omega_imp (W := W)) l) (le_iff_le3.1 ((ofRV_omega_imp_ofRV (W := W)).smul l)) h14 x5 hpr fn230
  rw [statement_eq]
  linarith

end Arithmetic2.E.NSIsUniformP
