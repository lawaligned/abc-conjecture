import Arithmetic.E.NSIsUniformP.EqCastSuccAdd

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid MetricCone

namespace FactPrimeNeZeroModPSystemIsDense

variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} [W.IsDense]

theorem dist_smul_ofRV_smul {n Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : LeSumAdd p n l θ R t J)
    (hQ : Real.log Q ≤ J) {A B : Omega → ZMod Q} (hA : IsUniform A) (hB : IsUniform B)
    (hAB : prOf (fun ω => A ω ≠ B ω) ≤ 2 * J⁻¹ ^ 3) : dist (l • ofRV W A) (l • ofRV W B) ≤ 1 := by
  have tendstoAtTop : 16 ≤ J := by nlinarith [hN.entropy.2.1, hN.entropy.2.2]
  have h6 : J⁻¹ ^ 3 ≤ 1 / 4 := by
    rw [inv_pow]
    have h4 : (4 : ℝ) ≤ J ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) tendstoAtTop 3)
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact h4)
  have h8 : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have h := dist_le_mul_add2 (x := fun E : Omega → ZMod Q => l • ofRV W E) (eqv_smul eqv_ofRV_omega_imp l) (le_iff_le3.1 (ofRV_omega_imp_ofRV.smul l)) hA hB hAB (by linarith)
  rw [ZMod.card] at h
  have hs : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log Q) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
    gcongr
  have hl : 0 ≤ (l : ℝ) := l.coe_nonneg
  nlinarith [hN.field119, mul_le_mul_of_nonneg_left hs hl]

end FactPrimeNeZeroModPSystemIsDense

open FactPrimeNeZeroModPSystemIsDense in
theorem factPrime138 (o1 : OmegaImpOmega) : FactPrimeNeZeroModPSystemIsDense := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN _ hS hY hP V h6 hV E h8 hat
  obtain ⟨g, h9, h10⟩ := o1 h6 h8.1
  have i1 : IsUniform (permute g E) := h8.permute g
  have h11 : prOf (fun ω => permute g E ω ≠ zModDefOmega _ V ω) ≤ J⁻¹ ^ 4 := by
    have loc : Loc fun ω => E ω ≠ zModDefOmega (p ^ j) V ω := (h8.1.paired h6.1).aux405 (by tac4)
    rw [← h9]
    exact (prOf_permute_eq_prOf g loc).trans_le hat
  have red : dist (condProjSmulOfRV Z x a l V) (Y E) = dist (condProjSmulOfRV Z x a l V) (Y (permute g E)) := by
    have h14 : g • condProjSmulOfRV Z x a l V = condProjSmulOfRV Z x a l V := dependsOnRV_condProj V _ g h9
    rw [← hY.1 g E h8, ← _root_.dist_smul g, h14]
  rw [red, hY.2 _ i1 (NSLam.indep7 h10 (NSLam.factorsThru_paired3 _ _))]
  clear red hat
  generalize permute g E = E' at i1 h11 h10
  let S : ZMod (p ^ j) × ℤ → ℤ := fun e => if e.1 = (e.2 : ZMod (p ^ j)) then e.2 - ((e.1.val : ℕ) : ℤ) else 0
  have hS' : ∀ ω, E' ω = zModDefOmega _ V ω → S (paired E' V ω) = V ω - toInt E' ω := fun ω e => ite_eq_left e
  obtain ⟨h, ⟨hT, x2⟩, ha⟩ := hP (paired E' V) S h10 fun ω => by
    have hm := hS.size.1
    have fn94 := abs_le.1 (show |(V ω : ℝ)| ≤ m / 2 by linarith [hV ω])
    have h₁ : ((E' ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast (ZMod.val_lt (E' ω)).le
    by_cases e : E' ω = zModDefOmega _ V ω
    · rw [hS' ω e]
      refine ⟨?_, ?_⟩
      · simp only [toInt]
        push_cast
        rw [abs_le]
        constructor <;> linarith [(E' ω).val.cast_nonneg (α := ℝ)]
      · have c : ((V ω - toInt E' ω : ℤ) : ZMod (p ^ j)) = 0 := by
          rw [Int.cast_sub, NSLam.toInt_zMod_eq, e, zModDefOmega, sub_self]
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ j)).1 c
    · have : S (paired E' V ω) = 0 := ite_eq_right e
      rw [this]
      exact ⟨by rw [Int.cast_zero, abs_zero]; linarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j], dvd_zero _⟩
  have h15 : permute h E' = E' := permute_eq3 hT (NSLam.factorsThru_paired3 _ _)
  have iX : Indep (x ∘ Z) (paired E' V) := NSLam.indep7 h10.symm fun _ _ e => congrArg x e
  obtain ⟨x3, -⟩ := NSLam.isUniform_and_indep (V := toInt E') hS.isUniform iX (by tac4)
  obtain ⟨x4, -⟩ := NSLam.isUniform_and_indep (V := V) hS.isUniform iX (by tac4)
  have h16 : permute h (fn210 (x ∘ Z) (toInt E')) = fn210 (permute h (x ∘ Z)) (toInt E') := by
    conv_rhs => rw [← h15]
    rfl
  have field35 : prOf (fun ω => fn210 (permute h (x ∘ Z)) (toInt E') ω ≠ fn210 (x ∘ Z) V ω) ≤ 2 * J⁻¹ ^ 3 := by
    have tendstoAtTop : 1 ≤ J := by nlinarith [hN.entropy.2.1, hN.entropy.2.2]
    have h17 : J⁻¹ ^ 4 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ tendstoAtTop) (by norm_num)
    refine (NSLam.prOf_le_prOf_add_prOf x2 h11 fun ω h₁ h₂ => ?_).trans (by linarith)
    push Not at h₁ h₂ ⊢
    simp only [fn210] at h₁ ⊢
    rw [h₁]
    simp only [Function.comp_apply]
    rw [hS' ω h₂]
    push_cast
    ring
  have hu : dist (h • (a ⊞₂ l • ofRV W (fn210 (x ∘ Z) (toInt E')))) (a ⊞₂ l • ofRV W (fn210 (x ∘ Z) V)) ≤ d + 1 := by
    rw [smulEqSmul, smul_comm h l, eqv_ofRV_omega_imp h _ x3, h16]
    exact (dist_dist2 _ _ _ _).trans (add_le_add ha
      (dist_smul_ofRV_smul hN hS.size.2.2 (h16 ▸ x3.permute h) x4 field35))
  have f₁ : DependsOnRV (paired Z E') (a ⊞₂ l • ofRV W (fn210 (x ∘ Z) (toInt E'))) :=
    dependsOnRV2 (hS.fix.mono (NSLam.factorsThru_paired3 _ _)) (dependsOnRV_smul2 ((eqv_ofRV_omega_imp.dependsOnRV x3).mono (by tac4)) l)
  have f₂ : DependsOnRV (paired Z V) (a ⊞₂ l • ofRV W (fn210 (x ∘ Z) V)) :=
    dependsOnRV2 (hS.fix.mono (NSLam.factorsThru_paired3 _ _)) (dependsOnRV_smul2 ((eqv_ofRV_omega_imp.dependsOnRV x4).mono (by tac4)) l)
  have p₁ := condProj_eq_condProj3 h10.symm (NSLam.factorsThru_paired3 _ _) f₁
  rw [condProj_eq_condProj (NSLam.factorsThru_toInt2 E') (by tac4)] at p₁
  have p₂ := condProj_eq_condProj3 h10.symm (NSLam.factorsThru_paired _ _) f₂
  have p₃ := smul_condProj_eq_condProj h (paired E' V) (a ⊞₂ l • ofRV W (fn210 (x ∘ Z) (toInt E')))
  rw [hT, dependsOnRV_condProj _ _ h hT] at p₃
  unfold condProjSmulOfRV
  rw [← p₁, ← p₂, p₃, dist_comm]
  exact (dist_condProj_le_dist _ _ _).trans hu

end Arithmetic2.E.NSIsUniformP
