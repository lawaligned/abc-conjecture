import Arithmetic.E.NSIsUniformP.EqCastSuccAdd

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid MetricCone

theorem factPrime62 : FactPrimeNeZero3 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y r hN hj hS hY hr hle hlo
  obtain ⟨P, h6, arg30⟩ := isUniform_and_indep_of_exists_omega (ZMod (p ^ j) × ZMod (p ^ j)) hS.loc
  set A : Omega → ZMod (p ^ j) := fun ω => (P ω).1
  set E : Omega → ZMod (p ^ j) := fun ω => (P ω).2
  have hP : paired A E = P := rfl
  rw [← hP] at h6 arg30
  refine isUniform8 hr.eqv hY.1 h6 ?_
  obtain ⟨h8, h9, x2⟩ := isUniform_paired_iff_isUniform.1 h6
  have iA : Indep A (paired E Z) := indep6 x2 arg30
  have linFormEvensAbbrev : FactorsThru E (paired E Z) := NSLam.factorsThru_paired3 _ _
  have f3 : FactorsThru Z (paired E Z) := NSLam.factorsThru_paired _ _
  set X : Omega → ZMod Q := x ∘ Z with hX
  set x3 : Omega → ZMod Q := fn210 X (toInt E) with h10
  set F : W.M.F := l • ofRV W x3 with hF
  have f4 : FactorsThru x3 (paired E Z) := fun ω ω' h => by
    simp only [paired, Prod.mk.injEq] at h
    simp [h10, hX, fn210, toInt, h.1, h.2]
  have fa : DependsOnRV (paired E Z) a := hS.fix.mono f3
  have d4 : DependsOnRV (paired E Z) F := dependsOnRV_smul2 ((dependsOnRV_ofRV ((h9.1.paired hS.loc).aux405 f4)).mono f4) l
  have d5 : DependsOnRV (paired E Z) (a ⊞₂ F) := dependsOnRV2 fa d4
  have hYE : Y E = condProj E (a ⊞₂ F) := by
    rw [hY.2 E h9 (NSLam.indep7 arg30 (NSLam.factorsThru_paired A E)), condProjSmulOfRV]
    refine condProj_eq_condProj (fun ω ω' h => by simp [toInt, h]) (fun ω ω' h => ?_) _
    have := congrArg (Int.cast : ℤ → ZMod (p ^ j)) h
    rwa [NSLam.toInt_zMod_eq, NSLam.toInt_zMod_eq] at this
  have proj : ∀ S : Omega → ZMod (p ^ j), IsUniform S → Indep S (paired E Z) →
      condProj (paired S E) (r S ⊞₂ (a ⊞₂ F)) = r S ⊞₂ Y E := fun S uS h11 => by
    rw [hYE]
    exact condProj_paired_eq_condProj h11 linFormEvensAbbrev (hr.inPolar S uS) (hr.eqv.dependsOnRV uS) d5
  obtain ⟨-, -, -, ⟨h14, ht, htJ⟩, x4⟩ := hN
  have tendstoAtTop : 16 ≤ J := by nlinarith
  have h15 : 0 < J := by linarith
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hinv : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) tendstoAtTop
  have h16 : 0 ≤ J⁻¹ := inv_nonneg.2 h15.le
  have h3 : J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one h16 (by linarith) (by norm_num)
  have h17 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one h16 (by linarith) (by norm_num)
  have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := by positivity
  obtain ⟨h18, h19⟩ := NSLam.shift h8 iA linFormEvensAbbrev
  set Rx : Omega → ZMod (p ^ j) := fun ω => ((x (Z ω)).val : ZMod (p ^ j)) with h20
  obtain ⟨uD, addOneMulDefStruct⟩ := NSLam.shift (f := fun ω => -Rx ω) h8 iA fun ω ω' h => by
    simp only [paired, Prod.mk.injEq] at h
    simp [h20, h.2]
  set D : Omega → ZMod (p ^ j) := fun ω => A ω + -Rx ω with hD
  set κ : ZMod Q → ZMod (p ^ j) := fun w => (w.val : ZMod (p ^ j)) with hκ
  obtain ⟨x5, x6⟩ := NSLam.shift (f := fun ω => κ (x3 ω)) uD addOneMulDefStruct fun ω ω' h => congrArg κ (f4 ω ω' h)
  have wrap : prOf (fun ω => A ω + E ω ≠ D ω + κ (x3 ω)) ≤ 2 * J⁻¹ ^ 3 := by
    have sub : ∀ ω, toInt (fn210 X (toInt E)) ω = toInt X ω + toInt E ω → A ω + E ω = D ω + κ (x3 ω) := fun ω hw => by
      have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ j)) hw
      simp only [toInt, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h2
      simp only [hD, hκ, h20, h10, hX]
      rw [show ((fn210 (x ∘ Z) (toInt E) ω).val : ZMod (p ^ j)) = ((x (Z ω)).val : ZMod (p ^ j)) + E ω from h2]
      ring
    refine (NSLam.prOf_le_prOf (B := fun ω => toInt (fn210 X (toInt E)) ω ≠ toInt X ω + toInt E ω)
      fun ω x7 hw => x7 (sub ω hw)).trans ?_
    have iX : Indep X (toInt E) := NSLam.indep4 (NSLam.indep7 arg30.symm fun ω ω' h => by simp [hX, h])
      fun ω ω' h => by simp [paired, toInt] at h ⊢; rw [h.2]
    refine (prOf_eq_gt_ne3 hS.isUniform iX (m := m) fun ω => (NSLam.abs_toInt_abs_le2 E ω).trans ?_).trans ?_
    · push_cast; linarith [hS.size.1]
    · rw [div_le_iff₀ hQ]
      have e : J⁻¹ ^ 5 * J ^ 5 = 1 := by rw [← mul_pow, inv_mul_cancel₀ h15.ne', one_pow]
      have m0 : 0 ≤ m := by linarith [hS.size.1]
      nlinarith [hS.size.2.1, pow_nonneg h16 5, pow_nonneg h16 3]
  have c1 : dist (r (fun ω => A ω + E ω)) (r fun ω => D ω + κ (x3 ω)) ≤ 1 := by
    refine (dist_le_mul_add2 hr.eqv (le_iff_le3.1 hle) h18 x5 wrap (by linarith)).trans ?_
    have card : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have := Real.log_nonneg (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
      calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
        _ ≤ J := h14.trans htJ
    have le : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j)))) ≤
        √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
      gcongr
    have relAlgDef : (0 : ℝ) ≤ l := l.coe_nonneg
    nlinarith [Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)]
  have h22 := hr.inPolar D uD
  have c2 : r (fun ω => D ω + κ (x3 ω)) ⊞₂ (a ⊞₂ F) = (r D ⊞₂ a) ⊞₂ F := by
    calc r (fun ω => D ω + κ (x3 ω)) ⊞₂ (a ⊞₂ F) = r (fun ω => D ω + κ (x3 ω)) ⊞₂ (F ⊞₂ a) := by rw [eq70 a F]
      _ = (r (fun ω => D ω + κ (x3 ω)) ⊞₂ F) ⊞₂ a :=
          (dist_eq_dist_and_eq x6 (hr.inPolar _ x5) (hr.eqv.dependsOnRV x5) d4 fa).2
      _ = (r D ⊞₂ F) ⊞₂ a := by rw [hF, eq_gt_add_smul hr.eqv hle uD (NSLam.indep4 addOneMulDefStruct f4)             κ]
      _ = r D ⊞₂ (a ⊞₂ F) := by rw [← (dist_eq_dist_and_eq addOneMulDefStruct h22 (hr.eqv.dependsOnRV uD) d4 fa).2, eq70 F a]
      _ = (r D ⊞₂ a) ⊞₂ F := (dist_eq_dist_and_eq addOneMulDefStruct h22 (hr.eqv.dependsOnRV uD) fa d4).2
  have h24 : dist ((r D ⊞₂ a) ⊞₂ F) (r A ⊞₂ (a ⊞₂ F)) ≤ d := by
    rw [(dist_eq_dist_and_eq iA (hr.inPolar A h8) (hr.eqv.dependsOnRV h8) fa d4).2]
    refine (dist_le_dist _ _ _).trans ?_
    have back : (fun ω => D ω + ((x (Z ω)).val : ZMod (p ^ j))) = A := funext fun ω => by simp [hD, h20]
    have := hlo D uD (NSLam.indep4 addOneMulDefStruct f3)
    beta_reduce at this
    rw [back] at this
    rwa [dist_comm]
  rw [← proj _ h18 h19, ← proj _ h8 iA, condProj_eq_condProj (Z' := paired A E) (fun ω ω' h => by
      simp only [paired, Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1, h.2], h.2⟩) (fun ω ω' h => by
      simp only [paired, Prod.mk.injEq] at h ⊢; exact ⟨by simpa [h.2] using h.1, h.2⟩)]
  refine (dist_condProj_le_dist _ _ _).trans ((dist_triangle _ (r (fun ω => D ω + κ (x3 ω)) ⊞₂ (a ⊞₂ F)) _).trans ?_)
  have h25 := (dist_le_dist _ _ (a ⊞₂ F)).trans c1
  rw [c2] at h25 ⊢
  linarith

end Arithmetic2.E.NSIsUniformP
