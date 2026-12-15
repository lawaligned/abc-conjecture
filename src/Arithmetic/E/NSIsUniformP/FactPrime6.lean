import Arithmetic.E.NSIsUniformP.EqCastSuccAdd
import Arithmetic.CoreLib.ModP.DependsOnRVSmul

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid MetricCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense]

private theorem nrm_ofRV_le {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : LeSumAdd p n l θ R t J) (hj : j ≤ n)
    {E : Omega → ZMod (p ^ j)} (hE : IsUniform E) : nrm (ofRV W E) ≤ t := by
  refine (nrm_le_sqrt_log eqvIs_ofRV_omega_imp ofRV_omega_imp_ofRV hE).trans ?_
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have ht : (0 : ℝ) ≤ t := by linarith [hN.entropy.2.1]
  rw [ZMod.card, Nat.cast_pow, Real.log_pow, ← Real.sqrt_sq ht]
  refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hp).trans hN.entropy.1)

private theorem mul_dist_ofRV_le {n j Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : LeSumAdd p n l θ R t J)
    (hj : j ≤ n) (hQ : Real.log Q ≤ J) {U U' : Omega → ZMod (p ^ j) × ZMod Q} (hU : IsUniform U) (hU' : IsUniform U')
    (hpr : prOf (fun ω => U ω ≠ U' ω) ≤ J⁻¹ ^ 3) : l * dist (ofRV W U) (ofRV W U') ≤ 1 := by
  obtain ⟨x3, h4, htJ⟩ := hN.entropy
  have tendstoAtTop : 16 ≤ J := by nlinarith
  have h9 : 0 < J := by linarith
  have h10 : 0 ≤ J⁻¹ ^ 3 := by positivity
  have hτ : J⁻¹ ^ 3 ≤ 1 / 16 := by
    have : J⁻¹ ≤ 1 / 16 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) tendstoAtTop
    calc J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one (by positivity) (this.trans (by norm_num)) (by norm_num)
      _ ≤ 1 / 16 := this
  have imp2 := dist_le_mul_add2 (x := ofRV W) eqv_ofRV_omega_imp (NSLam.isUniform_zero_eq_gt_one_ge_zero ofRV_omega_imp_ofRV) hU hU' hpr (by linarith)
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (by exact_mod_cast pow_ne_zero j (NeZero.ne p)) (by
      exact_mod_cast NeZero.ne Q), Nat.cast_pow, Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by exact_mod_cast hj) hp]
  have entropy : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h10, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have root : √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left card h10])
  have field119 := hN.field119
  have hl : (0 : ℝ) ≤ l := l.coe_nonneg
  have hs := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  calc (l : ℝ) * dist (ofRV W U) (ofRV W U') ≤ l * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
        refine mul_le_mul_of_nonneg_left (imp2.trans ?_) hl
        simp only [NNReal.coe_one, mul_zero, zero_add, mul_one]
        linarith
    _ ≤ 1 := by nlinarith

private theorem elimEqGtInlElim {j : ℕ} {Δ Γ : Type} {q : OmegaImpZMod W j} (hq : EqvIsUniformImp q) (l : ℝ≥0) {A B : Omega → ZMod (p ^ j)}
    {K : Omega → Δ} {V : Omega → Γ} (hAB : IsUniform (paired A B)) (hK : Indep (paired A B) K) (hV : FactorsThru V K) {a : W.M.F}
    (ha : DependsOnRV K a) : (q B ⊞₂ l • ofRV W (fun ω => A ω + B ω)) ⊞₂ (a ⊞₂ l • ofRV W V) =
      (q B ⊞₂ a) ⊞₂ l • ofRV W (paired (fun ω => A ω + B ω) V) := by
  obtain ⟨h6, h8, x2⟩ := isUniform_paired_iff_isUniform.1 hAB
  obtain ⟨uS, x3⟩ := NSLam.shift h6 x2 (NSLam.factorsThru3 B)
  have hK' : Indep (paired (fun ω => A ω + B ω) B) K := hK.mono (by tac4) (NSLam.factorsThru3 K)
  have l2 : Loc V := hK.2.1.aux405 hV
  rw [eq70 (q B) (l • ofRV W _), eq70 a (l • ofRV W V),
    eq504 x3 hK' ((inPolar_ofRV3 uS.1).smul l) (dependsOnRV_smul2 (dependsOnRV_ofRV uS.1) l) (hq.inPolar B h8) (hq.eqv.dependsOnRV h8)
      (dependsOnRV_smul2 ((dependsOnRV_ofRV l2).mono hV) l) ha, ← smul_eq_smul, ← (ofRV_paired_eq_ofRV (hK'.mono (NSLam.factorsThru_paired3 _ _) hV)).1]

theorem factPrime91 : FactPrimeNeZero5 := by
  intro p _ _ W _ n j Q _ Δ l θ R ρ t J m d ν Z x a Y q hN hj hS hY hq hρ x3 hm hH hν
  have eqGt5 : Loc Z := hS.loc
  obtain ⟨E, h9, x4⟩ := isUniform_and_indep_of_exists_omega (ZMod (p ^ j)) eqGt5
  obtain ⟨U, h10, iU⟩ := isUniform_and_indep_of_exists_omega (ZMod (p ^ j) × ZMod (p ^ j)) (h9.1.paired eqGt5)
  obtain ⟨A, B, rfl⟩ : ∃ A B : Omega → ZMod (p ^ j), U = paired A B := ⟨fun ω => (U ω).1, fun ω => (U ω).2, rfl⟩
  obtain ⟨h6, h8, x2⟩ := isUniform_paired_iff_isUniform.1 h10
  obtain ⟨h11, h14⟩ := NSLam.shift h6 x2 (NSLam.factorsThru3 B)
  obtain ⟨h15, x5⟩ := iU.eq520 x4
  have i1 : Indep (paired A B) Z := iU.mono (NSLam.factorsThru3 _) (NSLam.factorsThru_paired E Z)
  obtain ⟨x6, x7⟩ := NSLam.shift (f := A) h9 x5 (by tac4)
  have h16 : Indep (paired A B) (paired Z fun ω => E ω + A ω) :=
    (x7.eq520 i1).2.mono (NSLam.factorsThru3 _) (by tac4)
  have i2 : Indep (paired A B) (paired Z E) := iU.mono (NSLam.factorsThru3 _) (by tac4)
  have h17 : Indep (fun ω => E ω + A ω) Z := x7.mono (NSLam.factorsThru3 _) (NSLam.factorsThru_paired _ _)
  have i3 : IsUniform (paired E A) :=
    isUniform_paired_iff_isUniform.2 ⟨h9, h6, (iU.mono (NSLam.factorsThru_paired3 A B) (NSLam.factorsThru_paired3 E Z)).symm⟩
  have h18 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : (0 : ℝ) ≤ t := by linarith [hN.entropy.2.1]
  set x8 := q B ⊞₂ l • ofRV W (fun ω => A ω + B ω)
  have fx : DependsOnRV (paired A B) x8 :=
    dependsOnRV2 ((hq.eqv.dependsOnRV h8).mono (NSLam.factorsThru_paired _ _)) (dependsOnRV_smul2 ((dependsOnRV_ofRV h11.1).mono (by tac4)) l)
  have i4 : InPolar x8 :=
    (projAbs_eq_projAbs_and h14.symm (hq.inPolar B h8) (hq.eqv.dependsOnRV h8) (dependsOnRV_smul2 (dependsOnRV_ofRV h11.1) l)).2 ((inPolar_ofRV3 h11.1).smul l)
  have hD : nrm x8 ≤ 3 * ρ * l * t := by
    have h₁ := x3 B h8
    have h₂ := nrm_ofRV_le (W := W) hN hj h11
    have hl : (0 : ℝ) ≤ l := l.coe_nonneg
    refine (nrm_le_nrm_add_nrm _ _).trans ?_
    rw [nrm_smul_eq_mul_nrm]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hl, mul_le_mul_of_nonneg_right h18 (mul_nonneg hl ht)]
  have h19 : aux28 W l q A = condProj A x8 := aux_eq_condProj_smul hq.eqv l h10
  have key : ∀ {E' : Omega → ZMod (p ^ j)}, IsUniform E' → Indep E' Z → Indep (paired A B) (paired Z E') →
      dist (condProj (paired A E') (x8 ⊞₂ (a ⊞₂ l • ofRV W (fn210 (x ∘ Z) (toInt E'))))) (aux28 W l q A ⊞₂ Y E') ≤
        √(6 * ρ * l * t * ν) := by
    intro E' u' i' h'
    have f3 : FactorsThru (fn210 (x ∘ Z) (toInt E')) (paired Z E') := by tac4
    have hy : DependsOnRV (paired Z E') (a ⊞₂ l • ofRV W (fn210 (x ∘ Z) (toInt E'))) :=
      dependsOnRV2 (hS.fix.mono (NSLam.factorsThru_paired3 _ _)) (dependsOnRV_smul2 ((dependsOnRV_ofRV ((eqGt5.paired u'.1).aux405 f3)).mono f3) l)
    have ye : Y E' = condProj E' (a ⊞₂ l • ofRV W (fn210 (x ∘ Z) (toInt E'))) := by
      rw [hY.2 E' u' i', condProjSmulOfRV, condProj_eq_condProj (fun ω ω' e => by simp [toInt, e]) (NSLam.factorsThru_toInt2 E')]
    have := NSLam.dist_condProj_paired_condProj h' (NSLam.factorsThru_paired3 A B) (NSLam.factorsThru_paired Z E') fx hy i4 (D := 3 * ρ * l * t) (ν := ν)
      (by rw [← h19]; exact hm.inPolar A h6) hD (by rw [← ye]; exact hν E' u')
    rwa [← h19, ← ye, show 2 * (3 * (ρ : ℝ) * l * t) * ν = 6 * ρ * l * t * ν by ring] at this
  let S : (ZMod (p ^ j) × ZMod (p ^ j)) × ZMod (p ^ j) → ℤ := fun v =>
    ((v.1.1 + v.1.2).val : ℤ) + (v.2.val : ℤ) - ((v.2 + v.1.1).val : ℤ)
  have h20 : ∀ ω, |(S ((paired (paired A B) E) ω) : ℝ)| ≤ m := fun ω => by
    have h₁ := NSLam.toInt_le (fun ω => A ω + B ω) ω
    have h₂ := NSLam.toInt_le E ω
    have h₃ := NSLam.toInt_le (fun ω => E ω + A ω) ω
    have h₄ := NSLam.zero_le_toInt (fun ω => A ω + B ω) ω
    have h₅ := NSLam.zero_le_toInt E ω
    have h₆ := NSLam.zero_le_toInt (fun ω => E ω + A ω) ω
    have e : (S ((paired (paired A B) E) ω) : ℝ) = toInt (fun ω => A ω + B ω) ω + toInt E ω - toInt (fun ω => E ω + A ω) ω := by
      simp [S, paired, toInt]
    have hm' := hS.size.1
    push_cast at h₁ h₂ h₃
    rw [e, abs_le]
    constructor <;> linarith
  have hrs : zModDefOmega (p ^ j) (S ∘ (paired (paired A B) E)) = B := funext fun ω => by
    simp only [zModDefOmega, S, Function.comp_apply]
    push_cast [ZMod.natCast_val, ZMod.cast_id', id]
    ring
  obtain ⟨g, ⟨x9, permuteCoordOfFieldEqCoordOf⟩, Sec26⟩ := hH (paired (paired A B) E) S h15 h20 (by rw [hrs]; exact h8)
  rw [hrs] at Sec26
  have h22 : ∀ {Γ' : Type} {V : Omega → Γ'}, FactorsThru V (paired (paired A B) E) → permute g V = V := fun hV => permute_eq3 x9 hV
  have h24 : permute g A = A := h22 (by tac4)
  have h25 : permute g B = B := h22 (by tac4)
  have addOneMulDefEq : permute g E = E := h22 (by tac4)
  have i5 : Indep (x ∘ Z) (paired (paired A B) E) := h15.symm.mono (fun ω ω' e => by simp [e]) (NSLam.factorsThru3 _)
  obtain ⟨u₁, i₁⟩ := NSLam.isUniform_and_indep (V := toInt fun ω => E ω + A ω) hS.isUniform i5 (by tac4)
  obtain ⟨u₃, i₃⟩ :=
    NSLam.isUniform_and_indep (V := fun ω => S ((paired (paired A B) E) ω) + toInt (fun ω => E ω + A ω) ω) hS.isUniform i5 (by tac4)
  have hC : FactorsThru (fun ω => A ω + B ω) (paired (paired A B) E) := by tac4
  have h26 : IsUniform (paired (fun ω => A ω + B ω) (fn210 (x ∘ Z) (toInt fun ω => E ω + A ω))) :=
    isUniform_paired_iff_isUniform.2 ⟨h11, u₁, (i₁.mono (NSLam.factorsThru3 _) hC).symm⟩
  have h27 : IsUniform (paired (fun ω => A ω + B ω) (fn210 (x ∘ Z) fun ω => S ((paired (paired A B) E) ω) + toInt (fun ω => E ω + A ω) ω)) :=
    isUniform_paired_iff_isUniform.2 ⟨h11, u₃, (i₃.mono (NSLam.factorsThru3 _) hC).symm⟩
  have hg₁ : permute g (paired (fun ω => A ω + B ω) (fn210 (x ∘ Z) (toInt fun ω => E ω + A ω))) =
      paired (fun ω => A ω + B ω) (fn210 (permute g (x ∘ Z)) (toInt fun ω => E ω + A ω)) := by
    show paired (fun ω => permute g A ω + permute g B ω) (fn210 (permute g (x ∘ Z)) (toInt fun ω => permute g E ω + permute g A ω)) = _
    rw [h24, h25, addOneMulDefEq]
  have field35 : (l : ℝ) * dist (ofRV W (permute g (paired (fun ω => A ω + B ω) (fn210 (x ∘ Z) (toInt fun ω => E ω + A ω)))))
      (ofRV W (paired (fun ω => A ω + B ω) (fn210 (x ∘ Z) fun ω => S ((paired (paired A B) E) ω) + toInt (fun ω => E ω + A ω) ω))) ≤ 1 := by
    refine mul_dist_ofRV_le hN hj hS.size.2.2 (h26.permute g) h27 ?_
    rw [hg₁]
    refine (NSLam.prOf_le_prOf fun ω x10 e => x10 (Prod.ext rfl ?_)).trans permuteCoordOfFieldEqCoordOf
    show permute g (x ∘ Z) ω + _ = (x ∘ Z) ω + _
    rw [e]
    simp only [fn210, Function.comp_apply]
    push_cast
    ring
  have hV₃ : ∀ ω, fn210 (x ∘ Z) (fun ω => S ((paired (paired A B) E) ω) + toInt (fun ω => E ω + A ω) ω) ω =
      fn210 (x ∘ Z) (toInt E) ω + (((A ω + B ω).val : ℤ) : ZMod Q) := fun ω => by
    simp only [fn210, S, paired, toInt]
    push_cast
    ring
  have h28 : ofRV W (paired (fun ω => A ω + B ω) (fn210 (x ∘ Z) fun ω => S ((paired (paired A B) E) ω) + toInt (fun ω => E ω + A ω) ω)) =
      ofRV W (paired (fun ω => A ω + B ω) (fn210 (x ∘ Z) (toInt E))) := by
    refine ofRV_eq_ofRV3 (fun ω ω' e => ?_) (fun ω ω' e => ?_)
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₂ : fn210 (x ∘ Z) (toInt E) ω = fn210 (x ∘ Z) (toInt E) ω' := congrArg Prod.snd e
      exact Prod.ext e₁ (by
        show fn210 (x ∘ Z) (fun ω => S (paired (paired A B) E ω) + toInt (fun ω => E ω + A ω) ω) ω =
          fn210 (x ∘ Z) (fun ω => S (paired (paired A B) E ω) + toInt (fun ω => E ω + A ω) ω) ω'
        rw [hV₃, hV₃, e₂, e₁])
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₃ : fn210 (x ∘ Z) (fun ω => S ((paired (paired A B) E) ω) + toInt (fun ω => E ω + A ω) ω) ω =
          fn210 (x ∘ Z) (fun ω => S ((paired (paired A B) E) ω) + toInt (fun ω => E ω + A ω) ω) ω' := congrArg Prod.snd e
      rw [hV₃, hV₃, e₁] at e₃
      exact Prod.ext e₁ (add_right_cancel e₃)
  have mapEqGtZeroOne : g • ((q B ⊞₂ a) ⊞₂ l • ofRV W (paired (fun ω => A ω + B ω) (fn210 (x ∘ Z) (toInt fun ω => E ω + A ω)))) =
      (q B ⊞₂ g • a) ⊞₂ l • ofRV W (permute g (paired (fun ω => A ω + B ω) (fn210 (x ∘ Z) (toInt fun ω => E ω + A ω)))) := by
    rw [smulEqSmul, smulEqSmul, (hq.eqv.dependsOnRV h8) g h25, smul_comm, smul_ofRV_eq_ofRV g h26.1]
  have move : dist (g • ((q B ⊞₂ a) ⊞₂ l • ofRV W (paired (fun ω => A ω + B ω) (fn210 (x ∘ Z) (toInt fun ω => E ω + A ω)))))
      ((q B ⊞₂ a) ⊞₂ l • ofRV W (paired (fun ω => A ω + B ω) (fn210 (x ∘ Z) (toInt E)))) ≤ d + 1 := by
    rw [mapEqGtZeroOne, ← h28]
    refine (dist_dist2 _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [eq70 (q B), eq70 (q B)]
      exact Sec26
    · rw [MetricCone.dist_smul_eq_mul_dist]
      exact field35
  have k₁ := key x6 h17 h16
  have k₂ := key h9 x4 i2
  rw [elimEqGtInlElim hq l h10 h16 (by tac4) (hS.fix.mono (NSLam.factorsThru_paired3 _ _)),
    condProj_eq_condProj (Z' := paired A E) (fun ω ω' e => by
      simp only [paired, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by simp [e.1, e.2]⟩) (fun ω ω' e => by
      simp only [paired, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (by rw [← e.1] at e; exact e.2)⟩)] at k₁
  rw [elimEqGtInlElim hq l h10 i2 (by tac4) (hS.fix.mono (NSLam.factorsThru_paired3 _ _))] at k₂
  have h29 := dependsOnRV_condProj (paired A E)
    ((q B ⊞₂ a) ⊞₂ l • ofRV W (paired (fun ω => A ω + B ω) (fn210 (x ∘ Z) (toInt fun ω => E ω + A ω)))) g (h22 (by tac4))
  rw [smul_condProj_eq_condProj, h22 (by tac4)] at h29
  have mid := (dist_condProj_le_dist (paired A E) _ _).trans move
  rw [h29] at mid
  refine isUniform8 hY.1 (eqv_aux3 hq.eqv l) i3 ?_
  rw [eq70 (Y _), eq70 (Y E)]
  rw [dist_comm] at k₁
  linarith [dist_triangle4 (aux28 W l q A ⊞₂ Y fun ω => E ω + A ω)
    (condProj (paired A E) ((q B ⊞₂ a) ⊞₂ l • ofRV W (paired (fun ω => A ω + B ω) (fn210 (x ∘ Z) (toInt fun ω => E ω + A ω)))))
    (condProj (paired A E) ((q B ⊞₂ a) ⊞₂ l • ofRV W (paired (fun ω => A ω + B ω) (fn210 (x ∘ Z) (toInt E)))))
    (aux28 W l q A ⊞₂ Y E)]

end Arithmetic2.E.NSIsUniformP
