module

public import Arithmetic.CoreLib.ModP.BigSumUnivEq
import Arithmetic.CoreLib.ModP.NrmEqGtPowLe
import Arithmetic.CoreLib.ModP.InnerSmulOfRVEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p}

variable [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
theorem bigSum_eq_gt_mulSum {n : ℕ} {E : σ → Omega → ZMod (p ^ n)} (hE : IsUniform fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ n))) (hg : IsUnit g) : bigSumUnivEq W n (fun α => mulSum (g α) E) = bigSumUnivEq W n E ∧
      bigSumUnivEq W n E = bigSum (Finset.range n) fun i => ofRV W fun ω α => truncMod p i (E α ω) :=
  ⟨(leTrunc_eq_gt_mulSum E hg).fn28 hE, bigSum_eq_bigSum_range hE⟩
theorem pred_bigSum2 {n : ℕ} {E : σ → Omega → ZMod (p ^ n)} (hE : IsUniform fun ω α => E α ω) {B : Struct4}
    (hB : B.Is fun ω α => E α ω) : ∃ x2, RFiltration.Opposite (bigSumUnivEq W n E) x2 ∧ (InPolar (bigSumUnivEq W n E) ∧ B.Supported (bigSumUnivEq W n E)) ∧
      (InPolar x2 ∧ B.Supported x2) ∧ (∀ y, B.Pred49 W y → RFiltration.Pred64 (bigSumUnivEq W n E) x2 y) ∧
      ∀ i < n, ∀ y, DependsOnRV (fun ω α => pDigit p i (E α ω)) y → RFiltration.Pred64 (bigSumUnivEq W n E) x2 y :=
  pred_bigSum_of_exists_opposite hE hB
theorem fn282 {n : ℕ} {E : σ → Omega → ZMod (p ^ (n + 1))} (hE : IsUniform fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (γ : σ → ℕ → ℝ → ℝ≥0) (hγ : ∀ α i, AdmissibleWt p (γ α i))
    (x : σ → W.M.F) (hx : ∀ α, DependsOnRV (mulSum (g α) E) (x α))
    (h : ∀ α, Eq7 (bigSumRangeEq2 W (n + 1) (mulSum (g α) E)) (x α) (fn244 D (n + 1) (γ α) (mulSum (g α) E))) (hp : 3 ≤ p) :
    Eq7 (bigSumUnivEq W (n + 1) E) (bigSum Finset.univ x) (bigSum Finset.univ fun α =>
      bigSum (Finset.range (n + 1)) fun i => D.field118 (γ α i) (eqGtPDigit i (g α) E)) := by
  have e : ∀ α, (bigSum (Finset.range (n + 1)) fun i => D.field118 (γ α i) (eqGtPDigit i (g α) E)) =
      fn244 D (n + 1) (γ α) (ofBijectiveSymmFin (g α) E) :=
    fun α => bigSum_eq_bigSum4 fun i hi => by rw [pDigit_comp_ofBijective_eq _ _ (Finset.mem_range.1 hi)]
  simpa only [e] using bigSum_add_one_bigSum_univ_bigSum_univ hE hg hγ hx h hp
theorem bigSum_iff_bigSum_comp {n : ℕ} {E : σ → Omega → ZMod (p ^ n)} (hE : IsUniform fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : DependsOnRV (fun ω β => E (i β) ω) x) (hy : DependsOnRV (fun ω β => E (i β) ω) y) :
    Eq7 (bigSumUnivEq W n E) x y ↔ Eq7 (bigSumUnivEq W n (E ∘ i)) x y := by
  rw [Eq7, Eq7, iInf_bigSum_eq_iInf hE i hx hy]
theorem nrm_eqGt_pow_le_mul_card_mul (h : Struct39 p η l) {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : AdmissibleWt p γ) {q y : OmegaImpZMod W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (h8 : ∀ L, IsUniform L → Eq7 (bigSumRangeEq2 W (j + 1) L) (q L) (fn179 D η l j ϱ γ L))
    (ny : ∀ L, IsUniform L → Eq7 (bigSumRangeEq2 W (j + 1) L) (y L) (fn179 D η l j ϱ 0 L)) {E₁ E₂ : Omega → ZMod (p ^ (j + 1))}
    (hE : IsUniform (paired E₁ E₂)) (C : Finset (OnePoint (ZMod p))) (s) :
    nrm (eqGtEq5 p C (fn225 q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * logRatio η) + ∫ μ, (nrm_eqGt_eq_gt_of_exists C).choose μ (γ μ) ∂restrictIcoOne p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * logRatio η) + ∫ μ, (nrm_eqGt_eq_gt_of_exists C).choose μ (γ μ) ∂restrictIcoOne p ≤
        nrm (eqGtEq5 p C (fn225 q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      Eq7 (bigSumUnivEq W (j + 1) ![E₁, E₂]) (eqGtEq5 p C (fn225 q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • addOneAdd D η l j E₁ E₂ ⊞₂ eqGtEqGtMulOne D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, InPolar (eqGtEq5 p C (fn225 q y E₁ E₂) s ⊞₂ t • bigSumUnivEq W (j + 1) ![E₁, E₂])) :=
  nrm_eqGt_pow_le hE h hγ hq hy h8 ny C s
theorem And3.aux_eq_gt_smul (h : Struct39 p η l) {j : ℕ} {G : OmegaImpZMod W j} (hG : And3 D η l j G) {c ϱ : ℝ≥0} (h6 : c ≤ ϱ)
    {E : Omega → ZMod (p ^ j)} (hE : IsUniform E) : aux28 W c (fun E => ϱ • G E) E = c • G E := by
  obtain ⟨E', h₂, ind⟩ := isUniform_and_indep_of_exists_omega (ZMod (p ^ j)) hE.1
  have i1 : IsUniform (paired E E') := isUniform_paired_iff_isUniform.2 ⟨hE, h₂, ind.symm⟩
  obtain ⟨hL, h8⟩ := ind.symm.eq_gt hE fun a => Equiv.addRight a
  change IsUniform fun ω => E ω + E' ω at hL
  change Indep (fun ω => E ω + E' ω) E' at h8
  have eqv : Eqv fun E => ϱ • G E := fun g E hE => by rw [smul_comm, hG.eqvIsEqvIsEqvIs.eqv g E hE]
  have fix := fun L hL => hG.eqvIsEqvIsEqvIs.eqv.dependsOnRV (E := L) hL
  rw [aux_eq_condProj_smul eqv c i1]
  obtain ⟨mem, sq, -, -, close⟩ := proj_mem_and_inner_ (zeroZero_abs_dependsOnRV_and E).1 (zeroZero_abs_dependsOnRV_and E).2 (ϱ • G E' ⊞₂ c • ofRV W fun ω => E ω + E' ω)
  have upper : nrm (condProj E (ϱ • G E' ⊞₂ c • ofRV W fun ω => E ω + E' ω)) ^ 2 ≤
      nrm (c • G E) * nrm (condProj E (ϱ • G E' ⊞₂ c • ofRV W fun ω => E ω + E' ω)) := by
    refine sq.symm.trans_le ?_
    cases j with
    | succ n =>
      have := hG.inner__smul_ofRV_eq i1 h h6 mem
      rwa [eq70 (c • _)] at this
    | zero =>
      have zero : ∀ L, IsUniform L → G L = 0 := fun L hL => nrm_eq_zero_iff.1 (by simpa using hG.nrm_pow_eq h hL)
      have zero' : ofRV W (fun ω => E ω + E' ω) = 0 := by rw [← eq_gt_one_eq_ofRV (D := D) hL]; exact bigSum_empty_eq_zero _
      rw [zero E' h₂, zero E hE, zero', MetricCone.smul_zero_eq_zero, MetricCone.smul_zero_eq_zero, zero_eq, inner__zero_eq_zero4, nrm_zero_eq_zero, zero_mul]
  have lower : nrm (c • G E) ^ 2 ≤ inner_ (ϱ • G E' ⊞₂ c • ofRV W fun ω => E ω + E' ω) (c • G E) := by
    have e3 : EqvIsUniformImp (eqGtOneSubWindowInd D η l j) := eqvIs4 fun _ => (AdmissibleWt.const 1).aux36 (admissibleWt_windowInd (p := p) η l).1
    have h9 := (zeroZero_abs_dependsOnRV_and _).1.smul c _ (e3.eqv.dependsOnRV hL)
    have flat : c • G (fun ω => E ω + E' ω) ⊞₂ ϱ • G E' = c • G E ⊞₂ ϱ • G E' := by
      rw [← add_tsub_cancel_of_le h6, ← smul_eq_add_smul6, ← smul_eq_add_smul6, ← smul_eq_smul, ← smul_eq_smul, hG.flat E E' i1]
    rw [← (hG.aux169 h hL).1, smul_eq_smul, (dist_eq_dist_and_eq h8.symm ((hG.eqvIsEqvIsEqvIs.inPolar _ h₂).smul ϱ)
      ((zeroZero_abs_dependsOnRV_and _).1.smul ϱ _ (fix _ h₂)) ((zeroZero_abs_dependsOnRV_and _).1.smul c _ (fix _ hL)) h9).2, eq70 (ϱ • _), flat, inner__eq_inner_]
    have pos : ∀ u, ExistsDependsOnRVCoordsOn u → 0 ≤ inner_ (c • G E) u := fun u hu => by
      rw [inner__smul_eq_mul_inner_]
      exact mul_nonneg c.2 (zero_le_inner_9 hG.eqvIsEqvIsEqvIs hG.flat hE hu)
    have e₁ := inner__add_inner__inner_ (c • G E) (c • G E ⊞₂ ϱ • G E') (c • eqGtOneSubWindowInd D η l j fun ω => E ω + E' ω)
    have e₂ := inner__add_inner__inner_ (c • G E) (c • G E) (ϱ • G E')
    rw [inner__eq_nrm_pow2] at e₂
    linarith [pos _ (h9.existsDepends hL.1), pos _ (((zeroZero_abs_dependsOnRV_and _).1.smul ϱ _ (fix _ h₂)).existsDepends h₂.1)]
  have := close _ ((zeroZero_abs_dependsOnRV_and E).1.smul c _ (fix E hE))
  rw [condProj] at upper ⊢
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  nlinarith [sq_nonneg (nrm (c • G E) - nrm (proj {y | DependsOnRV E y} (ϱ • G E' ⊞₂ c • ofRV W fun ω => E ω + E' ω)))]
theorem And3.condProj_smul_ofRV_eq_gt_add_smul (h : Struct39 p η l) {j : ℕ} {G : OmegaImpZMod W j} (hG : And3 D η l j G) {c ϱ : ℝ≥0} (h6 : c ≤ ϱ)
    {E : Omega → ZMod (p ^ (j + 1))} {E' : Omega → ZMod (p ^ j)} (hE : IsUniform (paired E E')) :
    condProj E (c • ofRV W (fun ω => E ω + up p j (E' ω)) ⊞₂ ϱ • G E') = c • ofRVPDigitZero G E := by
  obtain ⟨h₁, h₂, h₁₂⟩ := isUniform_paired_iff_isUniform.1 hE
  have split : IsUniform (paired (pDigit p 0 ∘ E) (divZModPow p j ∘ E)) :=
    h₁.comp (cardDiv (Equiv.ofBijective _ (bijective_zMod_pow_add_one_eq_gt j)))
  obtain ⟨u₀, u₁, ind⟩ := isUniform_paired_iff_isUniform.1 split
  have back : FactorsThru E (paired (pDigit p 0 ∘ E) (divZModPow p j ∘ E)) := fun _ _ e => (bijective_zMod_pow_add_one_eq_gt j).1 e
  have f3 : FactorsThru (paired (pDigit p 0 ∘ E) (divZModPow p j ∘ E)) E := fun _ _ e => by simp [e]
  have i1 : Indep (pDigit p 0 ∘ E) (paired E' (divZModPow p j ∘ E)) :=
    ((h₁₂.symm.mono (fun _ _ e => e) f3).eq520 ind).2
  have i2 : Indep (divZModPow p j ∘ E) E' := h₁₂.mono (fun _ _ => congrArg _) fun _ _ e => e
  have hL := (i2.eq_gt u₁ fun a => Equiv.addRight a).1
  change IsUniform fun ω => (divZModPow p j ∘ E) ω + E' ω at hL
  have low : FactorsThru (fun ω => (divZModPow p j ∘ E) ω + E' ω) (paired E' (divZModPow p j ∘ E)) := fun _ _ e =>
    congrArg (fun a => a.2 + a.1) e
  have h8 : ofRV W (fun ω => E ω + up p j (E' ω)) = ofRV W (pDigit p 0 ∘ E) ⊞₂ ofRV W fun ω => (divZModPow p j ∘ E) ω + E' ω := by
    rw [← (ofRV_paired_eq_ofRV (i1.mono (fun _ _ e => e) low)).1]
    refine ofRV_eq_ofRV3 (fun ω ω' e => (bijective_zMod_pow_add_one_eq_gt j).1 ?_) fun ω ω' e => ?_
    · simp only [divZ_add_eq_divZ]
      exact e
    · have := congrArg (fun a => (pDigit p 0 a, divZModPow p j a)) e
      simp only [divZ_add_eq_divZ] at this
      exact this
  have n₀ := (inPolar_ofRV3 (W := W) u₀.1).smul c
  have f₀ := (zeroZero_abs_dependsOnRV_and _).1.smul c _ (dependsOnRV_ofRV (W := W) u₀.1)
  have fL := (zeroZero_abs_dependsOnRV_and _).1.smul c _ ((dependsOnRV_ofRV (W := W) hL.1).mono low)
  have x2 := (zeroZero_abs_dependsOnRV_and (paired E' (divZModPow p j ∘ E))).1.smul ϱ _ ((hG.eqvIsEqvIsEqvIs.eqv.dependsOnRV h₂).mono fun _ _ => congrArg Prod.fst)
  have eqv : Eqv fun E => ϱ • G E := fun g E hE => by rw [smul_comm, hG.eqvIsEqvIsEqvIs.eqv g E hE]
  rw [h8, smul_eq_smul, ← (dist_eq_dist_and_eq i1 n₀ f₀ fL x2).2, condProj_eq_condProj back f3,
    condProj_paired_eq_condProj i1 (fun _ _ => congrArg Prod.snd) n₀ f₀ ((zeroZero_abs_dependsOnRV_and _).1.box _ fL _ x2), eq70 _ (ϱ • _),
    ← aux_eq_condProj_smul eqv c (isUniform_paired_iff_isUniform.2 ⟨u₁, h₂, i2⟩), hG.aux_eq_gt_smul h h6 u₁, ofRVPDigitZero, smul_eq_smul]

end CoreLib.ModP
