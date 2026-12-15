module

public import Arithmetic.CoreLib.ModP.StructMulLamMulOfExistsDependsOnRV

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSIsValid
open MetricCone NSLam

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {Γ Δ : Type} {n : ℕ}

omit [NeZero p] in
theorem dist_le_sqrt_mul [Fintype Γ] [AddCommGroup Γ] {x : (Omega → Γ) → W.M.F} (hx : EqvIsUniformImp x) {ϱ : ℝ≥0}
    (h : Le x fun E => ϱ • ofRV W E) {E : Omega → Γ} (hE : IsUniform E) {y : W.M.F} (hy : DependsOnRV E y) {β γ Q : ℝ}
    (low : IsUniformImpIndep β x E id y) (high : IsUniformPairedImp β (existsRenPermute E y) x) (hγ : nrm (projAbsRenSmul y) + β ≤ γ) (hQ : nrm (x E) ≤ Q) :
    dist y (x E) ≤ √(γ * (4 * Q + γ)) := by
  obtain ⟨eqv, base⟩ := eqv_existsRen_and_existsRen hE hy
  have zeroAddLePow : nrm (x E) ^ 2 - β * nrm (x E) ≤ inner_ (x E) y := nrm_comp_pow_sub hx h hE.1 (f := id) hE hy low
  have oneLe := nrm_le_nrm_add eqv hx high hE
  rw [base] at oneLe
  obtain ⟨E', x2, i'⟩ := isUniform_and_indep_of_exists_omega Γ hE.1
  have h9 : 0 ≤ β := dist_nonneg.trans (low E' x2 i')
  have p0 := zero_le_nrm (projAbsRenSmul y)
  have x0 := zero_le_nrm (x E)
  have sq : nrm y ^ 2 ≤ (nrm (x E) + γ) ^ 2 := pow_le_pow_left₀ (zero_le_nrm y) (by linarith) 2
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_pow_eq_pow_add, inner__eq_inner_]
  nlinarith [mul_le_mul_of_nonneg_left hQ (by linarith : 0 ≤ γ), mul_le_mul_of_nonneg_right (by linarith : β ≤ γ) x0]

section Struct36
variable {lam η τ κ ℓ δ π : ℝ} {T : TowerConstants2 W n lam η} (ok : IsValid (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
  {yh : (Omega → ZMod (p ^ n)) → W.M.F} (mid : EqvEqGt T j δ yh) {E₁ E₂ : Omega → ZMod (p ^ n)} (hE : IsUniform (paired E₁ E₂))
  {h6 : W.M.F} (h8 : h6 = fn295 (mulSubDiv η lam) fun v => yh (addMul E₁ E₂ (zeroDefGe v)) ⊞₂ lam.toNNReal • T.G j E₂)
  (hπ : nrm (projAbsRenSmul h6) ≤ π)
include mid hE
omit [W.IsDense] in
theorem dependsOnRV_paired_addMul (v : ℤ) : DependsOnRV (paired E₁ E₂) (yh (addMul E₁ E₂ v)) :=
  (mid.eqv.dependsOnRV (isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hE v)).1).mono (factorsThru_addMul (factorsThru_paired3 _ _) (factorsThru_paired _ _) v)
include ok hp hj h8 hπ
theorem isUniform_mul_add_mul2 (hτ : 0 ≤ τ) :
    IsUniformImpIndep (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) (addMul E₁ E₂ 6) id (condProj (addMul E₁ E₂ 6) h6) :=
  isUniform_mul_add_mul ok hp hj (.inr rfl) hE.1 (isUniform_paired_iff_isUniform.1 hE).2.1 (factorsThru_paired _ _) (factorsThru_paired3 _ _)
    (fun v => dependsOnRV_paired_addMul mid hE (zeroDefGe v)) (fun _ _ hL iL => mid.low _ _ (isUniform_paired3 hL (isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hE _)).1
      (indep4 iL (factorsThru_addMul (factorsThru_paired3 _ _) (factorsThru_paired _ _) _)))) h8 hπ
    (factorsThru_addMul (factorsThru_paired3 _ _) (factorsThru_paired _ _) 6) ((prOf_eq_zero4 fun _ h => h rfl).trans_le hτ)
theorem isUniform_mul_add_mul_sqrt_mul_lam :
    IsUniformPairedImp (3 * δ + 2 * √(20 * lam * ℓ * π)) (existsRenPermute (addMul E₁ E₂ 6) (condProj (addMul E₁ E₂ 6) h6)) (T.q j) := by
  have hG := T.eqvIs3 j hj.le
  have hq := T.ltEqvIs j hj
  obtain ⟨A, hA, hi⟩ := isUniform_and_indep_of_exists_omega (ZMod (p ^ n) × ZMod (p ^ n)) hE.1
  set A₁ : Omega → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : Omega → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : IsUniform (paired A₁ A₂) := hA
  replace hi : Indep (paired A₁ A₂) (paired E₁ E₂) := hi
  obtain ⟨σ, σ₁, σ₂, σA⟩ := permute_eq_gt_add_and_permute_eq hE hi.symm (factorsThru_paired3 A₁ A₂) (factorsThru_paired A₁ A₂)
  have h9 := (isUniform_paired_iff_isUniform.1 hA).2.1
  have x2 := (isUniform_paired_iff_isUniform.1 hE).2.1
  have fL : ∀ s, FactorsThru (addMul A₁ A₂ s) (paired A₁ A₂) := factorsThru_addMul (factorsThru_paired3 _ _) (factorsThru_paired _ _)
  have fL' : ∀ s, FactorsThru (addMul E₁ E₂ s) (paired E₁ E₂) := factorsThru_addMul (factorsThru_paired3 _ _) (factorsThru_paired _ _)
  have h10 : ∀ s, IsUniform (addMul A₁ A₂ s) := fun s => (isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hA s)).1
  have h11 : ∀ s, IsUniform (addMul E₁ E₂ s) := fun s => (isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hE s)).1
  have h14 : ∀ s, IsUniform (paired (addMul E₁ E₂ s) (addMul A₁ A₂ s)) := fun s =>
    isUniform_paired3 (h11 s) (h10 s) (hi.symm.mono (fL' s) (fL s))
  have h15 : ∀ s, permute σ (addMul A₁ A₂ s) = addMul A₁ A₂ s := fun s => permute_eq3 σA (fL s)
  have h16 : ∀ s, permute σ (addMul E₁ E₂ s) = fun ω => addMul E₁ E₂ s ω + addMul A₁ A₂ s ω := fun s => by
    rw [permute_addMul_eq_addMul, σ₁, σ₂, addMul_eq_gt_add]
  have d4 : DependsOnRV (paired E₁ E₂) h6 := h8 ▸ dependsOnRV4 hp hE.1
    (fun v => dependsOnRV2 (dependsOnRV_paired_addMul mid hE _) (dependsOnRV_smul2 ((hG.eqv.dependsOnRV x2).mono (factorsThru_paired _ _)) _)) _
  have main := dist_smul_addMul_upperEnd ok hp hj (.inl rfl) hA hi x2 (factorsThru_paired _ _) (fun v => dependsOnRV_paired_addMul mid hE (zeroDefGe v)) σ (δ := δ)
    ?_ (fun v => ?_) h8 hπ
  rotate_left
  · rw [smulEqSmul, hG.eqv σ _ h9, hG.eqv σ _ x2, σ₂, permute_eq3 σA (factorsThru_paired _ _), eq70, eq70 (T.G j A₂)]
    exact T.le15 j hj.le _ _ (isUniform_paired3 x2 h9 (hi.symm.mono (factorsThru_paired _ _) (factorsThru_paired _ _)))
  · rw [smulEqSmul, smul_comm σ, (T.eqvIs j hj).eqv σ _ (h10 _), h15, mid.eqv σ _ (h11 _), h16, eq70,
      eq70 (_ • T.f j _)]
    exact mid.high _ _ (h14 _)
  have part : permute σ (paired (addMul A₁ A₂ 6) (addMul E₁ E₂ 6)) = paired (addMul A₁ A₂ 6) fun ω => addMul E₁ E₂ 6 ω + addMul A₁ A₂ 6 ω :=
    funext fun ω => Prod.ext (congrFun (h15 6) ω) (congrFun (h16 6) ω)
  have proj := (dist_smul_condProj_le (g := σ) (Z := paired (addMul A₁ A₂ 6) (addMul E₁ E₂ 6)) (part ▸ by tac4) (part ▸ fun ω ω' e =>
    Prod.ext (Prod.mk.inj e).1 (add_right_cancel ((Prod.mk.inj e).2.trans (by rw [(Prod.mk.inj e).1])))) _).trans main
  rw [condProj_paired_eq_condProj3 (isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hA 6)).2.2 (indep_paired_addMul hi 6) (fL' 6) (hq.inPolar _ (h10 6)) (hq.eqv.dependsOnRV (h10 6))
    ((hG.inPolar _ h9).smul _) (dependsOnRV_smul2 (hG.eqv.dependsOnRV h9) _) d4, smulEqSmul, hq.eqv σ _ (h10 6), h15] at proj
  obtain ⟨eqv, base⟩ := eqv_existsRen_and_existsRen (h11 6) (dependsOnRV_condProj (addMul E₁ E₂ 6) h6)
  refine isUniform8 eqv hq.eqv (h14 6) ?_
  rwa [← h16, existsRen_permute_eq_smul (dependsOnRV_condProj _ h6), base, eq70, eq70 _ (T.q j _)]
end Struct36

variable {s : Sc} {T : TowerConstants2 W n s.lam s.invPow} {κ ℓ δ : ℝ} (ok : IsValid (p ^ n) s.lam s.invPow (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : Struct23 s (p ^ n) q q')
  {yh : (Omega → ZMod (p ^ n)) → W.M.F} (mid : EqvEqGt T j δ yh)
include ok hj mid
omit hp in
theorem dist_smul_le_mul_add_mul_lam {E₁ E₂ E₁' E₂' : Omega → ZMod (p ^ n)} {V₁ V₂ : Omega → ℤ} (h₁ : IsUniformEqGtAnd s E₁ V₁) (h₂ : IsUniformEqGtAnd s E₂ V₂)
    (h₁' : IsUniformEqGtAnd s E₁' V₁) (h₂' : IsUniformEqGtAnd s E₂' V₂) :
    dist (yh E₁ ⊞₂ s.eq24 • T.G j E₂) (yh E₁' ⊞₂ s.eq24 • T.G j E₂') ≤ 2 * δ + 2 * (s.lam * κ) := by
  have := ok.field119.imp2 mid.eqv mid.up h₁.1 h₁'.1 (prOf_eq_gt_ne_le_mul_inv h₁ h₁')
  rw [ok.toNNReal_eq_lam] at this
  linarith [dist_dist2 (yh E₁) (s.eq24 • T.G j E₂) (yh E₁') (s.eq24 • T.G j E₂'), dist_smul_le_lam (T := T) ok hj h₂ h₂']

include sz in
omit hp in
theorem dependsOnRV_dist_le {E₁ E₂ : Omega → ZMod (p ^ n)} (h₁ : IsUniformEqGtAnd s E₁ (toInt B.X)) (h₂ : IsUniformEqGtAnd s E₂ (toInt B.Y)) :
    ∃ z : W.M.F, DependsOnRV (paired B.X B.Y) z ∧ ∀ E₁' E₂', IsUniformEqGtAnd s E₁' (toInt B.X) → IsUniformEqGtAnd s E₂' (toInt B.Y) →
      dist z (yh E₁' ⊞₂ s.eq24 • T.G j E₂') ≤ 4 * δ + 4 * (s.lam * κ) := by
  have x2 := (B.isUniform sz.two sz.le14).1
  refine ⟨condProj (paired B.X B.Y) (yh E₁ ⊞₂ s.eq24 • T.G j E₂), dependsOnRV_condProj _ _, fun E₁' E₂' h₁' h₂' => ?_⟩
  have imp2 := dist_condProj_le (paired B.X B.Y) (yh E₁ ⊞₂ s.eq24 • T.G j E₂) (δ := 2 * δ + 2 * (s.lam * κ)) fun g hg => by
    rw [smulEqSmul, mid.eqv g _ h₁.1, smul_comm g, (T.eqvIs3 j hj.le).eqv g _ h₂.1]
    exact dist_smul_le_mul_add_mul_lam ok hj mid (isUniform_permute h₁ x2 (by tac4) hg) (isUniform_permute h₂ x2 (by tac4) hg) h₁ h₂
  exact (dist_triangle_left _ _ _).trans ((add_le_add imp2 (dist_smul_le_mul_add_mul_lam ok hj mid h₁ h₂ h₁' h₂')).trans_eq (by ring))

include hp sz
theorem dist_condProj_permuteVariable_zeroEq : ∃ z : W.M.F, DependsOnRV (paired B.X B.Y) z ∧
    (∀ E₁ E₂, IsUniformEqGtAnd s E₁ (toInt B.X) → IsUniformEqGtAnd s E₂ (toInt B.Y) →
      dist z (yh E₁ ⊞₂ s.eq24 • T.G j E₂) ≤ 4 * δ + 4 * (s.lam * κ)) ∧
    ∀ π e γ Q, 4 * δ + 4 * (s.lam * κ) ≤ e → nrm (projAbsRenSmul (zeroEqGtEq (mulSubDiv s.invPow s.lam) B z)) ≤ π →
      nrm (projAbsRenSmul (condProj B.permuteVariableFact (zeroEqGtEq (mulSubDiv s.invPow s.lam) B z))) ≤ π →
      π + 3 * e + (3 * δ + 2 * √(20 * s.lam * ℓ * (π + 3 * e)) + 2 * s.lam * κ) ≤ γ → 2 * s.lam * √(n + 1) ≤ Q →
      ∀ E, IsUniformEqGtAnd s E (toInt B.permuteVariableFact) →
        dist (condProj B.permuteVariableFact (zeroEqGtEq (mulSubDiv s.invPow s.lam) B z)) (T.q j E) ≤ 3 * e + √(γ * (4 * Q + γ)) + 2 * s.lam * κ := by
  have uXY := B.isUniform sz.two sz.le14
  obtain ⟨x2, x3, fieldDvdPow⟩ := isUniform_paired_iff_isUniform.1 (sz.isUniform_paired_permuteOmit B 6)
  have sh := sz.share
  have x4 := sz.zero_le48
  obtain ⟨x5, x6, x7⟩ := sz.fn218 _ x2
  obtain ⟨x8, us, is, h9⟩ := isUniform_and_indep_paired (V := zModDefOmega _ (toInt (permuteOmitNeZero B 6))) fieldDvdPow (fun _ _ e => by rw [zModDefOmega, zModDefOmega, toInt, toInt, e]) x6
  obtain ⟨E₀, u₀, p₀⟩ := sz.omegaImpZModIsUniformImp _ x3
  obtain ⟨E₂, powMulAddPowAdd, i₂, p₂⟩ := isUniform_and_indep_paired (V := zModDefOmega _ (toInt B.Y)) is.symm (by tac4) u₀
  replace h9 := h9.trans x7
  replace p₂ := p₂.trans p₀
  have i1 : Indep E₂ (paired x8 (permuteOmitNeZero B 6)) := indep7 i₂ (factorsThru_paired3 _ _)
  set E₁ := addMul x8 E₂ (-6)
  have hE : IsUniform (paired E₁ E₂) := isUniform_paired_addMul (isUniform_paired3 us powMulAddPowAdd (indep4 i1 (factorsThru_paired3 _ _)).symm) _
  have absEqZeroAdd : addMul E₁ E₂ 6 = x8 := funext fun ω => by simp [E₁, addMul]
  have p₁ := sz.prOf_eq_gt_addMul B h9 p₂
  have i2 : IsUniformEqGtAnd s E₂ (toInt B.Y) := ⟨powMulAddPowAdd, by linarith⟩
  have h10 : ∀ v : Fin 3, IsUniformEqGtAnd s (addMul E₁ E₂ (zeroDefGe v)) (toInt (permuteOmitNeZero B (zeroDefGe v))) := fun v =>
    ⟨(isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hE _)).1, by linarith [sz.prOf_eq_gt_addMul_ne_zMod_toInt B p₁ p₂ (zeroDef_le v)]⟩
  obtain ⟨z, x9, imp2⟩ := dependsOnRV_dist_le ok hj B sz mid ⟨(isUniform_paired_iff_isUniform.1 hE).1, by linarith⟩ i2
  refine ⟨z, x9, imp2, fun π e γ Q he hπ hπ' hγ hQ E hat => ?_⟩
  set u := zeroEqGtEq (mulSubDiv s.invPow s.lam) B z
  have d4 : DependsOnRV (paired B.X B.Y) u := dependsOnRV4 hp uXY.1 (fun v => dependsOnRV_paired_smul B x9 _) _
  set h6 := fn295 (mulSubDiv s.invPow s.lam) fun v => yh (addMul E₁ E₂ (zeroDefGe v)) ⊞₂ s.eq24 • T.G j E₂ with h8
  have h11 : ∀ v : Fin 3, DependsOnRV (paired E₁ E₂) (yh (addMul E₁ E₂ (zeroDefGe v)) ⊞₂ s.eq24 • T.G j E₂) := fun v =>
    dependsOnRV2 (dependsOnRV_paired_addMul mid hE _) (dependsOnRV_smul2 (((T.eqvIs3 j hj.le).eqv.dependsOnRV powMulAddPowAdd).mono (factorsThru_paired _ _)) _)
  have close : dist h6 u ≤ 3 * e := by
    refine (dist_le_sum_dist5 hp hE.1 uXY.1 h11 (fun v => dependsOnRV_paired_smul B x9 _) _).trans
      ((Finset.sum_le_card_nsmul _ _ e fun v _ => ?_).trans_eq (by simp))
    have := (imp2 _ _ (sz.isUniform_permute_inv_toInt2 B (h10 v)) (sz.isUniform_permute_inv_toInt B i2 (zeroDefGe v))).trans he
    rwa [← _root_.dist_smul (B.g (zeroDefGe v)), smulEqSmul, smul_comm (B.g _), mid.eqv _ _ ((h10 v).1.permute _),
      (T.eqvIs3 j hj.le).eqv _ _ (powMulAddPowAdd.permute _), permute_inv_eq2, permute_inv_eq2, dist_comm] at this
  have close' : dist (condProj x8 h6) (condProj (permuteOmitNeZero B 6) u) ≤ 3 * e := by
    rw [← condProj_eq_condProj3 i1 (factorsThru_paired3 _ _) ((dependsOnRV4 hp hE.1 h11 _).mono
        (factorsThru_paired4 (factorsThru_addMul (factorsThru_paired _ _) (factorsThru_paired3 _ _) _) (factorsThru_paired3 _ _))),
      ← condProj_eq_condProj3 is.symm (factorsThru_paired _ _) (d4.mono (factorsThru_paired_permuteOmit B 6))]
    exact (dist_condProj_le_dist _ _ _).trans close
  have x10 := (nrm_projAbs_le_nrm_projAbs _ _).trans (add_le_add hπ close)
  have low := isUniform_mul_add_mul2 ok hp hj mid hE h8 x10 (by positivity)
  have high := isUniform_mul_add_mul_sqrt_mul_lam ok hp hj mid hE h8 x10
  rw [absEqZeroAdd] at low high
  have fn224 : 0 ≤ 2 * s.lam * κ := by have := ok.zeroLeLam; have := ok.zero_le50; positivity
  have main := dist_le_sqrt_mul (T.ltEqvIs j hj) (T.field141 j hj) us (dependsOnRV_condProj x8 h6) low
    (fun E E' h => (high E E' h).trans (le_add_of_nonneg_right fn224))
    ((add_le_add_left ((nrm_projAbs_le_nrm_projAbs _ _).trans (add_le_add hπ' close')) _).trans hγ) ((T.ltIsUniformImpNrmLe j hj _ us).trans hQ)
  have last := (ok.field119.dist_le_mul5 (T.ltEqvIs j hj).eqv (T.field141 j hj) us hat.1
    (prOf_eq_gt_ne_le_mul_inv ⟨us, h9.trans (by linarith)⟩ hat)).trans (mul_le_mul_of_nonneg_right ok.upperEnd_le_mul ok.zero_le50)
  exact (dist_triangle4 _ _ _ _).trans (add_le_add_three (dist_comm (condProj x8 h6) _ ▸ close') main last)

end CoreLib.ModP.NSIsValid
