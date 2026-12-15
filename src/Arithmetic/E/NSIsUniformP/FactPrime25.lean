import Arithmetic.E.NSIsUniformP.EqCastSuccAdd
import Arithmetic.CoreLib.ModP.IsUniformTruncModComp

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid MetricCone NSLam

namespace FactPrimeNeZero12

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} {j : ℕ} {l θ R : ℝ≥0} {t π : ℝ}
  {x q y y₄ : OmegaImpZMod W (j + 1)} {x' y' : OmegaImpZMod W j}

omit [NeZero p] in
theorem eqGt_addMul_eq_gt (θ : ℝ≥0) (y : OmegaImpZMod W (j + 1)) (y' : OmegaImpZMod W j) (E₁ E₂ : Omega → ZMod (p ^ (j + 1))) :
    eqGtAddMul θ y y' (addMul E₁ E₂ 6) E₂ = fn295 θ fun v => y (addMul E₁ E₂ (zeroDefGe v)) ⊞₂ y'.up (j + 1) E₂ := by
  unfold eqGtAddMul
  congr 1
  funext v
  congr 2
  funext ω
  simp only [addMul]
  push_cast
  ring

theorem eqv8 {z : OmegaImpZMod W j} (hz : Eqv z) : Eqv (z.up (j + 1)) := hz.comp (cardDiv_truncMod_zMod_pow (Nat.le_succ j))

theorem dependsOnRV_paired_addMul_add_one (hy : Eqv y) (hy' : Eqv y') {E₁ E₂ : Omega → ZMod (p ^ (j + 1))} (hE : IsUniform (paired E₁ E₂)) (v : ℤ) :
    DependsOnRV (paired E₁ E₂) (y (addMul E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) :=
  dependsOnRV2 ((hy.dependsOnRV (isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hE v)).1).mono (factorsThru_addMul (factorsThru_paired3 _ _) (factorsThru_paired _ _) v))
    (((eqv8 hy').dependsOnRV (isUniform_paired_iff_isUniform.1 hE).2.1).mono (factorsThru_paired _ _))

variable [W.IsDense]

theorem smul_addMul_smul_add (hd : EqvIsAndEqvIs l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    {A₁ A₂ E₁ E₂ : Omega → ZMod (p ^ (j + 1))} (hA : IsUniform (paired A₁ A₂)) (hE : IsUniform (paired E₁ E₂))
    (hi : Indep (paired A₁ A₂) (paired E₁ E₂)) (v : ℤ) :
    (l • x (addMul A₁ A₂ v) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (addMul E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) =
      (l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (addMul A₁ A₂ v) ⊞₂ y (addMul E₁ E₂ v)) := by
  obtain ⟨h6, x2, iL⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hA v)
  have hx' := NSAux15.eqvIs6 (Nat.le_succ j) hd.eqvIsEqvIsEqvIs.2.1
  refine eq504 iL (indep_paired_addMul hi v) ((hd.eqvIsEqvIsEqvIs.1.inPolar _ h6).smul _) (dependsOnRV_smul2 (hd.eqvIsEqvIsEqvIs.1.eqv.dependsOnRV h6) _)
    ((hx'.inPolar _ x2).smul _) (dependsOnRV_smul2 (hx'.eqv.dependsOnRV x2) _)
    ((hy.dependsOnRV (isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hE v)).1).mono (factorsThru_addMul (factorsThru_paired3 _ _) (factorsThru_paired _ _) v))
    (((eqv8 hy').dependsOnRV (isUniform_paired_iff_isUniform.1 hE).2.1).mono (factorsThru_paired _ _))

theorem dist_smul2 (hp : 7 ≤ p) (hd : EqvIsAndEqvIs l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y') (ht : 0 ≤ t)
    (hπ : ∀ E E₂, IsUniform (paired E E₂) → nrm (projAbsRenSmul (eqGtAddMul θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : Omega → ZMod (p ^ (j + 1))} (hA : IsUniform (paired A₁ A₂)) (hE : IsUniform (paired E₁ E₂))
    (hi : Indep (paired A₁ A₂) (paired E₁ E₂)) (σ : Ren) {δ : ℝ}
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (addMul A₁ A₂ (zeroDefGe v)) ⊞₂ y (addMul E₁ E₂ (zeroDefGe v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (addMul A₁ A₂ (zeroDefGe v)) ⊞₂ y (addMul E₁ E₂ (zeroDefGe v)))) ≤ δ) :
    dist (σ • ((q (addMul A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ eqGtAddMul θ y y' (addMul E₁ E₂ 6) E₂))
      ((q (addMul A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ eqGtAddMul θ y y' (addMul E₁ E₂ 6) E₂) ≤
        3 * δ + 2 * √(20 * l * t * π) := by
  have hx' := NSAux15.eqvIs6 (Nat.le_succ j) hd.eqvIsEqvIsEqvIs.2.1
  have split := hd.split A₁ A₂ (paired E₁ E₂) (fun v => y (addMul E₁ E₂ (zeroDefGe v)) ⊞₂ y'.up (j + 1) E₂) hA hi
    fun v => dependsOnRV_paired_addMul_add_one hy hy' hE _
  have hπ' := hπ _ _ (isUniform_paired_addMul hE 6)
  rw [eqGt_addMul_eq_gt] at hπ' ⊢
  set u := (q (addMul A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂
    fn295 θ fun v => y (addMul E₁ E₂ (zeroDefGe v)) ⊞₂ y'.up (j + 1) E₂
  set w := fn295 θ fun v => (l • x (addMul A₁ A₂ (zeroDefGe v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (addMul E₁ E₂ (zeroDefGe v)) ⊞₂ y'.up (j + 1) E₂)
  have imp2 : dist w u ≤ √(20 * l * t * π) := by
    refine Real.le_sqrt_of_sq_le (split.trans ?_)
    have : (0 : ℝ) ≤ 20 * l * t := by positivity
    exact mul_le_mul_of_nonneg_left hπ' this
  have eqGt5 : Loc (paired (paired A₁ A₂) (paired E₁ E₂)) := hA.1.paired hE.1
  have fl : ∀ v : Fin 3, DependsOnRV (paired (paired A₁ A₂) (paired E₁ E₂))
      ((l • x (addMul A₁ A₂ (zeroDefGe v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (addMul E₁ E₂ (zeroDefGe v)) ⊞₂ y'.up (j + 1) E₂)) := fun v => by
    obtain ⟨h6, x2, -⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hA (zeroDefGe v))
    refine dependsOnRV2 (dependsOnRV2 ?_ ?_) ((dependsOnRV_paired_addMul_add_one hy hy' hE _).mono (factorsThru_paired _ _))
    · exact ((dependsOnRV_smul2 (hd.eqvIsEqvIsEqvIs.1.eqv.dependsOnRV h6) _).mono (factorsThru_addMul (factorsThru_paired3 _ _) (factorsThru_paired _ _) _)).mono
        (factorsThru_paired3 _ _)
    · exact ((dependsOnRV_smul2 (hx'.eqv.dependsOnRV x2) _).mono (factorsThru_paired _ _)).mono (factorsThru_paired3 _ _)
  have move : dist (σ • w) w ≤ 3 * δ := by
    refine (dist_smul_le_sum hp eqGt5 fl θ σ).trans ((Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp))
    rw [smul_addMul_smul_add hd hy hy' hA hE hi]
    exact hσ v
  have fn103 := dist_triangle4 (σ • u) (σ • w) w u
  rw [_root_.dist_smul, dist_comm u w] at fn103
  linarith

theorem condProj_paired_addMul_smul (hp : 7 ≤ p) (hd : EqvIsAndEqvIs l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y') (hr : EqvAndIsUniform θ y y' y₄)
    {A₁ A₂ E₁ E₂ : Omega → ZMod (p ^ (j + 1))} (hA : IsUniform (paired A₁ A₂)) (hE : IsUniform (paired E₁ E₂))
    (hi : Indep (paired A₁ A₂) (paired E₁ E₂)) :
    condProj (paired (addMul A₁ A₂ 6) (addMul E₁ E₂ 6)) ((q (addMul A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ eqGtAddMul θ y y' (addMul E₁ E₂ 6) E₂) =
      q (addMul A₁ A₂ 6) ⊞₂ y₄ (addMul E₁ E₂ 6) := by
  obtain ⟨h6, x2, iL⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hA 6)
  have hx' := NSAux15.eqvIs6 (Nat.le_succ j) hd.eqvIsEqvIsEqvIs.2.1
  rw [hr.2 _ _ (isUniform_paired_addMul hE 6)]
  refine condProj_paired_eq_condProj3 iL (indep_paired_addMul hi 6) (factorsThru_addMul (factorsThru_paired3 _ _) (factorsThru_paired _ _) 6) (hd.eqvIsEqvIsEqvIs.2.2.inPolar _ h6)
    (hd.eqvIsEqvIsEqvIs.2.2.eqv.dependsOnRV h6) ((hx'.inPolar _ x2).smul _) (dependsOnRV_smul2 (hx'.eqv.dependsOnRV x2) _) ?_
  rw [eqGt_addMul_eq_gt]
  exact dependsOnRV4 hp hE.1 (fun v => dependsOnRV_paired_addMul_add_one hy hy' hE _) θ

theorem dist_smul_addMul_le (hp : 7 ≤ p) (hd : EqvIsAndEqvIs l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    (hr : EqvAndIsUniform θ y y' y₄) (ht : 0 ≤ t) (hπ : ∀ E E₂, IsUniform (paired E E₂) → nrm (projAbsRenSmul (eqGtAddMul θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : Omega → ZMod (p ^ (j + 1))} (hA : IsUniform (paired A₁ A₂)) (hE : IsUniform (paired E₁ E₂))
    (hi : Indep (paired A₁ A₂) (paired E₁ E₂)) (σ : Ren) {δ : ℝ}
    (keep : FactorsThru (permute σ (paired (addMul A₁ A₂ 6) (addMul E₁ E₂ 6))) (paired (addMul A₁ A₂ 6) (addMul E₁ E₂ 6)))
    (f3 : FactorsThru (paired (addMul A₁ A₂ 6) (addMul E₁ E₂ 6)) (permute σ (paired (addMul A₁ A₂ 6) (addMul E₁ E₂ 6))))
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (addMul A₁ A₂ (zeroDefGe v)) ⊞₂ y (addMul E₁ E₂ (zeroDefGe v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (addMul A₁ A₂ (zeroDefGe v)) ⊞₂ y (addMul E₁ E₂ (zeroDefGe v)))) ≤ δ) :
    dist (σ • (q (addMul A₁ A₂ 6) ⊞₂ y₄ (addMul E₁ E₂ 6))) (q (addMul A₁ A₂ 6) ⊞₂ y₄ (addMul E₁ E₂ 6)) ≤
      3 * δ + 2 * √(20 * l * t * π) := by
  rw [← condProj_paired_addMul_smul hp hd hy hy' hr hA hE hi]
  exact (dist_smul_condProj_le keep f3 _).trans (dist_smul2 hp hd hy hy' ht hπ hA hE hi σ hσ)

end FactPrimeNeZero12

open FactPrimeNeZero12 in
theorem factPrime27 : FactPrimeNeZero12 := by
  intro p _ _ W _ j l θ R t d π x y q y₄ x' y' hp hd hy hy' hr ht hπ
  obtain ⟨E, hE, -⟩ := isUniform_and_indep_of_exists_omega (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1))) (⟨∅, fun _ _ _ => rfl⟩ : Loc fun _ : Omega => ())
  set E₁ : Omega → ZMod (p ^ (j + 1)) := fun ω => (E ω).1
  set E₂ : Omega → ZMod (p ^ (j + 1)) := fun ω => (E ω).2
  replace hE : IsUniform (paired E₁ E₂) := hE
  obtain ⟨A, hA, hi⟩ := isUniform_and_indep_of_exists_omega (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1))) hE.1
  set A₁ : Omega → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : Omega → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : IsUniform (paired A₁ A₂) := hA
  replace hi : Indep (paired A₁ A₂) (paired E₁ E₂) := hi
  have hx := hd.eqvIsEqvIsEqvIs.1
  have hx' := NSAux15.eqvIs6 (Nat.le_succ j) hd.eqvIsEqvIsEqvIs.2.1
  have hq := hd.eqvIsEqvIsEqvIs.2.2
  have x2 := (isUniform_paired_iff_isUniform.1 hA).2.1
  have x3 := (isUniform_paired_iff_isUniform.1 hE).2.1
  have h6 : ∀ s, IsUniform (addMul A₁ A₂ s) := fun s => (isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hA s)).1
  have h8 : ∀ s, IsUniform (addMul E₁ E₂ s) := fun s => (isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hE s)).1
  have fL : ∀ s, FactorsThru (addMul A₁ A₂ s) (paired A₁ A₂) := factorsThru_addMul (factorsThru_paired3 _ _) (factorsThru_paired _ _)
  have fL' : ∀ s, FactorsThru (addMul E₁ E₂ s) (paired E₁ E₂) := factorsThru_addMul (factorsThru_paired3 _ _) (factorsThru_paired _ _)
  have h9 : ∀ s, IsUniform (paired (addMul A₁ A₂ s) (addMul E₁ E₂ s)) := fun s => isUniform_paired3 (h6 s) (h8 s) (hi.mono (fL s) (fL' s))
  have h10 : ∀ s, IsUniform (paired (addMul E₁ E₂ s) (addMul A₁ A₂ s)) := fun s =>
    isUniform_paired3 (h8 s) (h6 s) (hi.symm.mono (fL' s) (fL s))
  have powMulAddPowAdd : IsUniform (paired (truncMod p j ∘ A₂) (truncMod p j ∘ E₂)) := NSAux15.isUniform_paired_truncMod_comp (Nat.le_succ j) (Nat.le_succ j)
    (isUniform_paired3 x2 x3 (hi.mono (factorsThru_paired _ _) (factorsThru_paired _ _)))
  have u₂' : IsUniform (paired (truncMod p j ∘ E₂) (truncMod p j ∘ A₂)) := NSAux15.isUniform_paired_truncMod_comp (Nat.le_succ j) (Nat.le_succ j)
    (isUniform_paired3 x3 x2 (hi.symm.mono (factorsThru_paired _ _) (factorsThru_paired _ _)))
  have h11 : ∀ z : OmegaImpZMod W j, z.up (j + 1) (fun ω => A₂ ω + E₂ ω) = z fun ω => (truncMod p j ∘ A₂) ω + (truncMod p j ∘ E₂) ω :=
    fun z => congrArg z (NSAux15.truncMod_comp_eq_gt (Nat.le_succ j) _ _)
  have h14 : ∀ z : OmegaImpZMod W j, z.up (j + 1) (fun ω => E₂ ω + A₂ ω) = z fun ω => (truncMod p j ∘ E₂) ω + (truncMod p j ∘ A₂) ω :=
    fun z => congrArg z (NSAux15.truncMod_comp_eq_gt (Nat.le_succ j) _ _)
  refine ⟨fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩
  ·
    obtain ⟨σ, σ₁, σ₂, x4⟩ := permute_eq_gt_add_and_permute_eq hA hi (factorsThru_paired3 E₁ E₂) (factorsThru_paired E₁ E₂)
    have h15 : ∀ s, permute σ (addMul A₁ A₂ s) = fun ω => addMul A₁ A₂ s ω + addMul E₁ E₂ s ω := fun s => by
      rw [permute_addMul_eq_addMul, σ₁, σ₂, addMul_eq_gt_add]
    have h16 : ∀ s, permute σ (addMul E₁ E₂ s) = addMul E₁ E₂ s := fun s => permute_eq3 x4 (fL' s)
    have h17 : permute σ E₂ = E₂ := permute_eq3 x4 (factorsThru_paired _ _)
    have part : permute σ (paired (addMul A₁ A₂ 6) (addMul E₁ E₂ 6)) =
        paired (fun ω => addMul A₁ A₂ 6 ω + addMul E₁ E₂ 6 ω) (addMul E₁ E₂ 6) := by
      funext ω
      exact Prod.ext (congrFun (h15 6) ω) (congrFun (h16 6) ω)
    have keep : FactorsThru (permute σ (paired (addMul A₁ A₂ 6) (addMul E₁ E₂ 6))) (paired (addMul A₁ A₂ 6) (addMul E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [paired, Prod.mk.injEq] at e ⊢
      exact ⟨by rw [e.1, e.2], e.2⟩
    have f3 : FactorsThru (paired (addMul A₁ A₂ 6) (addMul E₁ E₂ 6)) (permute σ (paired (addMul A₁ A₂ 6) (addMul E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [paired, Prod.mk.injEq] at e ⊢
      exact ⟨add_right_cancel (e.1.trans (by rw [e.2])), e.2⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (addMul A₁ A₂ (zeroDefGe v)) ⊞₂ y (addMul E₁ E₂ (zeroDefGe v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (addMul A₁ A₂ (zeroDefGe v)) ⊞₂ y (addMul E₁ E₂ (zeroDefGe v)))) ≤ 2 * d := by
      intro v
      rw [smulEqSmul, smulEqSmul, smulEqSmul, smul_comm σ l, smul_comm σ l, (eqv8 hd.eqvIsEqvIsEqvIs.2.1.eqv) σ _ x2, hx.eqv σ _ (h6 _),
        h15, σ₂, (eqv8 hy').dependsOnRV x3 σ h17, hy.dependsOnRV (h8 _) σ (h16 _), h11]
      exact (dist_dist2 _ _ _ _).trans ((add_le_add (h₂ _ _ powMulAddPowAdd) (h₁ _ _ (h9 _))).trans_eq (by ring))
    have main := dist_smul_addMul_le hp hd hy hy' hr ht hπ hA hE hi σ keep f3 hσ
    rw [smulEqSmul, hq.eqv σ _ (h6 6), h15, hr.1.dependsOnRV (h8 6) σ (h16 6)] at main
    exact isUniform8 hq.eqv hr.1 (h9 6) (main.trans_eq (by ring))
  ·
    obtain ⟨σ, σ₁, σ₂, σA⟩ := permute_eq_gt_add_and_permute_eq hE hi.symm (factorsThru_paired3 A₁ A₂) (factorsThru_paired A₁ A₂)
    have h16 : ∀ s, permute σ (addMul E₁ E₂ s) = fun ω => addMul E₁ E₂ s ω + addMul A₁ A₂ s ω := fun s => by
      rw [permute_addMul_eq_addMul, σ₁, σ₂, addMul_eq_gt_add]
    have h15 : ∀ s, permute σ (addMul A₁ A₂ s) = addMul A₁ A₂ s := fun s => permute_eq3 σA (fL s)
    have h18 : permute σ A₂ = A₂ := permute_eq3 σA (factorsThru_paired _ _)
    have part : permute σ (paired (addMul A₁ A₂ 6) (addMul E₁ E₂ 6)) =
        paired (addMul A₁ A₂ 6) (fun ω => addMul E₁ E₂ 6 ω + addMul A₁ A₂ 6 ω) := by
      funext ω
      exact Prod.ext (congrFun (h15 6) ω) (congrFun (h16 6) ω)
    have keep : FactorsThru (permute σ (paired (addMul A₁ A₂ 6) (addMul E₁ E₂ 6))) (paired (addMul A₁ A₂ 6) (addMul E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [paired, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by rw [e.1, e.2]⟩
    have f3 : FactorsThru (paired (addMul A₁ A₂ 6) (addMul E₁ E₂ 6)) (permute σ (paired (addMul A₁ A₂ 6) (addMul E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [paired, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (e.2.trans (by rw [e.1]))⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (addMul A₁ A₂ (zeroDefGe v)) ⊞₂ y (addMul E₁ E₂ (zeroDefGe v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (addMul A₁ A₂ (zeroDefGe v)) ⊞₂ y (addMul E₁ E₂ (zeroDefGe v)))) ≤ 2 * d := by
      intro v
      rw [smulEqSmul, smulEqSmul, smulEqSmul, smul_comm σ l, smul_comm σ l, (eqv8 hd.eqvIsEqvIsEqvIs.2.1.eqv).dependsOnRV x2 σ h18,
        hx.eqv.dependsOnRV (h6 _) σ (h15 _), (eqv8 hy') σ _ x3, hy σ _ (h8 _), σ₂, h16, h14]
      refine (dist_dist2 _ _ _ _).trans ((add_le_add ?_ ?_).trans_eq (two_mul d).symm)
      · rw [eq70 (l • _), eq70 (l • _)]
        exact h₂ _ _ u₂'
      · rw [eq70 (l • _), eq70 (l • _)]
        exact h₁ _ _ (h10 _)
    have main := dist_smul_addMul_le hp hd hy hy' hr ht hπ hA hE hi σ keep f3 hσ
    rw [smulEqSmul, hq.eqv.dependsOnRV (h6 6) σ (h15 6), hr.1 σ _ (h8 6), h16, eq70 (q _), eq70 (q _)] at main
    exact isUniform8 hr.1 hq.eqv (h10 6) (main.trans_eq (by ring))


end Arithmetic2.E.NSIsUniformP
