import Arithmetic.E.NSIsUniformP.EqCastSuccAdd

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid MetricCone

namespace FactPrimeNeZero18

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {j : ℕ}

omit [W.IsDense] in
theorem dependsOnRV_paired_addMul_add_one {y : OmegaImpZMod W (j + 1)} {y' : OmegaImpZMod W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : Omega → ZMod (p ^ (j + 1))} (hE : IsUniform (paired E E₂)) (v : Fin 3) :
    DependsOnRV (paired E E₂) (y (addMul E E₂ ((zeroDefGe v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  dependsOnRV2 ((hy.dependsOnRV (isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hE _)).1).mono (factorsThru_addMul (NSImpFinSize.factorsThru_paired3 _ _) (NSImpFinSize.factorsThru_paired _ _) _))
    (((hy'.comp (cardDiv_truncMod_zMod_pow (Nat.le_succ j))).dependsOnRV (isUniform_paired_iff_isUniform.1 hE).2.1).mono
      (NSImpFinSize.factorsThru_paired _ _))

theorem smul_eqGt_eq_eqGt2 (hp : 7 ≤ p) (θ : ℝ≥0) {y : OmegaImpZMod W (j + 1)} {y' : OmegaImpZMod W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : Omega → ZMod (p ^ (j + 1))} (hE : IsUniform (paired E E₂)) (g : Ren) :
    g • eqGtAddMul θ y y' E E₂ = eqGtAddMul θ y y' (permute g E) (permute g E₂) := by
  unfold eqGtAddMul
  rw [smul_eq_gt_smul hp hE.1 (dependsOnRV_paired_addMul_add_one hy hy' hE) θ g]
  congr 1
  funext v
  rw [smulEqSmul, hy g _ (isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hE _)).1, permute_addMul_eq_addMul,
    (hy'.comp (cardDiv_truncMod_zMod_pow (Nat.le_succ j))) g _ (isUniform_paired_iff_isUniform.1 hE).2.1]

end FactPrimeNeZero18

open FactPrimeNeZero18 in
theorem factPrime38 : FactPrimeNeZero18 := by
  intro p _ _ W _ j θ y y' hp hy hy'
  obtain ⟨A, hA, -⟩ := isUniform_and_indep_of_exists_omega (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)))
    (Z := fun _ : Omega => (0 : ZMod 1)) ⟨∅, fun _ _ _ => rfl⟩
  set A₁ : Omega → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : Omega → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : IsUniform (paired A₁ A₂) := hA
  have u₁ := (isUniform_paired_iff_isUniform.1 hA).1
  obtain ⟨eqv, -⟩ := eqv_existsRen_and_existsRen u₁ (dependsOnRV_condProj A₁ (eqGtAddMul θ y y' A₁ A₂))
  refine ⟨_, eqv, fun E E₂ hE => ?_⟩
  obtain ⟨g, hg⟩ := conj' hA.1 hE.1 fun c => (hA.2 c).trans (hE.2 c).symm
  have g₁ : permute g A₁ = E := congrArg (fun Z ω => (Z ω).1) hg
  have g₂ : permute g A₂ = E₂ := congrArg (fun Z ω => (Z ω).2) hg
  rw [← g₁, existsRen_permute_eq_smul (dependsOnRV_condProj _ _), smul_condProj_eq_condProj, smul_eqGt_eq_eqGt2 hp θ hy hy' hA, g₂]

end Arithmetic2.E.NSIsUniformP
