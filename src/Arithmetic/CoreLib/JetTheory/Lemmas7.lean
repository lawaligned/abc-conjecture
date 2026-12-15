module

public import Arithmetic.CoreLib.JetTheory.EqvOneOne
import Arithmetic.CoreLib.ModP.IndepPaired

@[expose] public section

open scoped NNReal
noncomputable section
namespace CoreLib.JetTheory.NSAux3
open MetricCone ModP NSPred10
variable {K : Type} [Field K] {W : FieldSystem K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

def one2 (Γ : Type) [AddCommGroup Γ] : Γ × Γ ≃+ Γ × Γ where
  toFun c := (c.2, c.1 + c.2)
  invFun c := (c.2 - c.1, c.1)
  left_inv c := by simp
  right_inv c := by simp
  map_add' a b := Prod.ext rfl (add_add_add_comm _ _ _ _)

omit [AddCommGroup Γ] in
theorem eqvIs_eq_gt_smul2 {x : (Omega → Γ) → W.M.F} (hx : EqvIsUniformImp x) (c : ℝ≥0) : EqvIsUniformImp fun E => c • x E :=
  ⟨hx.eqv.smul c, fun E hE => (hx.inPolar E hE).smul c⟩

variable [W.IsDense] {x y : (Omega → Γ) → W.M.F}
theorem condProj_smul_eq_gt_eq_gt (hx : EqvIsUniformImp x) (hy : EqvIsUniformImp y) (c : ℝ≥0) (hx' : EqvIsUniformImp (aux28 W c x)) (hy' : EqvIsUniformImp (aux28 W c y))
    {E E' V V' : Omega → Γ} (h : IsUniform (paired (paired E E') (paired V V'))) :
    condProj (paired E V) ((x E' ⊞₂ c • ofRV W fun ω => E ω + E' ω) ⊞₂ (y V' ⊞₂ c • ofRV W fun ω => V ω + V' ω)) =
      aux28 W c x E ⊞₂ aux28 W c y V := by
  obtain ⟨u, u', ind⟩ := isUniform_paired_iff_isUniform.1 h
  have hF : EqvIsUniformImp fun E : Omega → Γ => c • ofRV W E := eqvIs_eq_gt_smul2 eqvIs_ofRV_omega_imp c
  have fix : ∀ {z : (Omega → Γ) → W.M.F} {A A' : Omega → Γ}, Eqv z → IsUniform (paired A A') →
      DependsOnRV (paired A A') (z A' ⊞₂ c • ofRV W fun ω => A ω + A' ω) := fun hz hA =>
    ((eqv_oneOne hz hF.eqv).comp (cardDiv (one2 Γ).toEquiv)).dependsOnRV hA
  have imp2 := dist_condProj_paired_condProj_pow_le_mul ind (factorsThru_paired3 E E') (factorsThru_paired3 V V') (fix hx.eqv u) (fix hy.eqv u')
    (inPolar13 hx hF (u.isUniform_paired_eq_gt2 id).swap) (aux_eq_condProj_smul hx.eqv c u ▸ hx'.inPolar E u.aux165)
  rw [← aux_eq_condProj_smul hx.eqv c u, ← aux_eq_condProj_smul hy.eqv c u', (inPolar_iff_projAbs_eq _).1 (hy'.inPolar V u'.aux165), nrm_zero_eq_zero, mul_zero] at imp2
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm imp2 (sq_nonneg _)))

theorem aux411 (hx : EqvIsUniformImp x) (hy : EqvIsUniformImp y) (c : ℝ≥0) (hx' : EqvIsUniformImp (aux28 W c x)) (hy' : EqvIsUniformImp (aux28 W c y))
    (h : Le x y) : Le (aux28 W c x) (aux28 W c y) := fun E V hE => by
  obtain ⟨B, hB, ind⟩ := isUniform_and_indep_of_exists_omega (Γ × Γ) hE.1
  have all : IsUniform (paired (paired E fun ω => (B ω).1) (paired V fun ω => (B ω).2)) :=
    isUniform16 (isUniform_paired_iff_isUniform.2 ⟨hE, (hB :), ind.symm⟩ : IsUniform (paired (paired E V) B))
  have one3 : IsUniform (paired (paired (fun ω => E ω + V ω) fun ω => (B ω).1 + (B ω).2) (paired V fun ω => (B ω).2)) :=
    all.isUniform_paired_eq_gt2 id
  have hF : EqvIsUniformImp fun E : Omega → Γ => c • ofRV W E := eqvIs_eq_gt_smul2 eqvIs_ofRV_omega_imp c
  rw [← condProj_smul_eq_gt_eq_gt hx hy c hx' hy' all, ← condProj_smul_eq_gt_eq_gt hx hy c hx' hy' one3, condProj_paired_eq_gt]
  have fixed := eq_gt_comp_eq (one2 Γ) (oneOne3 hx hF hy.eqv hF.eqv h (ofRV_omega_imp_ofRV.smul c)) _ _ all
  exact congrArg (condProj (paired E V)) fixed

end CoreLib.JetTheory.NSAux3
