module

public import Arithmetic.CoreLib.ModP.BigSumAddOneEqGt
import Arithmetic.CoreLib.ModP.IndepPaired

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace CoreLib.JetTheory.NSAux3
open MetricCone ModP NSPred10
variable {K : Type} [Field K] {W : FieldSystem K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def one_one2 (x : (Omega → Γ) → W.M.F) (y : (Omega → Δ) → W.M.F) (E : Omega → Γ × Δ) : W.M.F :=
  x (fun ω => (E ω).1) ⊞₂ y fun ω => (E ω).2

theorem isUniform16 {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {A : Omega → Γ} {B : Omega → Δ} {A' : Omega → Γ'} {B' : Omega → Δ'}
    (h : IsUniform (paired (paired A B) (paired A' B'))) :
    IsUniform (paired (paired A A') (paired B B')) := h.comp (cardDiv (Equiv.prodProdProdComm _ _ _ _))

variable {x x' : (Omega → Γ) → W.M.F} {y y' : (Omega → Δ) → W.M.F}
theorem eqv_oneOne (hx : Eqv x) (hy : Eqv y) : Eqv (one_one2 x y) := fun g E hE => by
  have u : IsUniform (paired (fun ω => (E ω).1) fun ω => (E ω).2) := hE
  rw [one_one2, smulEqSmul, hx g _ u.aux165, hy g _ u.snd]
  rfl

section Limits
variable [AddCommGroup Γ]
theorem aux142 {xs : ℕ → (Omega → Γ) → W.M.F} (h : ∀ n, Le (xs n) x')
    (lim : ∀ E, IsUniform E → Tendsto (fun n => xs n E) atTop (𝓝 (x E))) : Le x x' := fun E E' hE => by
  have box : ∀ L, IsUniform L → Tendsto (fun n => xs n L ⊞₂ x' E') atTop (𝓝 (x L ⊞₂ x' E')) := fun L hL => by
    simpa only [Function.comp_def] using
      (continuous_eq_gt_one.tendsto (x L, x' E')).comp ((lim L hL).prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique (box _ (hE.isUniform_paired_eq_gt2 id).aux165) ((box E hE.aux165).congr fun n => (h n E E' hE).symm)
theorem aux181 {c : ℝ≥0} (hc : c ≠ 0) (h : Le (fun E => c • x E) fun E => c • x' E) : Le x x' := by
  simpa only [inv_smul_smul₀ hc] using h.smul c⁻¹
theorem aux107 {x'' : (Omega → Γ) → W.M.F} (h : Le x x') (e : ∀ E, IsUniform E → x' E = x'' E) : Le x x'' :=
  fun E E' hE => e E' hE.snd ▸ h E E' hE
variable [AddCommGroup Δ]
theorem eq_gt_comp_eq (e : Δ ≃+ Γ) (h : Le x x') : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E) := fun E E' hE => by
  simpa only [Function.comp_def, map_add] using
    h (e ∘ E) (e ∘ E') (hE.comp (cardDiv (e.toEquiv.prodCongr e.toEquiv)))
theorem aux305 (e : Δ ≃+ Γ) (h : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E)) : Le x x' := by
  simpa only [Function.comp_def, AddEquiv.apply_symm_apply] using eq_gt_comp_eq e.symm h
end Limits

variable [W.IsDense]
theorem inPolar13 (hx : EqvIsUniformImp x) (hy : EqvIsUniformImp y) {A : Omega → Γ} {B : Omega → Δ} (u : IsUniform (paired A B)) : InPolar (x A ⊞₂ y B) :=
  (projAbs_eq_projAbs_and u.aux451 (hx.inPolar _ u.aux165) (hx.eqv.dependsOnRV u.aux165) (hy.eqv.dependsOnRV u.snd)).2 (hy.inPolar _ u.snd)
theorem eqvIs_oneOne (hx : EqvIsUniformImp x) (hy : EqvIsUniformImp y) : EqvIsUniformImp (one_one2 x y) :=
  ⟨eqv_oneOne hx.eqv hy.eqv, fun E hE => inPolar13 hx hy (A := fun ω => (E ω).1) (B := fun ω => (E ω).2) hE⟩

theorem eq464 (hx : EqvIsUniformImp x) (hy : EqvIsUniformImp y) (hx' : Eqv x') (hy' : Eqv y') {A A' : Omega → Γ} {B B' : Omega → Δ}
    (h : IsUniform (paired (paired A B) (paired A' B'))) :
    (x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B') = (x A ⊞₂ x' A') ⊞₂ (y B ⊞₂ y' B') := by
  obtain ⟨u, u', ind⟩ := isUniform_paired_iff_isUniform.1 h
  exact (dist_pow_eq_dist4 ind (hx.inPolar _ u.aux165) (hy.inPolar _ u.snd) (inPolar13 hx hy u)
    ((hx.eqv.dependsOnRV u.aux165).mono (factorsThru_paired3 A B)) ((hy.eqv.dependsOnRV u.snd).mono (factorsThru_paired A B))
    ((hx'.dependsOnRV u'.aux165).mono (factorsThru_paired3 A' B')) ((hy'.dependsOnRV u'.snd).mono (factorsThru_paired A' B'))).2.2.symm

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem oneOne3 (hx : EqvIsUniformImp x) (hy : EqvIsUniformImp y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x') (h₂ : Le y y') :
    Le (one_one2 x y) (one_one2 x' y') := fun E E' hE => by
  have cross := isUniform16 (A := fun ω => (E ω).1) (B := fun ω => (E ω).2) hE
  refine (eq464 hx hy hx' hy' (hE.isUniform_paired_eq_gt2 id)).trans (.trans ?_ (eq464 hx hy hx' hy' hE).symm)
  exact congrArg₂ (· ⊞₂ ·) (h₁ _ _ cross.aux165) (h₂ _ _ cross.snd)

omit [AddCommGroup Γ] [AddCommGroup Δ] in
theorem condProj_paired_eq (hx : EqvIsUniformImp x) (hy : EqvIsUniformImp y) (hx' : Eqv x') (hy' : EqvIsUniformImp y') {A A' : Omega → Γ} {B B' : Omega → Δ}
    (h : IsUniform (paired (paired A B) (paired A' B'))) :
    condProj (paired A A') ((x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B')) = x A ⊞₂ x' A' := by
  have cross := isUniform16 h
  have fix : DependsOnRV (paired A A') (x A ⊞₂ x' A') := (eqv_oneOne hx.eqv hx').dependsOnRV cross.aux165
  have fix' : DependsOnRV (paired B B') (y B ⊞₂ y' B') := (eqv_oneOne hy.eqv hy'.eqv).dependsOnRV cross.snd
  rw [eq464 hx hy hx' hy'.eqv h, eq70,
    condProj_eq_condProj4 cross.aux451.symm (factorsThru3 _) (inPolar13 hy hy' cross.snd) fix' fix]
  exact Convexity.proj_eq3 ((zeroZero_abs_dependsOnRV_and _).1.isClosedConvex (zeroZero_abs_dependsOnRV_and _).2) fix

omit [Fintype Γ] [W.IsDense] in
theorem condProj_paired_eq_gt (A A' : Omega → Γ) (u : W.M.F) : condProj (paired (fun ω => A ω + A' ω) A') u = condProj (paired A A') u :=
  condProj_eq_condProj (factorsThru (fun c : Γ × Γ => (c.1 + c.2, c.2)) (paired A A')) (fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ e₂.symm))) e₂) u

theorem aux370 (hx : EqvIsUniformImp x) (hy : EqvIsUniformImp y) (hx' : Eqv x') (hy' : EqvIsUniformImp y') (h : Le (one_one2 x y) (one_one2 x' y')) :
    Le x x' := fun A A' hA => by
  obtain ⟨B, hB, ind⟩ := isUniform_and_indep_of_exists_omega (Δ × Δ) hA.1
  have all : IsUniform (paired (paired A fun ω => (B ω).1) (paired A' fun ω => (B ω).2)) :=
    isUniform16 (isUniform_paired_iff_isUniform.2 ⟨hA, (hB :), ind.symm⟩ : IsUniform (paired (paired A A') B))
  have one3 : IsUniform (paired (paired (fun ω => A ω + A' ω) fun ω => (B ω).1 + (B ω).2) (paired A' fun ω => (B ω).2)) :=
    all.isUniform_paired_eq_gt2 id
  rw [← condProj_paired_eq hx hy hx' hy' all, ← condProj_paired_eq hx hy hx' hy' one3, condProj_paired_eq_gt]
  have fixed := h _ _ all
  exact congrArg (condProj (paired A A')) fixed

end CoreLib.JetTheory.NSAux3
