module

public import Arithmetic.CoreLib.ModP.Indep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSFintypeDecidableEq
open MetricCone Convexity
variable {K : Type} [Field K] {W : FieldSystem K} [W.IsDense] {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

theorem aux503 {a c : (Omega → Γ) → W.M.F} (ha : EqvIsUniformImp a) (hc : EqvIsUniformImp c) (flat : Le c c)
    (compl : ∀ E, IsUniform E → a E ⊞₂ c E = ofRV W E) {E E' : Omega → Γ} (hE : IsUniform (paired E E')) :
    ∃ a', a E' ⊞₂ a' = 0 ∧ (∀ v, DependsOnRV E v → MetricCone.Struct39 (a E') a' v) ∧
      (∀ x, DependsOnRV E' x → InPolar x → inner_ x (ofRV W E') ≤ inner_ x (a E') + inner_ x (c E') → MetricCone.Struct39 (a E') a' x) ∧
      ∀ b, DependsOnRV (fun ω => E ω + E' ω) b → InPolar b →
        inner_ b (ofRV W fun ω => E ω + E' ω) ≤ inner_ b (c fun ω => E ω + E' ω) → MetricCone.Struct39 (a E') a' b := by
  obtain ⟨Z, -, eqGt5⟩ := isUniform_and_indep_of_exists_omega Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux426 eqGt5.symm
  have u₁ := isUniform19 hE
  have powMulAddPowAdd := isUniform18 hE
  have ind := indep12 hE
  have h6 := indep12 (isUniform_paired_eq_gt_add2 hE)
  have ind₂ := indep12 (isUniform_paired_eq_gt_add hE)
  have u₃ := isUniform18 (isUniform_paired_eq_gt_add2 hE)
  have h8 : ∀ v : W.M.F, DependsOnRV E v → B.Supported v := fun v fn94 =>
    (fn94.mono (Z' := paired E E') fun _ _ e => congrArg Prod.fst e).on hB.ge
  have h9 : ∀ v : W.M.F, DependsOnRV E' v → B.Supported v := fun v fn94 =>
    (fn94.mono (Z' := paired E E') fun _ _ e => congrArg Prod.snd e).on hB.ge
  have h10 : ∀ v : W.M.F, DependsOnRV (fun ω => E ω + E' ω) v → B.Supported v := fun v fn94 =>
    (fn94.mono (Z' := paired E E') fun _ _ e => congrArg (fun z : Γ × Γ => z.1 + z.2) e).on hB.ge
  have F₁ := dependsOnRV_ofRV (W := W) u₁.1
  have F₂ := dependsOnRV_ofRV (W := W) powMulAddPowAdd.1
  have top : B.top W = ofRV W E ⊞₂ ofRV W E' := hB.top.trans (ofRV_paired_eq_ofRV ind).1
  have sum : a E' ⊞₂ (ofRV W E ⊞₂ c E') = B.top W := by
    rw [eq70 (a E'), ← (dist_eq_dist_and_eq ind (inPolar_ofRV3 u₁.1) F₁ (hc.eqv.dependsOnRV powMulAddPowAdd) (ha.eqv.dependsOnRV powMulAddPowAdd)).2,
      eq70 (c E'), compl E' powMulAddPowAdd, top]
  obtain ⟨opposite2, -, -, pred5⟩ := aux6 ⟨ha.inPolar _ powMulAddPowAdd, h9 _ (ha.eqv.dependsOnRV powMulAddPowAdd)⟩
    ⟨(projAbs_eq_projAbs_and ind (inPolar_ofRV3 u₁.1) F₁ (hc.eqv.dependsOnRV powMulAddPowAdd)).2 (hc.inPolar _ powMulAddPowAdd),
      (zeroZero_abs_supported_and B).1.box _ (h8 _ F₁) _ (h9 _ (hc.eqv.dependsOnRV powMulAddPowAdd))⟩ sum
  have par : ∀ u, B.Supported u → inner_ u (ofRV W E ⊞₂ ofRV W E') ≤ inner_ u (a E') + inner_ u (ofRV W E ⊞₂ c E') →
      MetricCone.Struct39 (a E') ((ofRV W E ⊞₂ c E') ⊞₂ B.sub6 W) u := fun u hu h =>
    (opposite2.eq_pred_iff u).1 ((pred5 u hu).2 (top ▸ h))
  refine ⟨_, opposite2, fun v fn94 => par v (h8 v fn94) ?_, fun x hx hN h => par x (h9 x hx) ?_,
    fun b hb hN h => par b (h10 b hb) ?_⟩
  · rw [eq70 (ofRV W E), eq70 (ofRV W E), inner__eq_inner_ v, inner__eq_inner_ v, inner__eq_inner_ v,
      inner__eq_inner_3 ind.symm (inPolar_ofRV3 powMulAddPowAdd.1) F₂ F₁ fn94, inner__eq_inner_3 ind.symm (hc.inPolar _ powMulAddPowAdd) (hc.eqv.dependsOnRV powMulAddPowAdd) F₁ fn94,
      inner__eq_zero8 ind.symm (ha.inPolar _ powMulAddPowAdd) (ha.eqv.dependsOnRV powMulAddPowAdd) fn94, zero_add]
  · rwa [inner__eq_inner_ x (_ ⊞₂ _), inner__eq_inner_ x (_ ⊞₂ _), inner__eq_inner_3 ind (inPolar_ofRV3 u₁.1) F₁ F₂ hx,
      inner__eq_inner_3 ind (inPolar_ofRV3 u₁.1) F₁ (hc.eqv.dependsOnRV powMulAddPowAdd) hx, inner__eq_inner_ _ x, inner__eq_inner_ _ x]
  · have elimEqGtInlElim : ofRV W E ⊞₂ c E' = ((c fun ω => E ω + E' ω) ⊞₂ c E') ⊞₂ a E := by
      rw [flat E E' hE, ← compl E u₁, eq70 (a E), eq70 _ (c E'), eq70 _ (c E'),
        (dist_eq_dist_and_eq ind.symm (hc.inPolar _ powMulAddPowAdd) (hc.eqv.dependsOnRV powMulAddPowAdd) (hc.eqv.dependsOnRV u₁) (ha.eqv.dependsOnRV u₁)).2]
    have h₁ := inner__add_inner__inner_ b ((c fun ω => E ω + E' ω) ⊞₂ c E') (a E)
    have h₂ := inner__add_inner__inner_ b (c fun ω => E ω + E' ω) (c E')
    rw [inner__eq_zero8 h6.symm hN hb (ha.eqv.dependsOnRV u₁)] at h₁
    rw [inner__eq_zero8 ind₂.symm hN hb (hc.eqv.dependsOnRV powMulAddPowAdd)] at h₂
    rw [← ofRV_omega_imp_ofRV E E' hE, eq70, inner__eq_inner_, inner__eq_inner_3 ind₂ (inPolar_ofRV3 powMulAddPowAdd.1) F₂ (dependsOnRV_ofRV u₃.1) hb, inner__eq_inner_, elimEqGtInlElim,
      inner__eq_zero8 ind₂.symm hN hb (ha.eqv.dependsOnRV powMulAddPowAdd)]
    linarith

theorem condProj_smul_eq_gt_eq_gt {a c x b : (Omega → Γ) → W.M.F} (ha : EqvIsUniformImp a) (hc : EqvIsUniformImp c) (hx : EqvIsUniformImp x) (hb : EqvIsUniformImp b)
    (hxb : EqvIsUniformImp fun E => x E ⊞₂ b E) (flat : Le c c) (h8 : Le x x) (le : Le x fun E => x E ⊞₂ b E)
    (neg : ∀ E, IsUniform E → x (fun ω => -E ω) = x E) (compl : ∀ E, IsUniform E → a E ⊞₂ c E = ofRV W E)
    (add : ∀ E, IsUniform E → inner_ (x E) (ofRV W E) ≤ inner_ (x E) (a E) + inner_ (x E) (c E))
    (field101 : ∀ E, IsUniform E → inner_ (b E) (ofRV W E) ≤ inner_ (b E) (c E)) (ϱ : ℝ≥0) {E E' : Omega → Γ} (hE : IsUniform (paired E E')) :
    condProj E ((x E' ⊞₂ ϱ • a E') ⊞₂ ((x fun ω => E ω + E' ω) ⊞₂ b fun ω => E ω + E' ω)) = x E := by
  obtain ⟨a', opposite2, x2, x3, x4⟩ := aux503 ha hc flat compl hE
  have u₁ := isUniform19 hE
  have powMulAddPowAdd := isUniform18 hE
  have h6 := indep12 (isUniform_paired_eq_gt_add2 hE)
  have ind₂ := indep12 (isUniform_paired_eq_gt_add hE)
  have u₃ := isUniform18 (isUniform_paired_eq_gt_add2 hE)
  set S : Omega → Γ := fun ω => E ω + E' ω with hS
  have x5 := (zeroZero_abs_dependsOnRV_and (X := W.M.F) E').1.smul ϱ _ (ha.eqv.dependsOnRV powMulAddPowAdd)
  have split : (x E' ⊞₂ ϱ • a E') ⊞₂ (x S ⊞₂ b S) = (x E' ⊞₂ (x S ⊞₂ b S)) ⊞₂ ϱ • a E' := by
    rw [eq70, (dist_eq_dist_and_eq ind₂.symm (hxb.inPolar _ u₃) (hxb.eqv.dependsOnRV u₃) (hx.eqv.dependsOnRV powMulAddPowAdd) x5).2, eq70 _ (x E')]
  have aux25 : MetricCone.Struct39 (a E') a' (x E' ⊞₂ (x S ⊞₂ b S)) := by
    rw [(dist_eq_dist_and_eq ind₂ (hx.inPolar _ powMulAddPowAdd) (hx.eqv.dependsOnRV powMulAddPowAdd) (hx.eqv.dependsOnRV u₃) (hb.eqv.dependsOnRV u₃)).2, eq70 (x E'),
      h8 E E' hE]
    exact MetricCone.Struct39.box opposite2
      (MetricCone.Struct39.box opposite2 (x2 _ (hx.eqv.dependsOnRV u₁)) (x3 _ (hx.eqv.dependsOnRV powMulAddPowAdd) (hx.inPolar _ powMulAddPowAdd) (add _ powMulAddPowAdd)))
      (x4 _ (hb.eqv.dependsOnRV u₃) (hb.inPolar _ u₃) (field101 _ u₃))
  have shift : x E' ⊞₂ (x S ⊞₂ b S) = x E ⊞₂ (x S ⊞₂ b S) := by
    have := le (fun ω => -E ω) S (isUniform17 (isUniform_paired_eq_gt_add2 hE) ((Equiv.neg Γ).prodCongr (Equiv.refl Γ)))
    simpa only [hS, neg_add_cancel_left, neg E u₁] using this
  have cone := zeroZero_abs_dependsOnRV_and (X := W.M.F) E
  rw [condProj, proj_eq_proj2 cone.1 cone.2 (z' := x E) fun v fn94 => ?_]
  · exact proj_eq3 (cone.1.isClosedConvex cone.2) (hx.eqv.dependsOnRV u₁)
  · rw [split, inner__eq_inner_, MetricCone.Struct39.inner__add_inner__inner_ (smul_zero2 opposite2 ϱ) (aux25.smul8 ϱ) ((x2 v fn94).smul8 ϱ), shift,
      inner__eq_inner_ v, inner__eq_inner_ v, inner__eq_zero8 (indep12 hE).symm ((ha.inPolar _ powMulAddPowAdd).smul ϱ) x5 fn94, add_zero, eq70,
      inner__eq_inner_3 h6.symm (hxb.inPolar _ u₃) (hxb.eqv.dependsOnRV u₃) (hx.eqv.dependsOnRV u₁) fn94]

end CoreLib.ModP.NSFintypeDecidableEq
