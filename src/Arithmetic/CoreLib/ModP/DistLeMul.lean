module

public import Arithmetic.CoreLib.ModP.AuxEqCondProjSmul
public import Arithmetic.CoreLib.ModP.IsUniformAndIndep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity NSLam

variable {Γ Δ Θ Λ : Type}
theorem dist_condProj_le {K : Type} [Field K] {W : FieldSystem K} (Z : Omega → Γ) (x : W.M.F) {δ : ℝ}
    (h : ∀ g : Ren, permute g Z = Z → dist (g • x) x ≤ δ) :
    dist x (condProj Z x) ≤ δ := by
  have : IsIsometricSMul (fn26 (Setoid.ker Z)) W.M.F := ⟨fun g => isometry_smul W.M.F g.1⟩
  obtain ⟨y, hy, hd⟩ := smul_eq_and_dist_le2 (G := fn26 (Setoid.ker Z)) x δ fun g => h g.1 (permute_eq_iff_mem.2 g.2)
  have fix : DependsOnRV Z y := fun g hg => hy ⟨g, permute_eq_iff_mem.1 hg⟩
  exact (dist_proj_le_dist ((zeroZero_abs_dependsOnRV_and Z).1.isClosedConvex (zeroZero_abs_dependsOnRV_and Z).2) x fix).trans (dist_comm x y ▸ hd)

namespace NSIsValid
theorem permute_eq3 {g : Ren} {Z : Omega → Γ} {V : Omega → Δ} (h : permute g Z = Z) (hV : FactorsThru V Z) : permute g V = V :=
  funext fun ω => hV _ _ (congrFun h ω)
theorem permute_inv_eq2 (g : Ren) (Z : Omega → Γ) : permute g (permute g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)
theorem permute_inv_permute_eq2 (g : Ren) (Z : Omega → Γ) : permute g⁻¹ (permute g Z) = Z := permute_inv_eq2 g⁻¹ Z
theorem permute_eq_gt_add [Fintype Γ] [AddCommGroup Γ] {E f : Omega → Γ} {Z : Omega → Δ} (hE : IsUniform E) (h : Indep E Z)
    (hf : FactorsThru f Z) : ∃ g : Ren, permute g E = (fun ω => E ω + f ω) ∧ permute g Z = Z := by
  obtain ⟨κ, hκ⟩ := eq_of_exists2 hf
  simpa only [Equiv.coe_addRight, ← hκ] using eq_and_eq13 hE h fun z => Equiv.addRight (κ z)
theorem permute_eq_gt_add_and_permute_eq [Fintype Γ] [AddCommGroup Γ] {E₁ E₂ f₁ f₂ : Omega → Γ} {Z : Omega → Δ} (hE : IsUniform (paired E₁ E₂))
    (h : Indep (paired E₁ E₂) Z) (h₁ : FactorsThru f₁ Z) (h₂ : FactorsThru f₂ Z) : ∃ g : Ren,
      permute g E₁ = (fun ω => E₁ ω + f₁ ω) ∧ permute g E₂ = (fun ω => E₂ ω + f₂ ω) ∧ permute g Z = Z := by
  obtain ⟨g, hg, eqGt5⟩ := permute_eq_gt_add hE h (factorsThru_paired4 h₁ h₂)
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω), eqGt5⟩
theorem permute_eq5 [Fintype Γ] {E E' : Omega → Γ} (h : IsUniform E) (h' : IsUniform E') : ∃ g : Ren, permute g E = E' :=
  conj' h.1 h'.1 (eqGt32 h h')
theorem isUniform_paired_eq_gt_add2 [Fintype Γ] [AddCommGroup Γ] {E E' : Omega → Γ} (h : IsUniform (paired E E')) :
    IsUniform fun ω => E ω + E' ω :=
  (shift (isUniform_paired_iff_isUniform.1 h).1 (isUniform_paired_iff_isUniform.1 h).2.2 (factorsThru3 _)).1
theorem indep6 {A : Omega → Γ} {B : Omega → Δ} {Z : Omega → Θ} (hAB : Indep A B) (h : Indep (paired A B) Z) :
    Indep A (paired B Z) :=
  indep4 (h.symm.eq520 hAB).2 (factorsThru_paired4 (factorsThru_paired _ _) (factorsThru_paired3 _ _))

variable {K : Type} [Field K] {W : FieldSystem K}
theorem eqv_smul [Fintype Γ] {x : (Omega → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E :=
  fun g E hE => by rw [smul_comm, h g E hE]
theorem dependsOnRV2 {Z : Omega → Γ} {x y : W.M.F} (hx : DependsOnRV Z x) (hy : DependsOnRV Z y) : DependsOnRV Z (x ⊞₂ y) :=
  (zeroZero_abs_dependsOnRV_and Z).1.box _ hx _ hy
theorem dependsOnRV_smul2 {Z : Omega → Γ} {x : W.M.F} (hx : DependsOnRV Z x) (c : ℝ≥0) : DependsOnRV Z (c • x) := (zeroZero_abs_dependsOnRV_and Z).1.smul c _ hx
theorem dependsOnRV_condProj (Z : Omega → Γ) (u : W.M.F) : DependsOnRV Z (condProj Z u) := proj_mem ((zeroZero_abs_dependsOnRV_and Z).1.isClosedConvex (zeroZero_abs_dependsOnRV_and Z).2) u
theorem dist_condProj_le_dist (Z : Omega → Γ) (u u' : W.M.F) : dist (condProj Z u) (condProj Z u') ≤ dist u u' := by
  simpa [condProj] using (lipschitzWith_one_proj ((zeroZero_abs_dependsOnRV_and Z).1.isClosedConvex (zeroZero_abs_dependsOnRV_and Z).2)).dist_le_mul u u'
theorem nrm_projAbs_le_nrm_projAbs (u u' : W.M.F) : nrm (projAbsRenSmul u) ≤ nrm (projAbsRenSmul u') + dist u u' := by
  have subLe : dist (projAbsRenSmul u) (projAbsRenSmul u') ≤ dist u u' := by
    simpa [projAbsRenSmul] using (lipschitzWith_one_proj (zeroZero_abs_renSmul_and.1.isClosedConvex zeroZero_abs_renSmul_and.2)).dist_le_mul u u'
  rw [nrm, nrm]
  linarith [dist_triangle (projAbsRenSmul u) (projAbsRenSmul u') 0]
theorem dist_le_dist (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by simpa using dist_dist2 x y x' y
theorem dist_le_dist3 (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by simpa using dist_dist2 x y x y'
theorem nrm_le_nrm_add_nrm (x y : W.M.F) : nrm (x ⊞₂ y) ≤ nrm x + nrm y := by simpa [nrm] using dist_dist2 x y 0 0
theorem dist_smul_condProj_le {g : Ren} {Z : Omega → Γ} (h : FactorsThru (permute g Z) Z) (h' : FactorsThru Z (permute g Z)) (u : W.M.F) :
    dist (g • condProj Z u) (condProj Z u) ≤ dist (g • u) u := by
  rw [smul_condProj_eq_condProj, condProj_eq_condProj h h']
  exact dist_condProj_le_dist Z _ _
theorem condProj_eq_condProj3 {Z : Omega → Γ} {V : Omega → Δ} {E : Omega → Θ} (h : Indep V Z) (hE : FactorsThru E Z) {u : W.M.F}
    (hu : DependsOnRV (paired V E) u) : condProj Z u = condProj E u := field138 (locAnd_paired h hE) hE hu

section Order
variable [Fintype Γ]
theorem dist_eq_dist4 {x y : (Omega → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : Omega → Γ} (hE : IsUniform E) (i1 : IsUniform E') :
    dist (x E') (y E') = dist (x E) (y E) := by
  obtain ⟨g, rfl⟩ := permute_eq5 hE i1
  rw [← hx g E hE, ← hy g E hE, _root_.dist_smul]
variable [AddCommGroup Γ]
theorem isUniform8 {δ : ℝ} {x y : (Omega → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : Omega → Γ}
    (hE : IsUniform (paired E E')) (h : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : IsUniformPairedImp δ x y := by
  intro E₁ E₁' x2
  obtain ⟨g, hg⟩ := permute_eq5 hE x2
  obtain rfl : permute g E = E₁ := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : permute g E' = E₁' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  obtain ⟨u, u', -⟩ := isUniform_paired_iff_isUniform.1 hE
  have sum : g • x (fun ω => E ω + E' ω) = x fun ω => permute g E ω + permute g E' ω := hx g _ (isUniform_paired_eq_gt_add2 hE)
  rwa [← sum, ← hx g E u, ← hy g E' u', ← smulEqSmul, ← smulEqSmul, _root_.dist_smul]
theorem isUniform_permute_smul {δ : ℝ} {x : (Omega → Γ) → W.M.F} (hx : Eqv x) {Z : Omega → Δ} {f : Δ → Γ} {y : W.M.F}
    (h : IsUniformImpIndep δ x Z f y) (g : Ren) : IsUniformImpIndep δ x (permute g Z) f (g • y) := by
  intro E hE hi
  have i1 := hE.permute g⁻¹
  have hi' : Indep (permute g⁻¹ E) Z := permute_inv_permute_eq2 g Z ▸ hi.permute g⁻¹
  have sum : g • x (fun ω => permute g⁻¹ E ω + f (Z ω)) = x fun ω => permute g (permute g⁻¹ E) ω + f (permute g Z ω) :=
    hx g _ (shift (f := f ∘ Z) i1 hi' fun _ _ e => congrArg f e).1
  have := h _ i1 hi'
  rwa [← _root_.dist_smul g, smulEqSmul, smulEqSmul, sum, hx g _ i1, permute_inv_eq2] at this

variable [W.IsDense]
theorem dist_le_mul_add2 {δ τ : ℝ} {x : (Omega → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : IsUniformPairedImp δ x fun E => ϱ • ofRV W E) {E E' : Omega → Γ} (hE : IsUniform E) (i1 : IsUniform E')
    (hτ : prOf (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) := by
  have loc : Loc fun ω => E ω - E' ω := (hE.1.paired i1.1).aux405 (by tac4)
  have field119 := le_binEntropy_prOf_eq loc 0
  simp only [sub_ne_zero] at field119
  have h0 := zero_le_prOf2 fun ω => E ω ≠ E' ω
  have mono : Real.binEntropy (prOf fun ω => E ω ≠ E' ω) ≤ Real.binEntropy τ :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans hτ, by linarith⟩ hτ
  refine (Struct19 hx h hE i1).trans ?_
  have := Real.log_natCast_nonneg (Fintype.card Γ)
  gcongr
  refine field119.trans ?_
  gcongr
theorem nrm_le_sqrt_log {x : (Omega → Γ) → W.M.F} (hx : EqvIsUniformImp x) (h : Le x (ofRV W)) {E : Omega → Γ} (hE : IsUniform E) :
    nrm (x E) ≤ √(Real.log (Fintype.card Γ)) := by
  have := nrm_le_nrm_add hx.eqv eqvIs_ofRV_omega_imp (le_iff_le3.1 h) hE
  rw [(inPolar_iff_projAbs_eq _).1 (hx.inPolar E hE), nrm_zero_eq_zero, add_zero, add_zero] at this
  rwa [← hE.H, ← nrm_ofRV_pow_eq (W := W) hE.1, Real.sqrt_sq (zero_le_nrm _)]
end Order

def LeOneDiv (Γ : Type) [Fintype Γ] (τ κ : ℝ) : Prop :=
  τ ≤ 1 / 2 ∧ 4 * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) ≤ κ

variable [W.IsDense]
theorem LeOneDiv.imp2 [Fintype Γ] [AddCommGroup Γ] {τ κ δ : ℝ} (hF : LeOneDiv Γ τ κ) {x : (Omega → Γ) → W.M.F} (hx : Eqv x)
    {ϱ : ℝ≥0} (h : IsUniformPairedImp δ x fun E => ϱ • ofRV W E) {E E' : Omega → Γ} (hE : IsUniform E) (i1 : IsUniform E')
    (hτ : prOf (fun ω => E ω ≠ E' ω) ≤ τ) : dist (x E) (x E') ≤ 2 * δ + ϱ * κ := by
  refine (dist_le_mul_add2 hx h hE i1 hτ hF.1).trans ?_
  rw [mul_comm 4, mul_assoc]
  gcongr
  exact hF.2
theorem LeOneDiv.dist_le_mul5 [Fintype Γ] [AddCommGroup Γ] {τ κ : ℝ} (hF : LeOneDiv Γ τ κ) {x : (Omega → Γ) → W.M.F} (hx : Eqv x)
    {ϱ : ℝ≥0} (h : Le x fun E => ϱ • ofRV W E) {E E' : Omega → Γ} (hE : IsUniform E) (i1 : IsUniform E')
    (hτ : prOf (fun ω => E ω ≠ E' ω) ≤ τ) : dist (x E) (x E') ≤ ϱ * κ := by
  simpa using hF.imp2 hx (le_iff_le3.1 h) hE i1 hτ

theorem eq504 {A : Omega → Γ} {B : Omega → Δ} {Z : Omega → Θ} (hAB : Indep A B) (h : Indep (paired A B) Z)
    {a b c d : W.M.F} (field57 : InPolar a) (fa : DependsOnRV A a) (nb : InPolar b) (fb : DependsOnRV B b) (d4 : DependsOnRV Z c) (fd : DependsOnRV Z d) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (b ⊞₂ d) ⊞₂ (a ⊞₂ c) := by
  have arg50 : Indep B (paired A Z) := indep6 hAB.symm (indep7 h (factorsThru_paired4 (factorsThru_paired _ _) (factorsThru_paired3 _ _)))
  have d5 : DependsOnRV (paired A Z) a := fa.mono (factorsThru_paired3 _ _)
  have up : ∀ {u : W.M.F}, DependsOnRV Z u → DependsOnRV (paired A Z) u := fun hu => hu.mono (factorsThru_paired _ _)
  calc (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = b ⊞₂ (a ⊞₂ (c ⊞₂ d)) := by
        rw [eq70 a b, (dist_eq_dist_and_eq arg50 nb fb d5 (up (dependsOnRV2 d4 fd))).2]
    _ = b ⊞₂ (d ⊞₂ (a ⊞₂ c)) := by
        rw [(dist_eq_dist_and_eq (indep7 h (factorsThru_paired3 _ _)) field57 fa d4 fd).2, eq70 _ d]
    _ = (b ⊞₂ d) ⊞₂ (a ⊞₂ c) := (dist_eq_dist_and_eq arg50 nb fb (up fd) (dependsOnRV2 d5 (up d4))).2
theorem condProj_paired_eq_condProj3 {A : Omega → Γ} {B : Omega → Δ} {Z : Omega → Θ} {C : Omega → Λ} (hAB : Indep A B) (h : Indep (paired A B) Z)
    (hC : FactorsThru C Z) {a b u : W.M.F} (field57 : InPolar a) (fa : DependsOnRV A a) (nb : InPolar b) (fb : DependsOnRV B b) (hu : DependsOnRV Z u) :
    condProj (paired A C) ((a ⊞₂ b) ⊞₂ u) = a ⊞₂ condProj C u := by
  have iA := indep6 hAB h
  rw [← (dist_eq_dist_and_eq iA field57 fa (fb.mono (factorsThru_paired3 _ _)) (hu.mono (factorsThru_paired _ _))).2]
  exact condProj_paired_eq_condProj2 iA (indep7 h (factorsThru_paired _ _)) hC field57 fa nb fb hu

end NSIsValid
end CoreLib.ModP
