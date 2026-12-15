module

public import Arithmetic.CoreLib.ModP.DistLeMulAddMulSqrtBinEntropy
public import Arithmetic.CoreLib.ModP.IsUniformAndIndep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSLam
open MetricCone

variable {K : Type} [Field K] {W : FieldSystem K} {Γ Δ Θ : Type}

theorem dist_le_dist (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by simpa using dist_dist2 x y x y'
theorem dist_le_dist3 (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by simpa using dist_dist2 x y x' y
theorem nrm_le_nrm_add_nrm (x y : W.M.F) : nrm (x ⊞₂ y) ≤ nrm x + nrm y := by simpa [nrm] using dist_dist2 x y 0 0
theorem isClosedConvex3 (Z : Omega → Γ) : Convexity.IsClosedConvex {y : W.M.F | DependsOnRV Z y} := (zeroZero_abs_dependsOnRV_and Z).1.isClosedConvex (zeroZero_abs_dependsOnRV_and Z).2
theorem dist_condProj_le_dist (Z : Omega → Γ) (u u' : W.M.F) : dist (condProj Z u) (condProj Z u') ≤ dist u u' := by
  simpa [condProj] using (Convexity.lipschitzWith_one_proj (isClosedConvex3 Z)).dist_le_mul u u'
theorem dependsOnRV_condProj (Z : Omega → Γ) (u : W.M.F) : DependsOnRV Z (condProj Z u) := Convexity.proj_mem (isClosedConvex3 Z) u
theorem condProj_eq2 {Z : Omega → Γ} {u : W.M.F} (h : DependsOnRV Z u) : condProj Z u = u := Convexity.proj_eq3 (isClosedConvex3 Z) h
theorem dist_condProj_le_nrm (Z : Omega → Γ) (u : W.M.F) : dist u (condProj Z u) ≤ nrm u :=
  Convexity.dist_proj_le_dist (isClosedConvex3 Z) u (zeroZero_abs_dependsOnRV_and Z).1.zero
theorem nrm_projAbs_le_nrm_projAbs (u u' : W.M.F) : nrm (projAbsRenSmul u) ≤ nrm (projAbsRenSmul u') + dist u u' := by
  have subLe : dist (projAbsRenSmul u) (projAbsRenSmul u') ≤ dist u u' := by
    simpa [projAbsRenSmul] using (Convexity.lipschitzWith_one_proj (zeroZero_abs_renSmul_and.1.isClosedConvex zeroZero_abs_renSmul_and.2)).dist_le_mul u u'
  have := dist_triangle (projAbsRenSmul u) (projAbsRenSmul u') 0
  unfold nrm
  linarith
theorem dependsOnRV2 {Z : Omega → Γ} {x y : W.M.F} (hx : DependsOnRV Z x) (hy : DependsOnRV Z y) : DependsOnRV Z (x ⊞₂ y) :=
  (zeroZero_abs_dependsOnRV_and Z).1.box x hx y hy
theorem dependsOnRV_smul2 {Z : Omega → Γ} {x : W.M.F} (hx : DependsOnRV Z x) (c : ℝ≥0) : DependsOnRV Z (c • x) := (zeroZero_abs_dependsOnRV_and Z).1.smul c x hx
theorem dependsOnRV_smul [Fintype Γ] {x : (Omega → Γ) → W.M.F} (h : Eqv x) {E : Omega → Γ} (hE : IsUniform E) {Z : Omega → Δ}
    (eqGt5 : FactorsThru E Z) (c : ℝ≥0) : DependsOnRV Z (c • x E) := dependsOnRV_smul2 ((h.dependsOnRV hE).mono eqGt5) c
theorem eqv_smul [Fintype Γ] {x : (Omega → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E :=
  fun g E hE => by rw [smul_comm, h g E hE]
theorem isUniform_zero_eq_gt_one_ge_zero [Fintype Γ] [AddCommGroup Γ] {x : (Omega → Γ) → W.M.F} (h : Le x (ofRV W)) :
    IsUniformPairedImp 0 x fun E => (1 : ℝ≥0) • ofRV W E := by simpa only [one_smul] using le_iff_le3.1 h

theorem condProj_eq_condProj2 {A : Omega → Γ} {B : Omega → Δ} {E : Omega → Θ} (h : Indep B A) (hE : FactorsThru E A) {u : W.M.F}
    (hu : DependsOnRV (paired B E) u) : condProj A u = condProj E u := field138 (locAnd_paired h hE) hE hu

def pow2 (s : Sc) : ℝ := √(Real.binEntropy (s.J⁻¹ ^ 3) + s.J⁻¹ ^ 3 * s.J)
theorem zero_le_pow2 (s : Sc) : 0 ≤ pow2 s := Real.sqrt_nonneg _
theorem inv_pow_le_one {s : Sc} (tendstoAtTop : 2 ≤ s.J) : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
  calc s.J⁻¹ ^ 3 ≤ (2 : ℝ)⁻¹ ^ 3 := by gcongr
    _ ≤ 1 / 2 := by norm_num
theorem dist_ofRV_le_mul {s : Sc} (tendstoAtTop : 2 ≤ s.J) {Z Z' : Omega → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ}
    (hN : (Set.range Z).ncard ≤ N) (hN' : (Set.range Z').ncard ≤ N) (hl : Real.log N ≤ s.J)
    (hpr : prOf (fun ω => Z ω ≠ Z' ω) ≤ s.J⁻¹ ^ 3) : dist (ofRV W Z) (ofRV W Z') ≤ 2 * pow2 s := by
  have fn230 := inv_pow_le_one tendstoAtTop
  have field119 : ∀ τ : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → √(Real.binEntropy τ + τ * Real.log N) ≤ pow2 s := fun τ h0 hτ => by
    refine Real.sqrt_le_sqrt (add_le_add ?_ (mul_le_mul hτ hl (Real.log_natCast_nonneg N) (h0.trans hτ)))
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans hτ, by linarith⟩ hτ
  have swap : H (paired Z Z') ≤ H (paired Z' Z) := le199 (h'.paired h) (factorsThru_paired4 (factorsThru_paired _ _) (factorsThru_paired3 _ _))
  have e₁ := (Real.sqrt_le_sqrt (paired_sub_le_binEntropy h h' hN)).trans (field119 _ (zero_le_prOf2 _) hpr)
  have e₂ := (Real.sqrt_le_sqrt ((sub_le_sub_right swap _).trans (paired_sub_le_binEntropy h' h hN'))).trans
    (field119 _ (zero_le_prOf2 _) (prOf_eq_gt_ne2 Z Z' ▸ hpr))
  linarith [dist_ofRV_le_sqrt (W := W) h h']

section Res
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] [Fintype Γ] [AddCommGroup Γ] {s : Sc}
  (tendstoAtTop : 2 ≤ s.J) (hl : Real.log (Fintype.card Γ) ≤ s.J) {δ : ℝ} {x : (Omega → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
  (h : IsUniformPairedImp δ x fun E => ϱ • ofRV W E)
include tendstoAtTop hl hx h
theorem imp2 {E E' : Omega → Γ} (hE : IsUniform E) (h6 : IsUniform E') (hpr : prOf (fun ω => E ω ≠ E' ω) ≤ s.J⁻¹ ^ 3) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * pow2 s := by
  refine (dist_le_mul_add_mul_sqrt_binEntropy hx h hE h6 hpr (inv_pow_le_one tendstoAtTop)).trans ?_
  have : 0 < s.J := by linarith
  unfold pow2
  gcongr
theorem dist_condProj_le_mul {E f : Omega → Γ} {V : Omega → Δ} (hE : IsUniform E) (hV : Loc V) (hf : FactorsThru f V) {τ : ℝ}
    (hpr : prOf (fun ω => E ω ≠ f ω) ≤ τ) (hτ : τ + τ ≤ s.J⁻¹ ^ 3) :
    dist (x E) (condProj V (x E)) ≤ 2 * δ + 4 * ϱ * pow2 s := by
  refine dist_condProj_le V (x E) fun g hg => ?_
  have one3 : prOf (fun ω => permute g E ω ≠ f ω) ≤ τ := by
    have loc : Loc fun ω => E ω ≠ f ω := (hE.1.paired (hV.aux405 hf)).comp fun a => a.1 ≠ a.2
    refine le_trans (le_of_eq ?_) ((prOf_permute_eq_prOf g loc).trans_le hpr)
    exact prOf_eq_prOf2 fun ω => by rw [hf ω (g.1.symm ω) (congrFun hg ω).symm]; rfl
  rw [hx g E hE]
  refine imp2 tendstoAtTop hl hx h (hE.permute g) hE ((prOf_le_prOf_add_prOf one3 hpr fun ω h₁ h₂ => ?_).trans hτ)
  exact not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)
end Res

variable [W.IsDense]
theorem eq504 {Z : Omega → Γ} {Z' : Omega → Δ} (h : Indep Z Z') {a y b : W.M.F} (hN : InPolar a) (ha : DependsOnRV Z a)
    (hy : DependsOnRV Z' y) (hb : DependsOnRV Z' b) : a ⊞₂ (y ⊞₂ b) = y ⊞₂ (a ⊞₂ b) := by
  rw [eq70 y b, (dist_eq_dist_and_eq h hN ha hb hy).2, eq70]
theorem dist_condProj_paired_condProj {Γ' : Type} {Z₁ : Omega → Γ'} {Z₂ : Omega → Θ} (h : Indep Z₁ Z₂) {Z : Omega → Γ} {E : Omega → Δ} (eqGt5 : FactorsThru Z Z₁)
    (hE : FactorsThru E Z₂) {x y : W.M.F} (hx : DependsOnRV Z₁ x) (hy : DependsOnRV Z₂ y) (hN : InPolar x) (hN₀ : InPolar (condProj Z x)) {D ν : ℝ}
    (hD : nrm x ≤ D) (hν : nrm (projAbsRenSmul (condProj E y)) ≤ ν) :
    dist (condProj (paired Z E) (x ⊞₂ y)) (condProj Z x ⊞₂ condProj E y) ≤ √(2 * D * ν) := by
  refine Real.le_sqrt_of_sq_le ((dist_condProj_paired_condProj_pow_le_mul h eqGt5 hE hx hy hN hN₀).trans ?_)
  have := (dist_condProj_le_nrm Z x).trans hD
  have := (zero_le_nrm x).trans hD
  have := zero_le_nrm (projAbsRenSmul (condProj E y))
  gcongr

end CoreLib.ModP.NSLam
