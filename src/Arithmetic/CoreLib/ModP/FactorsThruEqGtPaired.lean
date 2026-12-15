module

public import Arithmetic.CoreLib.ModP.ZeroLtLamInvAnd

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.FintypeZeroIsValidImp
open MetricCone

section Vars
variable {q : ℕ} [NeZero q] {Θ Γ : Type} {X : Omega → ZMod q} {Z : Omega → Θ}

theorem isUniform_eq_gt_and_indep_eq_gt (hX : IsUniform X) (hi : Indep X Z) (f : Θ → ℤ) :
    IsUniform (fn210 X fun ω => f (Z ω)) ∧ Indep (fn210 X fun ω => f (Z ω)) Z :=
  hi.eq_gt hX fun c => Equiv.addRight (f c : ZMod q)

omit [NeZero q] in
theorem factorsThru_eq_gt_paired (f : Θ → ℤ) : FactorsThru (fn210 X fun ω => f (Z ω)) (paired X Z) := fun _ _ e => by
  simp only [fn210, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

theorem factorsThru_paired3 {A : Omega → Γ} : FactorsThru A (paired A Z) := fun _ _ e => (Prod.mk.inj e).1
theorem factorsThru_paired {A : Omega → Γ} : FactorsThru Z (paired A Z) := fun _ _ e => (Prod.mk.inj e).2
theorem factorsThru3 : FactorsThru Z Z := fun _ _ e => e
end Vars

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstants2 W n lam η}
  {q : ℕ} [NeZero q] {j : ℕ} {δ : ℝ} {yo : (Omega → ZMod q) → W.M.F} {Θ : Type} {X : Omega → ZMod q} {Z : Omega → Θ}

theorem dist_smul_upperEnd_lam_smul_ofRV_eq (h : Struct49 T j δ yo) (hX : IsUniform X) (hi : Indep X Z) {X' : Omega → ZMod q} (hX' : IsUniform X')
    (hi' : Indep X' (paired X Z)) {g : Ren} (permuteCoordOfFieldEqCoordOf : permute g X = fun ω => X ω + X' ω) (h6 : permute g X' = X') (h8 : permute g Z = Z)
    (f : Θ → ℤ) {y : W.M.F} (hy : DependsOnRV Z y) :
    dist (g • (upperEndToNNRealDefToNNGe η lam • ofRV W X' ⊞₂ (yo (fn210 X fun ω => f (Z ω)) ⊞₂ y)))
      (upperEndToNNRealDefToNNGe η lam • ofRV W X' ⊞₂ (yo (fn210 X fun ω => f (Z ω)) ⊞₂ y)) ≤ δ := by
  obtain ⟨hV, -⟩ := isUniform_eq_gt_and_indep_eq_gt hX hi f
  have d4 : DependsOnRV X' (upperEndToNNRealDefToNNGe η lam • ofRV W X') := dependsOnRV_smul2 (dependsOnRV_ofRV hX'.1) _
  have one3 : permute g (fn210 X fun ω => f (Z ω)) = fun ω => (fn210 X fun ω => f (Z ω)) ω + X' ω := funext fun ω => by
    have e₁ : X (g.1.symm ω) = X ω + X' ω := congrFun permuteCoordOfFieldEqCoordOf ω
    have e₂ : Z (g.1.symm ω) = Z ω := congrFun h8 ω
    simp only [fn210, Function.comp, e₁, e₂, add_right_comm]
  rw [(dist_eq_dist_and_eq hi' ((inPolar_ofRV3 hX'.1).smul _) d4 ((h.eqv.dependsOnRV hV).mono (factorsThru_eq_gt_paired f)) (hy.mono factorsThru_paired)).2,
    smulEqSmul, smulEqSmul, d4 g h6, hy g h8, h.eqv g _ hV, one3]
  refine (dist_dist2 _ _ _ _).trans ?_
  rw [dist_self, add_zero, eq70, eq70 _ (yo (fn210 _ _))]
  exact h.up _ _ (isUniform_paired_iff_isUniform.2 ⟨hV, hX', (hi'.mono factorsThru3 (factorsThru_eq_gt_paired f)).symm⟩)

theorem isUniform_add_mul_add_existsRen_condProj_eq (h : Struct49 T j δ yo) (hX : IsUniform X) (hi : Indep X Z) {ι : Type} [Fintype ι] (f : ι → Θ → ℤ) {y : W.M.F}
    (hy : DependsOnRV Z y) {L : ValLatticeTotalOfEq W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} {ϑ R τ D : ℝ} {u : W.M.F}
    (hu : DependsOnRV (paired X Z) u) (hs : Pred54 L ν ϑ R τ D (paired X Z) (fun i => yo (fn210 X fun ω => f i (Z ω)) ⊞₂ y) u)
    {a : ℝ≥0} (ha : (upperEndToNNRealDefToNNGe η lam : ℝ) * a ≤ R) (hτ : τ ≤ 3)
    (clip : ∀ X' : Omega → ZMod q, IsUniform X' → upperEndToNNRealDefToNNGe η lam * dist (ofRV W X') ((ofRV W X').aux11 a) ≤ τ) :
    IsUniformPairedImp (δ + 2 * τ + D) (existsRenPermute X (condProj X u)) fun X => upperEndToNNRealDefToNNGe η lam • ofRV W X := by
  obtain ⟨X', hX', hi'⟩ := isUniform_and_indep_of_exists_omega (ZMod q) (hX.1.paired hi.2.1)
  obtain ⟨g, permuteCoordOfFieldEqCoordOf, h8⟩ := eq_and_eq13 hX (hi'.eq520 hi).2 fun c => Equiv.addRight c.1
  have h6 : permute g X' = X' := congrArg (Prod.fst ∘ ·) h8
  set x := upperEndToNNRealDefToNNGe η lam • ofRV W X'
  set field112 := upperEndToNNRealDefToNNGe η lam • (ofRV W X').aux11 a
  have inPolar : InPolar x := (inPolar_ofRV3 hX'.1).smul _
  have fix : DependsOnRV X' x := dependsOnRV_smul2 (dependsOnRV_ofRV hX'.1) _
  have range : StepSubEq field112 R := ((stepSub_aux a _).smul _).mono ha
  have imp2 : dist field112 x ≤ τ := by rw [MetricCone.dist_smul_eq_mul_dist, dist_comm]; exact clip X' hX'
  have one3 := hs X' (fun _ => x) (fun _ => field112) x (L.pushforwardMonoSub field112) g (δ + 2 * τ) hX' hi' (fun _ => ⟨inPolar, fix, range, imp2⟩)
    inPolar fix ((L.stepSub_pushforwardDef_iff_stepSub 0).1 (by rwa [L.pushforwardDef_pushforwardMono_eq])) (by simp [L.integralStep_pushforwardMono_eq_zero]) (by simp [L.integralStep_pushforwardMono_eq_zero])
    (fun _ => by rw [L.pushforwardDef_pushforwardMono_eq]; linarith) (by rw [L.pushforwardDef_pushforwardMono_eq]; linarith) fun i => by
      have h9 := dist_dist2 field112 (yo (fn210 X fun ω => f i (Z ω)) ⊞₂ y) x (yo (fn210 X fun ω => f i (Z ω)) ⊞₂ y)
      rw [dist_self] at h9
      linarith [dist_smul_le_dist g (field112 ⊞₂ (yo (fn210 X fun ω => f i (Z ω)) ⊞₂ y)) (x ⊞₂ (yo (fn210 X fun ω => f i (Z ω)) ⊞₂ y)),
        dist_smul_upperEnd_lam_smul_ofRV_eq h hX hi hX' hi' permuteCoordOfFieldEqCoordOf h6 (congrArg (Prod.snd ∘ ·) h8) (f i) hy]
  have h10 : permute g (paired X' X) = paired X' fun ω => X ω + X' ω :=
    funext fun ω => Prod.ext (congrFun h6 ω) (congrFun permuteCoordOfFieldEqCoordOf ω)
  have proj := (dist_smul_condProj_le_dist_smul (g := g) (Z := paired X' X) (h10 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (congrArg _ e₁.symm)))) (h10 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (congrArg₂ _ e₂ e₁)) (x ⊞₂ u)).trans one3
  obtain ⟨eqv, self⟩ := eqv_existsRen_and_existsRen hX (dependsOnRV_condProj X u)
  rw [condProj_paired_eq_condProj hi' factorsThru_paired3 inPolar fix hu, smulEqSmul, fix g h6, ← self, eqv g X hX, permuteCoordOfFieldEqCoordOf, eq70, eq70 x] at proj
  exact isUniform8 eqv (fun g E hE => by rw [smul_comm, smul_ofRV_eq_ofRV g hE.1])
    (isUniform_paired_iff_isUniform.2 ⟨hX, hX', (hi'.mono factorsThru3 factorsThru_paired3).symm⟩) proj

end CoreLib.ModP.FintypeZeroIsValidImp
