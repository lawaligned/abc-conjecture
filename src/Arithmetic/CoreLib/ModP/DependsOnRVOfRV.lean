module

public import Arithmetic.CoreLib.ModP.OfRV
import Arithmetic.CoreLib.RFiltration.TendstoEqGtDistAuxAtTopZero
import Arithmetic.CoreLib.NeZeroImp.ToOrderIsoMoveSymm

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {K : Type} [Field K] {W : FieldSystem K} {Γ Δ : Type}

theorem Loc.aux258 {Z : Omega → Γ} (h : Loc Z) : ∃ I, VarT.Supported (Setoid.ker Z) I :=
  h.imp fun _ => dependsOn_set_coordIdx_iff.1
theorem ker_le_ker {Z : Omega → Γ} {Z' : Omega → Δ} (h : FactorsThru Z' Z) : Setoid.ker Z ≤ Setoid.ker Z' :=
  fun _ _ e => h _ _ e
theorem ker_paired_eq_ker (Z : Omega → Γ) (Z' : Omega → Δ) : Setoid.ker (paired Z Z') = Setoid.ker Z ⊓ Setoid.ker Z' :=
  Setoid.ext fun _ _ => Prod.ext_iff
theorem entropy_ker_eq {Z : Omega → Γ} {I : Finset CoordIdx} (h : VarT.Supported (Setoid.ker Z) I) : entropy I (Setoid.ker Z) = H Z :=
  (eq_entropy_ker (dependsOn_set_coordIdx_iff.2 h)).symm
theorem smul_eq_move_one (g : Ren) {x : VarPath CoordIdx} (h : x.IsTame) : g • W.F x = W.F (x.move g.1) := W.eqEq_eq_move_one g h

theorem ker_isTame {Z : Omega → Γ} (h : Loc Z) : (VarPath.F (Setoid.ker Z)).IsTame := h.aux258.imp fun _ => VarPath.tame4
theorem smul_ofRV_eq_ofRV (g : Ren) {Z : Omega → Γ} (h : Loc Z) : g • ofRV W Z = ofRV W (permute g Z) := by
  rw [ofRV, ofRV, smul_eq_move_one g (ker_isTame h), VarPath.move_eq2, ker_permute_eq_move]
theorem ofRV_eq_ofRV3 {Z : Omega → Γ} {Z' : Omega → Δ} (h : FactorsThru Z Z') (h' : FactorsThru Z' Z) : ofRV W Z = ofRV W Z' := by
  rw [ofRV, ofRV, le_antisymm (ker_le_ker h') (ker_le_ker h)]
theorem dependsOnRV_ofRV {Z : Omega → Γ} (h : Loc Z) : DependsOnRV Z (ofRV W Z) := fun g hg => by rw [smul_ofRV_eq_ofRV g h, hg]
theorem eqv_ofRV_omega_imp [Fintype Γ] : Eqv (ofRV W : (Omega → Γ) → W.M.F) := fun g _ hE => smul_ofRV_eq_ofRV g hE.1
theorem ofRV_eq_gt_eq (c : Γ) : ofRV W (fun _ => c) = 0 := by
  rw [ofRV, show Setoid.ker (fun _ : Omega => c) = ⊤ from top_le_iff.1 fun _ _ _ => rfl]
  exact W.zero_eq_zero
private theorem ker_norm_pow_eq {Z : Omega → Γ} (h : Loc Z) : (VarPath.F (Setoid.ker Z)).norm ^ 2 = H Z := by
  obtain ⟨I, hI⟩ := h.aux258
  rw [(VarPath.tame4 hI).norm_pow_eq_innerOn, (VarPath.tameAnd_and_innerOn_eq hI le_rfl).2, entropy_ker_eq hI]
theorem ofRV_lawOn_eq_gaussianReal {Z : Omega → Γ} (h : Loc Z) : (ofRV W Z).lawOn = ProbabilityTheory.gaussianReal 0 (H Z).toNNReal := by
  refine RFiltration.lawOn_eq _ fun a => ?_
  have map := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) (VarPath.F (Setoid.ker Z)).norm
  rw [mul_zero, mul_one] at map
  rw [ofRV, FinSystem.eq_dimOf, W.dimOf_step_eq_gaussianReal_norm (ker_isTame h), gaussianRealZeroOneRealAbs, ← ker_norm_pow_eq h, Real.toNNReal_of_nonneg (sq_nonneg _),
    ← map, map_measureReal_apply (by fun_prop) measurableSet_Ici]
  rfl
theorem nrm_ofRV_pow_eq {Z : Omega → Γ} (h : Loc Z) : nrm (ofRV W Z) ^ 2 = H Z := by
  rw [ofRV, (W.average_eq_zero_eq (ker_isTame h)).2, ker_norm_pow_eq h]
theorem inner__ofRV_eq {Z : Omega → Γ} {Z' : Omega → Δ} (h : Loc Z) (h' : FactorsThru Z' Z) :
    inner_ (ofRV W Z) (ofRV W Z') = H Z' := by
  obtain ⟨I, hI⟩ := h.aux258
  have chain := VarPath.tameAnd_and_innerOn_eq hI (ker_le_ker h')
  rw [ofRV, ofRV, W.inner__eq_innerOn chain.1, chain.2, entropy_ker_eq (hI.trans (ker_le_ker h'))]
theorem dist_ofRV_pow_eq {Z : Omega → Γ} {Z' : Omega → Δ} (h : Loc Z) (h' : FactorsThru Z' Z) :
    dist (ofRV W Z) (ofRV W Z') ^ 2 = H Z - H Z' := by
  rw [dist_pow_eq_pow_add, nrm_ofRV_pow_eq h, nrm_ofRV_pow_eq (h.aux405 h'), inner__ofRV_eq h h']
  ring
theorem dist_ofRV_le_sqrt {Z : Omega → Γ} {Z' : Omega → Δ} (h : Loc Z) (h' : Loc Z') :
    dist (ofRV W Z) (ofRV W Z') ≤ √(H (paired Z Z') - H Z') + √(H (paired Z Z') - H Z) := by
  obtain ⟨I, hI⟩ := (h.paired h').aux258
  have h₁ : VarT.Supported (Setoid.ker Z) I := hI.trans ((ker_paired_eq_ker Z Z').le.trans inf_le_left)
  have h₂ : VarT.Supported (Setoid.ker Z') I := hI.trans ((ker_paired_eq_ker Z Z').le.trans inf_le_right)
  rw [← entropy_ker_eq hI, ← entropy_ker_eq h₁, ← entropy_ker_eq h₂, ker_paired_eq_ker]
  exact W.dist_le_sqrt h₁ h₂
theorem ofRV_paired_eq_ofRV {Z : Omega → Γ} {Z' : Omega → Δ} (h : Indep Z Z') :
    ofRV W (paired Z Z') = ofRV W Z ⊞₂ ofRV W Z' ∧ inner_ (ofRV W Z) (ofRV W Z') = 0 := by
  have loc := h.1.paired h.2.1
  obtain ⟨I, hI⟩ := loc.aux258
  have h₁ : VarT.Supported (Setoid.ker Z) I := hI.trans ((ker_paired_eq_ker Z Z').le.trans inf_le_left)
  have h₂ : VarT.Supported (Setoid.ker Z') I := hI.trans ((ker_paired_eq_ker Z Z').le.trans inf_le_right)
  have neImpImp : inner_ (ofRV W Z) (ofRV W Z') = 0 := by
    have sq : dist (ofRV W Z) (ofRV W Z') ^ 2 = _ := W.dist_pow_eq_mul_entropy_sub_entropy h₁ h₂
      (.inr (.inr (by rw [← ker_paired_eq_ker, entropy_ker_eq hI, entropy_ker_eq h₁, entropy_ker_eq h₂, h.H])))
    rw [← ker_paired_eq_ker, entropy_ker_eq hI, entropy_ker_eq h₁, entropy_ker_eq h₂, h.H, dist_pow_eq_pow_add, nrm_ofRV_pow_eq h.1, nrm_ofRV_pow_eq h.2.1] at sq
    linarith
  have sum : nrm (ofRV W Z ⊞₂ ofRV W Z') ^ 2 = H Z + H Z' := by
    rw [nrm_pow_eq_nrm_pow_add_nrm, nrm_ofRV_pow_eq h.1, nrm_ofRV_pow_eq h.2.1, neImpImp, mul_zero, add_zero]
  refine ⟨eq298 ((sq_le_sq₀ (zero_le_nrm _) (zero_le_nrm _)).1 ?_) ?_, neImpImp⟩
  · rw [sum, nrm_ofRV_pow_eq loc, h.H]
  · rw [sum, inner__ofRV_eq loc fun _ _ e => congrArg Prod.fst e, inner__ofRV_eq loc fun _ _ e => congrArg Prod.snd e]

theorem smul_lawOn_eq_lawOn (g : Ren) (y : W.M.F) : (g • y).lawOn = y.lawOn ∧ (g • y).average = y.average :=
  ⟨RFiltration.pushforward_lawOn_eq_lawOn _ (W.fintypeSubDimOf g Unit) (W.act.hom g).app_top_eq_top y, W.eqEq_average_eq_average g y⟩
theorem pred_smul5 (g : Ren) {n n' y : W.M.F} (h : RFiltration.Pred64 n n' y) : RFiltration.Pred64 (g • n) (g • n') (g • y) := fun a => by
  have ind : RFiltration.indic ((g • y).step a) = g • RFiltration.indic (y.step a) :=
    (RFiltration.pushforward_indic_eq_indic _ (W.fintypeSubDimOf g Unit) (W.act.hom g).app_top_eq_top _).symm
  rw [RFiltration.Pred37, ind, inner_SmulEqInner_, inner_SmulEqInner_]
  exact h a
theorem opposite_smul (g : Ren) {n n' : W.M.F} (h : RFiltration.Opposite n n') : RFiltration.Opposite (g • n) (g • n') := by
  rw [RFiltration.Opposite, ← smulEqSmul, h, smul_zero_eq_zero3]

end CoreLib.ModP
