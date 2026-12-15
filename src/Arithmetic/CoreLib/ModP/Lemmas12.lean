module

public import Arithmetic.CoreLib.ModP.AddOneLinFormAbsEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSFn2
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ} {η l : ℝ} {D : ImpGeZeroImpOmega W} {G : OmegaImpZMod W j}

theorem permute_eq5 {Γ : Type} [Fintype Γ] {E E' : Omega → Γ} (h : IsUniform E) (h' : IsUniform E') : ∃ g : Ren, permute g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm

theorem smul10 (g : Ren) {Ξ x y : W.M.F} (h : Eq7 Ξ x y) : Eq7 (g • Ξ) (g • x) (g • y) :=
  le_antisymm ((iInf_le_iInf2 fun t => by rw [← smul_comm, ← smulEqSmul, ← smulEqSmul, _root_.dist_smul]).trans_eq h)
    (zero_le_iInf _ _ _)

variable [W.IsDense] {O : FinSystemVecNe D η l G} (h : Struct39 p η l) (hG : And3 D η l j G) {u Φ : W.M.F}
include h hG
theorem ZeroEq.smul_add_one_eq_evens_one_smul (hΦ : ZeroEq O u Φ) : Φ ⊞₂ upperEndToNNRealDef η l • G.up (j + 1) (basisVecVecPowDef p j 2) =
    fn258 _ evens (fn16 p j 1 2) • Φ ⊞₂ upperEndToNNRealDef η l • G.up (j + 1) (basisVecVecPowDef p j 1) := by
  have s₀ : absEqGt (fn16 p j 1 2) 0 = basisVec 0 := one_basisVec_eq_basisVec_swap 1 2 0
  have s₁ : absEqGt (fn16 p j 1 2) 1 = basisVec 2 := one_basisVec_eq_basisVec_swap 1 2 1
  obtain ⟨m, eq53, -⟩ := hΦ.move h hG (fn16 p j 1 2)
  have m' := fn228.mem_closureAbs2 (fn228.fn287 h hG (struct_eq_struct2 (g' := 1) s₀ s₁) m)
  have cone := (zeroZero_closureAbs_and_isClosed h hG (1 : fn85 p j)).1
  have mG := fun a => cone.smul (upperEndToNNRealDef η l) _ (add_one_linForm_absEq h hG O 1 a)
  have x2 := fun a => O.Z.coneClosed_abs_isFin.cone.smul (upperEndToNNRealDef η l) _ (O.isFin3 h hG (mapRange_basisVec_vecPow_ne_zero a))
  have x3 := fun a b => O.Z.coneClosed_abs_isFin.cone.smul (upperEndToNNRealDef η l) _ (isFin5 O h hG (mapRange_basisVec_vecPow_ne_zero a) (mapRange_basisVec_vecPow_ne_zero b))
  have V : ∀ a b c, (O.G' (basisVec a) ⊞₂ O.G' (basisVec b)) ⊞₂ O.G' (basisVec c) =
      O.eq53 ((G.up (j + 1) (basisVecVecPowDef p j a) ⊞₂ G.up (j + 1) (basisVecVecPowDef p j b)) ⊞₂ G.up (j + 1) (basisVecVecPowDef p j c)) := fun a b c => by
    have mem := add_one_linForm_absEq h hG O 1
    exact ((dist_unit_eq_dist3 h hG O.T (cone.box _ (mem a) _ (mem b)) (mem c)).2.1.trans
      (congrArg (· ⊞₂ _) (dist_unit_eq_dist3 h hG O.T (mem a) (mem b)).2.1)).symm
  obtain ⟨u₀, u₁₂, ind⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired_zero_one.comp (cardDiv (Equiv.prodAssoc _ _ _)) :
    IsUniform (paired (basisVecVecPowDef p j 0) (fn280 p j 1 2)))
  have assoc := fun {y y'} => fun hy hy' =>
    (dist_eq_dist_and_eq ind (y := y) (y' := y') ((eqvIs_add_one2 h hG).inPolar _ u₀) ((eqvIs_add_one2 h hG).eqv.dependsOnRV u₀) hy hy').2
  have f₁ := ((eqvIs_add_one2 h hG).eqv.dependsOnRV (generalPosition_coordIdx_basisVec 1).isUniform).mono (factorsThru_paired3 _ (basisVecVecPowDef p j 2))
  have f₂ := ((eqvIs_add_one2 h hG).eqv.dependsOnRV (generalPosition_coordIdx_basisVec 2).isUniform).mono (factorsThru_paired (basisVecVecPowDef p j 1) _)
  refine dist_eq_zero.1 ((dist_unit_eq_dist3 h hG O.T (cone.box _ (fn228.mem_closureAbs2 hΦ.memOneZeroOneUpperEnd) _ (mG 2))
    (cone.box _ m' _ (mG 1))).1.symm.trans ?_)
  rw [(dist_unit_eq_dist3 h hG O.T (fn228.mem_closureAbs2 hΦ.memOneZeroOneUpperEnd) (mG 2)).2.1, (dist_unit_eq_dist3 h hG O.T m' (mG 1)).2.1, O.T.smul_eq_smul30, O.T.smul_eq_smul30,
    dist_eq_zero]
  change O.eq53 _ ⊞₂ _ • O.G' (basisVec 2) = O.eq53 _ ⊞₂ _ • O.G' (basisVec 1)
  rw [hΦ.eq53, eq53, s₀, s₁, upperEndSmulMapRangeDefImpGe, upperEndSmulMapRangeDefImpGe, eq469 (admissibleWt3 η l) (x3 0 1) (x2 2) (mapRange_basisVec_vecPow_ne_zero 0),
    eq469 (admissibleWt3 η l) (x3 0 2) (x2 1) (mapRange_basisVec_vecPow_ne_zero 0), ← smul_eq_smul, ← smul_eq_smul, V, V, ← assoc f₁ f₂,
    ← assoc f₂ f₁, eq70 (G.up _ (basisVecVecPowDef p j 1))]

theorem ZeroEq.split (hΦ : ZeroEq O u Φ) : Φ = upperEndToNNRealDef η l • G.up (j + 1) (basisVecVecPowDef p j 1) ⊞₂ condProj (basisVecVecPowDef p j 0) Φ := by
  have fix := hΦ.dependsOnRV h hG
  have h6 := eqvIs_eq_gt_smul2 (eqvIs_add_one2 h hG) (upperEndToNNRealDef η l)
  have t₀ : permute (fn258 _ evens (fn16 p j 1 2)) (basisVecVecPowDef p j 0) = basisVecVecPowDef p j 0 := (permute_evens_linForm_eq _ _).trans (congrArg linFormEvensAbbrev (one_basisVec_eq_basisVec_swap 1 2 0))
  have t₁ : permute (fn258 _ evens (fn16 p j 1 2)) (basisVecVecPowDef p j 1) = basisVecVecPowDef p j 2 := (permute_evens_linForm_eq _ _).trans (congrArg linFormEvensAbbrev (one_basisVec_eq_basisVec_swap 1 2 1))
  have fix' : DependsOnRV (fn280 p j 0 2) (fn258 _ evens (fn16 p j 1 2) • Φ) := by
    rw [fn280, ← t₀, ← t₁]
    exact fix.smul _
  have e := congrArg (condProj (fn280 p j 0 1)) (hΦ.smul_add_one_eq_evens_one_smul h hG)
  have cone := zeroZero_abs_dependsOnRV_and (X := W.M.F) (fn280 p j 0 1)
  rw [eq70, eq70 (_ • Φ), condProj_eq_condProj4 (isUniform_paired_iff_isUniform.1 isUniform_paired_zero_one).2.2.symm (fun _ _ e => e)
      (h6.inPolar _ (generalPosition_coordIdx_basisVec 2).isUniform) (h6.eqv.dependsOnRV (generalPosition_coordIdx_basisVec 2).isUniform) fix, condProj, proj_eq3 (cone.1.isClosedConvex cone.2) fix,
    condProj_eq_condProj (Z := fn280 p j 0 1) (Z' := fn280 p j 1 0) (factorsThru _ Prod.swap) (factorsThru _ Prod.swap),
    condProj_paired_eq_condProj (isUniform_paired_iff_isUniform.1 (isUniform_paired isUniform_paired_zero_one)).2.2 (factorsThru_paired3 _ _) (h6.inPolar _ (generalPosition_coordIdx_basisVec 1).isUniform)
      (h6.eqv.dependsOnRV (generalPosition_coordIdx_basisVec 1).isUniform) fix'] at e
  have keep := smul_condProj_eq_condProj (fn258 _ evens (fn16 p j 1 2)) (basisVecVecPowDef p j 0) Φ
  have f₀ : DependsOnRV (basisVecVecPowDef p j 0) (condProj (basisVecVecPowDef p j 0) Φ) := (proj_mem_and_inner_ (zeroZero_abs_dependsOnRV_and _).1 (zeroZero_abs_dependsOnRV_and _).2 Φ).1
  rw [t₀, f₀ _ t₀] at keep
  rwa [← keep] at e

theorem ZeroEq.lift (hΦ : ZeroEq O u Φ) {a a' : ℝ → ℝ≥0} (hu : Struct21 O (aux17 p l) a a' u) :
    O.Lift (upperEndToNNRealDef η l) (fn235 η l) (existsRenPermute (basisVecVecPowDef p j 0) (condProj (basisVecVecPowDef p j 0) Φ)) := by
  have split := hΦ.split h hG
  set q₀ := condProj (basisVecVecPowDef p j 0) Φ
  have hψ := admissibleWt3 (p := p) η l
  have g₀ := generalPosition_unionOmit_paired_basisVec (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := isUniform_paired_iff_isUniform.1 g₀.isUniform
  have f₀ : DependsOnRV (basisVecVecPowDef p j 0) q₀ := (proj_mem_and_inner_ (zeroZero_abs_dependsOnRV_and _).1 (zeroZero_abs_dependsOnRV_and _).2 Φ).1
  obtain ⟨eqv, h8⟩ := eqv_existsRen_and_existsRen u₀ f₀
  set q := existsRenPermute (basisVecVecPowDef p j 0) q₀
  have h6 := eqvIs_eq_gt_smul2 (eqvIs_add_one2 h hG) (upperEndToNNRealDef η l)
  have n₀ : InPolar q₀ := by
    rw [inPolar_iff_projAbs_eq, ← (projAbs_eq_projAbs_and ind.symm (h6.inPolar _ u₁) (h6.eqv.dependsOnRV u₁) f₀).1, ← split, ← inPolar_iff_projAbs_eq]
    exact hΦ.inPolar
  have eqvIsEqvIsEqvIs : EqvIsUniformImp q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := permute_eq5 u₀ hL
    rw [← eqv g _ u₀, h8]
    exact n₀.g g⟩
  have aux25 := O.isFin3 h hG (mapRange_basisVec_vecPow_ne_zero (p := p) (j := j) 0)
  have h9 : ∀ L, IsUniform L → inner_ (q L) (G.up (j + 1) L) = upperEndToNNRealDef η l * (j * logRatio η) := fun L hL => by
    obtain ⟨g, rfl⟩ := permute_eq5 u₀ hL
    rw [← eqv g _ u₀, ← (eqvIs_add_one2 h hG).eqv g _ u₀, inner_SmulEqInner_, h8,
      ← inner__eq_inner_4 ind.symm (h6.inPolar _ u₁) (h6.eqv.dependsOnRV u₁) f₀ ((eqvIs_add_one2 h hG).eqv.dependsOnRV u₀), ← split]
    refine (dist_unit_eq_dist3 h hG O.T (fn228.mem_closureAbs2 hΦ.memOneZeroOneUpperEnd) (add_one_linForm_absEq h hG O 1 0)).2.2.symm.trans ?_
    have opposite2 := O.Z.opposite2 hψ (isFinCovec_lapply 0) (d := mapRangePDigitZero (basisVec 0 : VecPow p j)) (by simp [mapRange_basisVec_vecPow_eq_single_one])
    change inner_ (O.eq53 Φ) (O.G' (basisVec 0)) = _
    rw [hΦ.eq53, upperEndSmulMapRangeDefImpGe, inner__eq_inner_, MetricCone.Struct39.inner__add_inner__inner_ opposite2
        (struct_lapply hψ (O.Z.coneClosed_abs_isFin.cone.smul _ _ (isFin5 O h hG (mapRange_basisVec_vecPow_ne_zero 0) (mapRange_basisVec_vecPow_ne_zero 1)))
          (by simp [mapRange_basisVec_vecPow_eq_single_one])) (struct_lapply hψ aux25 (by simp [mapRange_basisVec_vecPow_eq_single_one])), (aux25.field44 hψ).1 _ (mapRange_basisVec_vecPow_ne_zero 0),
      inner__smul_eq_mul_inner_2, eq70, inner__eq_inner__add_inner_, nrm_eq_nrm4, nrm_add_one_pow_eq_mul h hG u₀,
      show inner_ (O.G' (basisVec 0)) (O.G' (basisVec 1)) = _ from (dist_unit_eq_dist3 h hG O.T (add_one_linForm_absEq h hG O 1 0) (add_one_linForm_absEq h hG O 1 1)).2.2]
    simp [show inner_ (G.up (j + 1) (linFormEvensAbbrev (absEqGt 1 0))) (G.up (j + 1) (linFormEvensAbbrev (absEqGt 1 1))) = 0 from inner__add_one_add_one_eq_zero h hG g₀.isUniform]
  have le : Le q fun E => upperEndToNNRealDef η l • ofRV W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, powMulAddPowAdd, i₂⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired_zero_one (p := p) (j := j))
    have plus : ExistsDependsOnRVCoordsOn (aux17 p l • ofRV W (basisVecVecPowDef p j 2) ⊞₂ u) := DependsOnRV.existsDepends (Z := paired (fn280 p j 0 1) (basisVecVecPowDef p j 2))
      ((zeroZero_abs_dependsOnRV_and _).1.box _ (((zeroZero_abs_dependsOnRV_and _).1.smul _ _ (dependsOnRV_ofRV powMulAddPowAdd.1)).mono (factorsThru_paired _ _)) _
        (hu.fix.mono (factorsThru_paired3 _ _))) isUniform_paired_zero_one.1
    have e := smul_zero_eq_zero_smul τ plus (fn109 η l)
    rw [fixed, zero_smul_ofRV_powMul powMulAddPowAdd i₂.symm hu.fix (aux_eq_upperEnd_add h ▸ le_add_self), aux_eq_upperEnd_add h, add_tsub_cancel_right,
      hΦ.cut (hΦ.dependsOnRV h hG), split, ← h8, smulEqSmul, smulEqSmul, smul_comm, smul_comm τ, smul_ofRV_eq_ofRV τ powMulAddPowAdd.1, eqv τ _ u₀,
      (eqvIs_add_one2 h hG).eqv τ _ u₁, t₀, t₁, t₂, eq70, eq70 (_ • ofRV W _)] at e
    have u₃ : IsUniform (paired (paired (basisVecVecPowDef p j 1) fun ω => basisVecVecPowDef p j 0 ω + basisVecVecPowDef p j 2 ω) (basisVecVecPowDef p j 2)) :=
      isUniform_comp isUniform_paired_zero_one (f := fun x => ((x.1.2, x.1.1 + x.2), x.2)) (Function.bijective_iff_has_inverse.2
        ⟨fun x => ((x.1.2 - x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have h10 := (isUniform_paired_iff_isUniform.1 (isUniform_paired_iff_isUniform.1 u₃).1).2.1
    have sh := eq_gt_add_smul_ofRV_eq_smul h6.eqv ((hG.bigSum_eq_gt_lt h j.le_succ).2.2.1.smul (upperEndToNNRealDef η l)) u₃ (eqvIsEqvIsEqvIs.inPolar _ h10) (eqv.dependsOnRV h10)
    obtain ⟨-, x3, i₁⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired (isUniform_paired_zero_one (p := p) (j := j)))
    have d4 : DependsOnRV (fn280 p j 0 2) (upperEndToNNRealDef η l • ofRV W (basisVecVecPowDef p j 2)) :=
      ((zeroZero_abs_dependsOnRV_and _).1.smul _ _ (dependsOnRV_ofRV powMulAddPowAdd.1)).mono (factorsThru_paired _ _)
    have d5 : DependsOnRV (fn280 p j 0 2) (q (basisVecVecPowDef p j 0)) := (eqv.dependsOnRV u₀).mono (factorsThru_paired3 _ _)
    have h11 : DependsOnRV (fn280 p j 0 2) (q fun ω => basisVecVecPowDef p j 0 ω + basisVecVecPowDef p j 2 ω) :=
      (eqv.dependsOnRV h10).mono (factorsThru (fn280 p j 0 2) fun x => x.1 + x.2)
    have cancel := fun {y y'} => fun hy hy' => dist_eq_dist_and_eq i₁ (y := y) (y' := y') (h6.inPolar _ u₁) (h6.eqv.dependsOnRV u₁) hy hy'
    have base : (q fun ω => basisVecVecPowDef p j 0 ω + basisVecVecPowDef p j 2 ω) ⊞₂ upperEndToNNRealDef η l • ofRV W (basisVecVecPowDef p j 2) =
        q (basisVecVecPowDef p j 0) ⊞₂ upperEndToNNRealDef η l • ofRV W (basisVecVecPowDef p j 2) := by
      rw [← dist_eq_zero, ← (cancel ((zeroZero_abs_dependsOnRV_and _).1.box _ h11 _ d4) ((zeroZero_abs_dependsOnRV_and _).1.box _ d5 _ d4)).1,
        (cancel h11 d4).2, (cancel d5 d4).2, ← e, dist_eq_zero, eq70 _ (q _), eq70 _ (q _)]
      exact sh.symm
    intro E E' hE
    obtain ⟨g, hg⟩ := permute_eq5 x3 hE
    obtain rfl : permute g (basisVecVecPowDef p j 0) = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl : permute g (basisVecVecPowDef p j 2) = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have := congrArg (g • ·) base
    simp only [smulEqSmul] at this
    rwa [eqv g _ h10, eqv g _ u₀, smul_comm, smul_ofRV_eq_ofRV g powMulAddPowAdd.1] at this
  refine ⟨hψ, eqvIsEqvIsEqvIs, le, h9, ?_, fun L hL => ?_⟩
  · have h14 : q₀ ∈ closureAbsExistsTheoremModPSystem G 1 := h8 ▸ mem_closureAbs (atTop_single_linForm_absEq h hG 1 0 eqv le h9)
    have mG := (zeroZero_closureAbs_and_isClosed h hG (1 : fn85 p j)).1.smul (upperEndToNNRealDef η l) _ (add_one_linForm_absEq h hG O 1 1)
    have e : O.eq53 Φ = upperEndToNNRealDef η l • O.G' (basisVec 1) ⊞₂ O.eq53 q₀ := by
      rw [← O.T.smul_eq_smul30, split]
      exact (dist_unit_eq_dist3 h hG O.T mG h14).2.1
    obtain ⟨opposite2, pred5⟩ := O.pred_absEq_lowEq_and_of_opposite_absEq h hG 1 1
    have off : ∀ {y : W.M.F}, DependsOnRV (basisVecVecPowDef p j 0) y → (coordIdxPowAdd evens (1 : fn85 p j) 1).Pred49 W y := fun hy => by
      rw [coordIdxPowAdd, map_one]
      exact oneEq_pred_iff_stepDef.2 (((generalPosition_coordIdx_basisVec 0).supportedIn5 hy).offPart (by simp [coordIdx_eq_coordIdx_iff]))
    have par := fun {y} hy => (struct57 (x := y) opposite2 hy).smul8 (upperEndToNNRealDef η l)
    have k₀ := (zeroZero_abs_pred opposite2).smul (upperEndToNNRealDef η l) _ (pred5 _ (off ((eqvIs_add_one2 h hG).eqv.dependsOnRV u₀))).1
    have k₁ := (O.pred_absEq_lowEq_and h hG hψ 1 1 (mapRange_basisVec_vecPow_ne_zero (j := j) 0)).1
    have x2 := fun a => O.Z.coneClosed_abs_isFin.cone.smul (upperEndToNNRealDef η l) _ (O.isFin3 h hG (mapRange_basisVec_vecPow_ne_zero a))
    rw [hΦ.eq53, upperEndSmulMapRangeDefImpGe, smul_eq_smul, ← eq469 hψ (x2 0) (x2 1) (mapRange_basisVec_vecPow_ne_zero 0), eq70 _ (O.eq53 q₀)] at e
    rw [h8, ← mapRange_basisVec_vecPow_eq_single_one (j := j), ← dist_eq_zero, ← MetricCone.Struct39.dist_dist2 (smul_zero2 opposite2 (upperEndToNNRealDef η l))
      (par (pred5 _ (off f₀)).1) (par ((zeroZero_abs_pred opposite2).box _ k₀ _ k₁)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := permute_eq5 u₀ hL
    have p₁ := eqvIs4 (D := D) (j := j + 1) (admissibleWt_ltSmul (η := η) (l := l) (j := j) (ϱ := upperEndToNNRealDef η l) hψ)
    have p₂ := admissibleWt_ltSmul (η := η) (l := l) (j := j) (ϱ := upperEndToNNRealDef η l) (AdmissibleWt.const (p := p) 0)
    rw [← eqv g _ u₀, ← eqv_bigSum _ g _ u₀, fn179, ← p₁.eqv g _ u₀, h8]
    refine smul10 g (le_antisymm (le_trans (iInf_le_iInf2 fun t => ?_) hΦ.imp2.le) (zero_le_iInf _ _ _))
    have hp : 3 ≤ p := by linarith [h.le20]
    have x₀ := (zeroZero_abs_dependsOnRV_and _).1.smul t _ (inPolar_bigSum_and_dependsOnRV_bigSum (W := W) u₀).2
    have x₁ := (zeroZero_abs_dependsOnRV_and _).1.smul t _ (inPolar_bigSum_and_dependsOnRV_bigSum (W := W) u₁).2
    have pr : ∀ {x y : W.M.F}, InPolar x → DependsOnRV (basisVecVecPowDef p j 1) x → InPolar (x ⊞₂ t • bigSumRangeEq2 W (j + 1) (basisVecVecPowDef p j 1)) → DependsOnRV (basisVecVecPowDef p j 0) y →
        condProj (basisVecVecPowDef p j 0) ((x ⊞₂ y) ⊞₂ t • bigSumAddOne W j) = y ⊞₂ t • bigSumRangeEq2 W (j + 1) (basisVecVecPowDef p j 0) := fun x4 fx x5 x6 => by
      have x7 := (zeroZero_abs_dependsOnRV_and _).1.box _ x6 _ x₀
      rw [bigSumAddOne, eq70 (bigSumRangeEq2 W _ _), smul_eq_smul,
        (dist_pow_eq_dist4 ind.symm x4 ((inPolar_bigSum_and_dependsOnRV_bigSum u₁).1.smul t) x5 fx x₁ x6 x₀).2.2,
        condProj_eq_condProj4 ind.symm (fun _ _ e => e) x5 ((zeroZero_abs_dependsOnRV_and _).1.box _ fx _ x₁) x7, condProj,
        proj_eq3 ((zeroZero_abs_dependsOnRV_and _).1.isClosedConvex (zeroZero_abs_dependsOnRV_and _).2) x7]
    have x8 := ((O.lift_one_zero_add h hG).smul h hG (upperEndToNNRealDef η l)).imp2 _ u₁
    rw [← pr (h6.inPolar _ u₁) (h6.eqv.dependsOnRV u₁) ((x8.pDigit u₁ hp (admissibleWt_ltSmul ((AdmissibleWt.const 0).smul _))).1 t) f₀,
      ← pr ((eqvIs4 p₂).inPolar _ u₁) ((eqvIs4 (D := D) p₂).eqv.dependsOnRV u₁)
        (((aux441 _ _).pDigit u₁ hp p₂).1 t) (p₁.eqv.dependsOnRV u₀), ← split, eq70 (fn244 D _ _ (basisVecVecPowDef p j 1))]
    exact ((lipschitzWith_one_proj ((zeroZero_abs_dependsOnRV_and (basisVecVecPowDef p j 0)).1.isClosedConvex (zeroZero_abs_dependsOnRV_and _).2)).dist_le_mul _ _).trans_eq (one_mul _)

end CoreLib.ModP.NSFn2
