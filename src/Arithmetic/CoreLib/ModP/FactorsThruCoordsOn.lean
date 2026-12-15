module

public import Arithmetic.CoreLib.ModP.EqvIsUniformImp
import Arithmetic.CoreLib.ModP.NrmPowEqNrm

@[expose] public section

open scoped NNReal
noncomputable section
namespace CoreLib.ModP.NSCondProjCoords
open MetricCone Convexity

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Convexity X] {n n' m m' u x y : X}

theorem inner__smul_eq_inner__sub_mul_inner_ (h : n ⊞₂ n' = 0) (hu : Struct39 n n' u) (hx : Struct39 n n' x) (θ : ℝ≥0) :
    inner_ (u ⊞₂ θ • n') x = inner_ u x - θ * inner_ n x := by
  have e : inner_ x n + inner_ x n' = 0 := hx
  rw [inner__eq_inner_, Struct39.inner__add_inner__inner_ (smul_zero2 ((eq70 n' n).trans h) θ) (hu.symm.smul8 θ) (hx.symm.smul8 θ),
    inner__smul_eq_mul_inner_2, inner__eq_inner_ u, inner__eq_inner_ n, eq_neg_of_add_eq_zero_right e]
  ring

theorem eq424 (h : n ⊞₂ n' = 0) (h' : m ⊞₂ m' = 0) (hx : Struct39 n n' x) (hy : Struct39 n n' y) (hx' : Struct39 m m' x)
    (hy' : Struct39 m m' y) (hn : Struct39 m m' n) : (x ⊞₂ y) ⊞₂ (n ⊞₂ m) = (x ⊞₂ n) ⊞₂ (y ⊞₂ m) := by
  rw [← Struct39.eq520 h' (hx'.box h' hy') hn, ← Struct39.eq520 h' (hx'.box h' hn) hy', eq70 x y, Struct39.eq520 h hy hx,
    eq70 y]
end Cone

variable {I J : Finset CoordIdx}

theorem dependsOn_coordsOn_set_coordIdx (I : Finset CoordIdx) : DependsOn (coordsOn I) (I : Set CoordIdx) := dependsOn_set_coordIdx_iff.2 le_rfl
theorem factorsThru_coordsOn (h : I ⊆ J) : FactorsThru (coordsOn I) (coordsOn J) := fun _ _ e =>
  funext fun n => congrFun e ⟨n, h n.2⟩
theorem factorsThru_coordsOn_union_paired (I J : Finset CoordIdx) : FactorsThru (coordsOn (I ∪ J)) (paired (coordsOn I) (coordsOn J)) := fun _ _ e =>
  (ofCoords_union_eq_ofCoords I J).ge (show (ofCoords I ⊓ ofCoords J) _ _ from Prod.ext_iff.1 e)
theorem factorsThru_paired4 (I J : Finset CoordIdx) : FactorsThru (paired (coordsOn I) (coordsOn J)) (coordsOn (I ∪ J)) := fun _ _ e =>
  Prod.ext (factorsThru_coordsOn Finset.subset_union_left _ _ e) (factorsThru_coordsOn Finset.subset_union_right _ _ e)
theorem factorsThru_coordsOn2 {Γ : Type} {Z : Omega → Γ} (h : DependsOn Z (I : Set CoordIdx)) : FactorsThru Z (coordsOn I) :=
  fun _ _ e => dependsOn_set_coordIdx_iff.1 h e

variable {K : Type} [Field K] {W : FieldSystem K}

theorem supportedIn_leSub (I : Finset CoordIdx) : SupportedIn I (leSubTopDef W I) := supportedIn4 (VarPath.leSub_tame le_top)
theorem inPolar_leSub (I : Finset CoordIdx) : InPolar (leSubTopDef W I) := inPolar12 ⟨I, VarPath.leSub_tame le_top⟩
theorem smul_leSub_eq_leSub2 {g : Ren} (hg : Renaming g.1 I) : g • leSubTopDef W I = leSubTopDef W I :=
  (Struct4.sub_eq_sub9 (B := ⟨g, I⟩) (B' := Struct4.oneEq I) hg.ofCoords_move_eq_ofCoords_move.2).trans (one_smul _ _)

variable [W.IsDense] {u x : W.M.F}

theorem struct59 (h : SupportedIn I x) : Struct39 (ofRV W (coordsOn I)) (leSubTopDef W I) x := (opposite_ofRV_coordsOn_leSub I).pred_iff_struct.1 h.pred5
theorem struct_ofRV_coordsOn_leSub3 (h : SupportedIn J x) (hd : Disjoint I J) : Struct39 (ofRV W (coordsOn I)) (leSubTopDef W I) x :=
  (opposite_ofRV_coordsOn_leSub I).pred_iff_struct.1 fun t => pred_ofRV_coordsOn_leSub2 (h.offPart hd t)

private theorem inner__smul_leSub_union (hd : Disjoint I J) (hu : SupportedIn I u) (hx : DependsOnRV (coordsOn (I ∪ J)) x) (θ : ℝ≥0) :
    inner_ (u ⊞₂ θ • leSubTopDef W (I ∪ J)) x ≤ inner_ (u ⊞₂ θ • leSubTopDef W I) x := by
  have eq31 := struct59 (hx.supportedIn5 (dependsOn_coordsOn_set_coordIdx _))
  have level : inner_ x (ofRV W (coordsOn (I ∪ J))) + inner_ x (leSubTopDef W (I ∪ J)) = 0 := eq31
  have split := inner__add_inner__inner_ x (ofRV W (coordsOn J)) (leSubTopDef W (I ∪ J))
  have pos := zero_le_inner_9 eqvIs_ofRV_omega_imp ofRV_omega_imp_ofRV (isUniform_coordsOn J) (show ExistsDependsOnRVCoordsOn x from ⟨_, hx⟩)
  have low := inner__add_inner__inner_ x u (θ • leSubTopDef W I)
  rw [← leSub_eq_ofRV_leSub_union hd, inner__eq_inner_ x (ofRV W (coordsOn J))] at split
  rw [inner__smul_eq_mul_inner_2, inner__eq_inner_ x (_ ⊞₂ _), inner__eq_inner_ x u] at low
  rw [inner__smul_eq_inner__sub_mul_inner_ (opposite_ofRV_coordsOn_leSub _) (struct59 (hu.mono Finset.subset_union_left)) eq31, inner__eq_inner_ (ofRV W _) x]
  nlinarith [θ.coe_nonneg]

private theorem inner__smul_leSub_le (hd : Disjoint I J) (hu : SupportedIn I u) (hx : SupportedIn I x) (θ : ℝ≥0) :
    inner_ (u ⊞₂ θ • leSubTopDef W I) x ≤ inner_ (u ⊞₂ θ • leSubTopDef W (I ∪ J)) x := by
  have eq31 := struct59 hx
  have level : inner_ x (ofRV W (coordsOn I)) + inner_ x (leSubTopDef W I) = 0 := eq31
  have split := inner__add_inner__inner_ x (leSubTopDef W I) (leSubTopDef W J)
  have low := inner__add_inner__inner_ x u (θ • leSubTopDef W (I ∪ J))
  rw [← leSub_union_eq_leSub hd, inner__eq_inner_ x (leSubTopDef W J), inner__eq_zero22 hd.symm (inPolar_leSub J) (supportedIn_leSub J) hx] at split
  rw [inner__smul_eq_mul_inner_2, inner__eq_inner_ x (_ ⊞₂ _), inner__eq_inner_ x u] at low
  rw [inner__smul_eq_inner__sub_mul_inner_ (opposite_ofRV_coordsOn_leSub _) (struct59 hu) eq31, inner__eq_inner_ (ofRV W _) x]
  nlinarith [θ.coe_nonneg]

theorem condProj_coordsOn_union_smul (hd : Disjoint I J) (hu : SupportedIn I u) (θ : ℝ≥0) :
    condProj (coordsOn (I ∪ J)) (u ⊞₂ θ • leSubTopDef W (I ∪ J)) = condProj (coordsOn I) (u ⊞₂ θ • leSubTopDef W I) := by
  obtain ⟨cone, closed⟩ := zeroZero_abs_dependsOnRV_and (X := W.M.F) (coordsOn (I ∪ J))
  obtain ⟨x2, x3⟩ := zeroZero_abs_dependsOnRV_and (X := W.M.F) (coordsOn I)
  obtain ⟨mem, sq, -, -, imp2⟩ := proj_mem_and_inner_ cone closed (u ⊞₂ θ • leSubTopDef W (I ∪ J))
  obtain ⟨mem₁, sq₁, le₁, -⟩ := proj_mem_and_inner_ x2 x3 (u ⊞₂ θ • leSubTopDef W I)
  rw [condProj, condProj]
  set p := proj {y : W.M.F | DependsOnRV (coordsOn (I ∪ J)) y} (u ⊞₂ θ • leSubTopDef W (I ∪ J))
  set p₁ := proj {y : W.M.F | DependsOnRV (coordsOn I) y} (u ⊞₂ θ • leSubTopDef W I)
  have fn170 : projAbsSupportedIn I p = condProj (coordsOn I) p :=
    projAbs_eq_condProj hd (dependsOn_coordsOn_set_coordIdx I) (dependsOn_coordsOn_set_coordIdx J) (DependsOnRV.mono mem (factorsThru_coordsOn_union_paired I J))
  have avg : inner_ p (u ⊞₂ θ • leSubTopDef W I) ≤ inner_ (projAbsSupportedIn I p) (u ⊞₂ θ • leSubTopDef W I) :=
    (proj_mem_and_inner_ (zeroZero_abs_supportedIn_and I).1 (zeroZero_abs_supportedIn_and I).2 p).2.2.1 _
      ((zeroZero_abs_supportedIn_and I).1.box _ hu _ ((zeroZero_abs_supportedIn_and I).1.smul θ _ (supportedIn_leSub I)))
  have down := inner__smul_leSub_union hd hu mem θ
  have top := le₁ _ (proj_mem_and_inner_ x2 x3 p).1
  have cs := (le_abs_self _).trans (abs_inner__abs_le_nrm_mul_nrm p₁ (condProj (coordsOn I) p))
  have short : nrm (condProj (coordsOn I) p) ≤ nrm p := by
    have := NSPred10.nrm_pow_eq_nrm x2 x3 p
    exact le_of_sq_le_sq (by rw [this]; exact le_add_of_nonneg_right (sq_nonneg _)) (zero_le_nrm _)
  rw [fn170, inner__eq_inner_ p, inner__eq_inner_ (condProj _ _)] at avg
  have norm : nrm p ^ 2 ≤ nrm p₁ * nrm p :=
    sq.symm.trans_le (down.trans (avg.trans (top.trans
      (cs.trans (mul_le_mul_of_nonneg_left short (zero_le_nrm _))))))
  have up := inner__smul_leSub_le hd hu (DependsOnRV.supportedIn5 mem₁ (dependsOn_coordsOn_set_coordIdx I)) θ
  have close := imp2 p₁ (DependsOnRV.mono mem₁ (factorsThru_coordsOn Finset.subset_union_left))
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  nlinarith [sq_nonneg (nrm p - nrm p₁)]

theorem condProj_coordsOn_smul_leSub (h : I ⊆ J) (hu : SupportedIn I u) (θ : ℝ≥0) :
    condProj (coordsOn J) (u ⊞₂ θ • leSubTopDef W J) = condProj (coordsOn I) (u ⊞₂ θ • leSubTopDef W I) := by
  rw [← condProj_coordsOn_union_smul (J := J \ I) Finset.disjoint_sdiff hu θ, Finset.union_sdiff_of_subset h]

theorem condProj_coordsOn_smul_leSub_eq_condProj (hI : SupportedIn I u) (tendstoAtTop : SupportedIn J u) (θ : ℝ≥0) :
    condProj (coordsOn I) (u ⊞₂ θ • leSubTopDef W I) = condProj (coordsOn J) (u ⊞₂ θ • leSubTopDef W J) :=
  (condProj_coordsOn_smul_leSub Finset.subset_union_left hI θ).symm.trans (condProj_coordsOn_smul_leSub Finset.subset_union_right tendstoAtTop θ)

theorem powMul_smul_leSub_union (hd : Disjoint I J) {u₁ powMulAddPowAdd : W.M.F} (h₁ : SupportedIn I u₁) (h₂ : SupportedIn J powMulAddPowAdd) (θ : ℝ≥0) :
    (u₁ ⊞₂ powMulAddPowAdd) ⊞₂ θ • leSubTopDef W (I ∪ J) = (u₁ ⊞₂ θ • leSubTopDef W I) ⊞₂ (powMulAddPowAdd ⊞₂ θ • leSubTopDef W J) := by
  rw [leSub_union_eq_leSub hd, smul_eq_smul]
  exact eq424 (smul_zero2 (opposite_ofRV_coordsOn_leSub I).symm θ) (smul_zero2 (opposite_ofRV_coordsOn_leSub J).symm θ)
    ((struct59 h₁).symm.smul8 θ) ((struct_ofRV_coordsOn_leSub3 h₂ hd).symm.smul8 θ) ((struct_ofRV_coordsOn_leSub3 h₁ hd.symm).symm.smul8 θ)
    ((struct59 h₂).symm.smul8 θ) (((struct_ofRV_coordsOn_leSub3 (supportedIn_leSub I) hd.symm).symm.smul θ).smul8 θ)

theorem dist_condProj_coordsOn_union (hd : Disjoint I J) {u₁ powMulAddPowAdd : W.M.F} (h₁ : SupportedIn I u₁) (h₂ : SupportedIn J powMulAddPowAdd) (θ : ℝ≥0)
    (n₁ : InPolar u₁) (n₁' : InPolar (condProj (coordsOn I) (u₁ ⊞₂ θ • leSubTopDef W I))) :
    dist (condProj (coordsOn (I ∪ J)) ((u₁ ⊞₂ powMulAddPowAdd) ⊞₂ θ • leSubTopDef W (I ∪ J)))
        (condProj (coordsOn I) (u₁ ⊞₂ θ • leSubTopDef W I) ⊞₂ condProj (coordsOn J) (powMulAddPowAdd ⊞₂ θ • leSubTopDef W J)) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • leSubTopDef W I) (condProj (coordsOn I) (u₁ ⊞₂ θ • leSubTopDef W I)) *
        nrm (projAbsRenSmul (condProj (coordsOn J) (powMulAddPowAdd ⊞₂ θ • leSubTopDef W J))) := by
  have on : ∀ {I : Finset CoordIdx} {u : W.M.F}, SupportedIn I u → SupportedIn I (u ⊞₂ θ • leSubTopDef W I) := fun {I _} hu =>
    (zeroZero_abs_supportedIn_and I).1.box _ hu _ ((zeroZero_abs_supportedIn_and I).1.smul θ _ (supportedIn_leSub I))
  have loc := (isUniform_coordsOn I).1
  rw [powMul_smul_leSub_union hd h₁ h₂, condProj_eq_condProj (factorsThru_coordsOn_union_paired I J) (factorsThru_paired4 I J)]
  exact dist_condProj_paired_condProj2 hd (dependsOn_coordsOn_set_coordIdx I) (dependsOn_coordsOn_set_coordIdx J) (on h₁) (on h₂)
    (inPolar_smul_and_inPolar (opposite_ofRV_coordsOn_leSub I) ⟨inPolar_ofRV3 loc, (dependsOnRV_ofRV loc).existsSupported loc⟩ ⟨inPolar_leSub I, I, supportedIn_leSub I⟩ n₁ h₁.pred5 θ).2 n₁'

end CoreLib.ModP.NSCondProjCoords
