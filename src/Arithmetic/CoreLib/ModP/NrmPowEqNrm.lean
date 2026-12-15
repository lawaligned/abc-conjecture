module

public import Arithmetic.CoreLib.ModP.IndepPaired

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace CoreLib.ModP.NSPred10
open MetricCone Convexity

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Convexity X] {𝒦 : Set X}

theorem nrm_proj_le_nrm (h : ZeroZero 𝒦) (hc : IsClosed 𝒦) {z z' : X} (e : ∀ u ∈ 𝒦, inner_ z u ≤ inner_ z' u) :
    nrm (proj 𝒦 z) ≤ nrm (proj 𝒦 z') := by
  obtain ⟨mem, sq, -⟩ := proj_mem_and_inner_ h hc z
  have h₁ := (proj_mem_and_inner_ h hc z').2.2.1 _ mem
  have h₂ := (le_abs_self _).trans (abs_inner__abs_le_nrm_mul_nrm (proj 𝒦 z') (proj 𝒦 z))
  have h₃ := e _ mem
  refine le_of_not_gt fun lt => ?_
  nlinarith [zero_le_nrm (proj 𝒦 z')]

theorem proj_eq2 (h : ZeroZero 𝒦) (hc : IsClosed 𝒦) {z u : X} (hu : u ∈ 𝒦) (e : ∀ v ∈ 𝒦, inner_ z v ≤ inner_ u v)
    (e' : nrm u ^ 2 ≤ inner_ z u) : proj 𝒦 z = u := by
  have short := nrm_proj_le_nrm h hc e
  rw [proj_eq3 (h.isClosedConvex hc) hu] at short
  have imp2 := (proj_mem_and_inner_ h hc z).2.2.2.2 u hu
  have sq := pow_le_pow_left₀ (zero_le_nrm _) short 2
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

theorem nrm_pow_eq_nrm (h : ZeroZero 𝒦) (hc : IsClosed 𝒦) (z : X) :
    nrm z ^ 2 = nrm (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [dist_pow_eq_pow_add, (proj_mem_and_inner_ h hc z).2.1]
  ring
end Cone

section Hull
variable {X : Type} [MulAction Ren X] [MetricSpace X] [MetricCone X] [Convexity X] [IsIsometricSMul Ren X]
  [SMulCommClass Ren ℝ≥0 X] {Δ : Type}

def fn172 (Z : Omega → Δ) (J : Finset CoordIdx) : Subgroup Ren :=
  fn26 (Setoid.ker Z) ⊓ (carrierEqAbsRenamingMul_mem' J).subgroupOf (RenamingGroup CoordIdx)

theorem mem_iff_permute_eq {Z : Omega → Δ} {J : Finset CoordIdx} {g : Ren} : g ∈ fn172 Z J ↔ permute g Z = Z ∧ Renaming g.1 J :=
  and_congr permute_eq_iff_mem.symm Iff.rfl

theorem finite4 (Z : Omega → Δ) (J : Finset CoordIdx) : Finite (fn172 Z J) :=
  haveI := finite_carrierEq J
  Finite.of_injective (fun g : fn172 Z J => (⟨g.1.1, g.2.2⟩ : carrierEqAbsRenamingMul_mem' J)) fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun s : carrierEqAbsRenamingMul_mem' J => s.1) e))

theorem condProj_mem {I I₀ : Finset CoordIdx} (hd : Disjoint I I₀) {Z : Omega → Δ} (eqGt5 : DependsOn Z (I : Set CoordIdx))
    {y : X} (hy : SupportedIn I y) {A : Set X} (hA : IsClosedConvex A)
    (h : ∀ (g : Ren) (J : Finset CoordIdx), permute g Z = Z → Renaming g.1 J → Disjoint J I₀ → g • y ∈ A) :
    condProj Z y ∈ A := by
  let F : Finset CoordIdx → Set X := fun J => {v | ∀ g ∈ fn172 Z (J \ I₀), g • v = v}
  have cc : ∀ J, IsClosedConvex (F J) := fun J => (zeroZero_abs_mem_smul _).1.isClosedConvex (zeroZero_abs_mem_smul _).2
  have anti : Antitone F := fun J J' tendstoAtTop v fn94 g hg =>
    fn94 g (mem_iff_permute_eq.2 ((mem_iff_permute_eq.1 hg).imp_right fun r => r.mono (Finset.sdiff_subset_sdiff tendstoAtTop le_rfl)))
  have inter : ⋂ J, F J = {v : X | ∀ (g : Ren) (J : Finset CoordIdx), permute g Z = Z → Renaming g.1 J →
      Disjoint J I₀ → g • v = v} := by
    refine Set.ext fun v => ⟨fun fn94 g J hg r tendstoAtTop => Set.mem_iInter.1 fn94 J g (mem_iff_permute_eq.2 ⟨hg, ?_⟩),
      fun fn94 => Set.mem_iInter.2 fun J g hg =>
        fn94 g _ (mem_iff_permute_eq.1 hg).1 (mem_iff_permute_eq.1 hg).2 Finset.sdiff_disjoint⟩
    rwa [Finset.sdiff_eq_self_of_disjoint tendstoAtTop]
  have lim := tendsto_eq_gt_proj_atTop_proj cc anti ⟨0, Set.mem_iInter.2 fun J g _ => smul_zero_eq_zero3 g⟩ y
  rw [inter, proj_abs_ren_finset hd eqGt5 hy] at lim
  refine hA.closed.mem_of_tendsto lim (.of_forall fun J => ?_)
  have := finite4 Z (J \ I₀)
  let _ := Fintype.ofFinite (fn172 Z (J \ I₀))
  have : IsIsometricSMul (fn172 Z (J \ I₀)) X := ⟨fun g => isometry_smul X g.1⟩
  have fixed : F J = MulAction.fixedPoints (fn172 Z (J \ I₀)) X :=
    Set.ext fun v => ⟨fun fn94 g => fn94 g.1 g.2, fun fn94 g hg => fn94 ⟨g, hg⟩⟩
  rw [fixed, ← structureEq_univ_eq_gt_one_div_card]
  refine structureEq_mem _ _ _ (fun _ _ => by positivity) (by simp) hA fun g _ => ?_
  exact h g.1 _ (mem_iff_permute_eq.1 g.2).1 (mem_iff_permute_eq.1 g.2).2 Finset.sdiff_disjoint
end Hull

variable {K : Type} [Field K] {W : FieldSystem K} [W.IsDense] {Γ Δ : Type} {I I' : Finset CoordIdx}

theorem dist_eq_dist6 {x y y' : W.M.F} (hN : InPolar x) (hx : SupportedIn I x) (hy : StepDefPred W I y)
    (hy' : StepDefPred W I y') : dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  have one : ∀ v : W.M.F, (Struct4.oneEq I).g⁻¹ • v = v := fun v => by rw [Struct4.oneEq, inv_one, one_smul]
  exact (dist_eq_dist_and (B := Struct4.oneEq I) hN ((one x).symm ▸ hx :) ((one y).symm ▸ hy :) ((one y').symm ▸ hy' :)).1

theorem isClosedConvex_abs_stepDef_and {x y : W.M.F} (hN : InPolar x) (hx : SupportedIn I x) (hy : StepDefPred W I y) (u : W.M.F) :
    IsClosedConvex {w | StepDefPred W I w ∧ inner_ (x ⊞₂ y) u ≤ inner_ (x ⊞₂ w) u} := by
  obtain ⟨cone, closed⟩ := zeroZero_abs_stepDef_and (W := W) I
  have cont : Continuous fun w : W.M.F => inner_ (x ⊞₂ w) u :=
    continuous_eq_gt_inner__one.comp ((continuous_eq_gt_one.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)
  refine ⟨closed.inter (isClosed_le continuous_const cont), ?_, y, hy, le_rfl⟩
  intro w hw w' hw' t ht
  have mem := (cone.isClosedConvex closed).convex w hw.1 w' hw'.1 t ht
  have geodPt : x ⊞₂ geodPt w w' t = geodPt (x ⊞₂ w) (x ⊞₂ w') t := by
    refine eq_geodPt2 ht ?_ ?_
    · rw [dist_eq_dist6 hN hx hw.1 mem, dist_eq_dist6 hN hx hw.1 hw'.1, dist_geodPt_eq_mul_dist w w' ht]
    · rw [dist_eq_dist6 hN hx mem hw'.1, dist_eq_dist6 hN hx hw.1 hw'.1, dist_geodPt_eq_one_sub_mul_dist w w' ht]
  have x2 := memIcc_inner_ u (x ⊞₂ w) (x ⊞₂ w') t ht
  refine ⟨mem, ?_⟩
  rw [geodPt, inner__eq_inner_ _ u, inner__eq_inner_ _ u]
  have h₁ := hw.2
  have h₂ := hw'.2
  rw [inner__eq_inner_ _ u, inner__eq_inner_ _ u] at h₁ h₂
  nlinarith [ht.1, ht.2]

theorem inner__le_inner__condProj (hd : Disjoint I I') {Z' : Omega → Δ} (hZ' : DependsOn Z' (I' : Set CoordIdx)) {x y u : W.M.F}
    (hN : InPolar x) (hx : SupportedIn I x) (hy : SupportedIn I' y)
    (hu : ∀ (g : Ren) (J : Finset CoordIdx), permute g Z' = Z' → Renaming g.1 J → Disjoint J I → g • u = u) :
    inner_ (x ⊞₂ y) u ≤ inner_ (x ⊞₂ condProj Z' y) u := by
  refine (condProj_mem hd.symm hZ' hy (isClosedConvex_abs_stepDef_and hN hx (hy.offPart hd) u) fun g J hg r tendstoAtTop => ?_).2
  refine ⟨(hy.offPart hd).g r tendstoAtTop.symm, le_of_eq ?_⟩
  rw [← inner_SmulEqInner_ g, smulEqSmul, hx g J r tendstoAtTop.symm, hu g J hg r tendstoAtTop]

theorem projAbs_eq_projAbs2 (hd : Disjoint I I') {x y : W.M.F} (hN : InPolar x) (hx : SupportedIn I x) (hy : SupportedIn I' y) :
    projAbsSupportedIn I (x ⊞₂ y) = x ⊞₂ projAbsRenSmul y := by
  obtain ⟨cone, closed⟩ := zeroZero_abs_supportedIn_and (X := W.M.F) I
  obtain ⟨inv, sq, -⟩ := proj_mem_and_inner_ zeroZero_abs_renSmul_and.1 zeroZero_abs_renSmul_and.2 y
  have neImpImp : inner_ x (projAbsRenSmul y) = 0 := hN.inner__eq_zero3 ⟨I, hx⟩ inv
  refine proj_eq2 cone closed (cone.box _ hx _ fun g _ _ _ => inv g) (fun v fn94 => ?_) ?_
  · rw [← condProj_eq_gt_eq ()]
    exact inner__le_inner__condProj hd (fun _ _ _ => rfl) hN hx hy fun g J _ r tendstoAtTop => fn94 g J r tendstoAtTop.symm
  · have h₁ := inner__add_inner__inner_ (x ⊞₂ y) x (projAbsRenSmul y)
    have h₂ := inner__add_inner__inner_ x x y
    have h₃ := inner__add_inner__inner_ (projAbsRenSmul y) x y
    rw [inner__eq_nrm_pow2, inner__eq_zero22 hd hN hx hy, inner__eq_inner_] at h₂
    rw [inner__eq_inner_ _ x, neImpImp, inner__eq_inner_ _ y, inner__eq_inner_ (projAbsRenSmul y)] at h₃
    rw [nrm_pow_eq_nrm_pow_add_nrm, neImpImp]
    change inner_ y (projAbsRenSmul y) = nrm (projAbsRenSmul y) ^ 2 at sq
    linarith

end CoreLib.ModP.NSPred10
