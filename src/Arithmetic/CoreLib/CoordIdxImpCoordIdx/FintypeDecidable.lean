module

public import Arithmetic.CoreLib.FintypeDecidableEqFintypeImpImpCoordIdx
import Arithmetic.CoreLib.FinsetImpPos.TendstoFintypeDecidableEq
import Arithmetic.CoreLib.CoordIdxImpCoordIdx.EqEqEqAuxUniv
import Arithmetic.CoreLib.AbsAbs.StructEvalOneStep
import Arithmetic.CoreLib.GaussianRealRealIciEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

private theorem dist_ge_zero_smul {X : Type*} [MetricSpace X] [MetricCone X] [Convexity X] (x y : X) :
    dist (x ⊞₂ y) ((2 : ℝ≥0) • x) = dist x y := by
  rw [box, MetricCone.dist_smul_eq_mul_dist, dist_comm, mid, dist_geodPt_eq_mul_dist x y ⟨by norm_num, by norm_num⟩]
  push_cast
  ring

namespace CoordIdxImpCoordIdx
variable (P : CoordIdxImpCoordIdx) (W : ℕ → FinsetImpPos) (𝒰 : Ultrafilter ℕ)
theorem fintypeDecidable40 : ∃ J Δ, P.FintypeDecidableEqFintypeImpImpCoordIdx W 𝒰 J Δ :=
  ⟨_, fun ℓ _ _ s => fn139 𝒰 fun i => P.Δ ℓ (s.eqGtDefDefRescaleImpImp (W i).eqEq17), fun s hs =>
    ⟨(P.tendstoFintype_eq_gt_eq P.model.mul_one_mul 𝒰 W).tendsto s hs,
      fun _ hℓ => (P.tendstoFintype_eq_gt_eq (P.model.fintypeDecidable47 hℓ) 𝒰 W).tendsto s hs⟩⟩
theorem joint_eqEq_eq_lawOn (W : FinsetImpPos) {x x' : VarPath CoordIdx} (hx : x.IsTame) (hx' : x'.IsTame) :
    RFiltration.joint (P.F (W.eqEq17 x)) (P.F (W.eqEq17 x')) = W.lawOn (RFiltration.joint (P.F x) (P.F x')) := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  rw [W.eqEq_eq_aux_univ, W.eqEq_eq_aux_univ, FinsetImpPos.lawOn]
  exact P.joint_aux_eq_joint_eq_gt (I := I ∪ I') (hI.tame2 Finset.subset_union_left) (hI'.tame2 Finset.subset_union_right)
    (c := fun c : W.s => c.1) Subtype.val_injective (w := fun c : W.s => W.w c) (fun c => W.pos c c.2) Finset.univ

variable {W} in
private theorem eq_of_exists5 (hW : FinsetImpPos.Zero6 W) {x x' : VarPath CoordIdx} (hx : x.IsTame) (hx' : x'.IsTame) :
    ∃ p q r : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂ RFiltration.joint (P.F ((W i).eqEq17 x)) (P.F ((W i).eqEq17 x'))) atTop
          (𝓝 (∫ z, f z ∂gaussianRealZeroOneProdGaussianReal p q r)) := by
  have h2 : MemLp id 2 (RFiltration.joint (P.F x) (P.F x')) := memLp_prod_iff.2 ⟨RFiltration.memLp_eq_gt_one _ _, RFiltration.memLp_eq_gt_joint _ _⟩
  have h0 : ∫ z, z ∂ RFiltration.joint (P.F x) (P.F x') = 0 := by
    rw [← Prod.mk_zero_zero, ← (P.rep.average_eq2 plusImp_isTame_varPath_imp P.model hx).1]
    nth_rw 2 [(P.rep.average_eq2 plusImp_isTame_varPath_imp P.model hx).1]
    rw [← (P.rep.average_eq2 plusImp_isTame_varPath_imp P.model hx').1, RFiltration.average_eq_integral_one_joint _ (P.F x'), RFiltration.average_eq_integral_joint (P.F x),
      ← integral_pair (RFiltration.integrable_eq_gt_one_joint _ _) (RFiltration.integrable_eq_gt_joint _ _)]
  obtain ⟨p, q, r, hp, hq, hr, lim⟩ := hW.tendsto_eq_gt_integral_of_exists_pow _ h2 h0
  refine ⟨p, q, r, ?_, fun f C hf bound => ?_⟩
  · have sq₁ := (RFiltration.memLp_eq_gt_one (P.F x) (P.F x')).integrable_sq
    have sq₂ := (RFiltration.memLp_eq_gt_joint (P.F x) (P.F x')).integrable_sq
    have sumImpFinImpProd := (RFiltration.integrable_eq_gt_one_mul_joint (P.F x) (P.F x')).const_mul 2
    have expand : ∀ z : ℝ × ℝ, (z.1 - z.2) ^ 2 = z.1 ^ 2 - 2 * (z.1 * z.2) + z.2 ^ 2 := fun z => by ring
    have left : Integrable (fun z : ℝ × ℝ => z.1 ^ 2 - 2 * (z.1 * z.2)) _ := sq₁.sub sumImpFinImpProd
    rw [RFiltration.dist_pow_eq_integral_pow]
    simp only [expand]
    rw [integral_add left sq₂, integral_sub sq₁ sumImpFinImpProd, integral_const_mul, ← hp, ← hq, ← hr]
    ring
  · simpa only [P.joint_eqEq_eq_lawOn _ hx hx', integral_gaussianReal_eq_integral_mul_one_mul p q r hf] using lim f C hf bound

variable {P W 𝒰} {J : ImpImpImpStructure CoordIdx} {Δ : ℕ → ImpImpImpStructure CoordIdx} (hl : P.FintypeDecidableEqFintypeImpImpCoordIdx W 𝒰 J Δ)
  (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hW : FinsetImpPos.Zero6 W)
include hl h𝒰 hW

private theorem FintypeDecidableEqFintypeImpImpCoordIdx.paired {x x' : VarPath CoordIdx} (hx : x.IsTame) (hx' : x'.IsTame) (ϑ : ℝ) :
    J (ImpImp4.paired x x' ϑ) = ϑ + integralMaxMul (dist (P.F x) (P.F x')) ϑ := by
  obtain ⟨p, q, r, hd, lim⟩ := P.eq_of_exists5 hW hx hx'
  have bound : ∀ z : ℝ × ℝ, |max (z.1 - z.2 - ϑ) 0| ≤ (2 + |ϑ|) * (1 + ‖z‖) := fun z => by
    have h₁ := (le_abs_self z.1).trans (norm_fst_le z)
    have h₂ := (neg_le_abs z.2).trans (norm_snd_le z)
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    nlinarith [neg_le_abs ϑ, abs_nonneg ϑ, norm_nonneg z]
  have subSub := ((lim _ _ (by fun_prop) bound).mono_left h𝒰).const_add ϑ
  rw [integral_max_one_sub_zero_gaussianReal_eq hd] at subSub
  have valid : (ImpImp4.paired x x' ϑ).AndAnd VarPath.IsTame :=
    ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩
  refine tendsto_nhds_unique ((hl _ valid).1.congr fun i => ?_) subSub
  rw [(W i).paired_eqGt_eqEq_eq]
  exact P.rep.paired_eq_paired3 plusImp_isTame_varPath_imp P.model ((W i).eqEq_isTame hx) ((W i).eqEq_isTame hx') ϑ

theorem FintypeDecidableEqFintypeImpImpCoordIdx.structUnit : StructUnitFintype VarPath.IsTame J Δ :=
  have lim : TendstoFintypeDecidableEq2 𝒰 W P.J J := ⟨fun s hs => (hl s hs).1⟩
  { field133 := lim.field133 P.model.field133
    struct4 := lim.struct4 P.model.struct4 fun ℓ hℓ => ⟨fun s hs => (hl s hs).2 ℓ hℓ⟩
    unit := fun _ k q hq hs hs' => lim.eq hs' hs fun i =>
      P.model.unit _ k q hq ((W i).eqGt_eqEq_andAnd_isTame hs) ((W i).eqGt_eqEq_andAnd_isTame hs')
    scale := fun s _ hξ hs => lim.rescaleBy P.model s hξ hs
    convex := fun s hs => lim.convexOn_univ_eq_gt_defRescale P.model s hs
    pair := fun _ _ _ ϑ hx hx' hc => by
      rw [← P.rep.dist_eq_distOn plusImp_isTame_varPath_imp P.model hx hx' hc]
      exact hl.paired h𝒰 hW hx hx' ϑ }
variable {M : FinSystem.{0} ℚ} {F : VarPath CoordIdx → M.F} (r : Struct41 VarPath.IsTame J M F)
include r

private theorem FintypeDecidableEqFintypeImpImpCoordIdx.tendsto_eq_gt_dimOf_eq_eval_oneStep {ι : Type} [Fintype ι] (w : AbsAbs ℚ ({x : VarPath CoordIdx // x.IsTame} × ℝ) ι) :
    Tendsto (fun i => FinSystem.dimOf (M := P.M) (w.eval (oneStepCoreLib2 VarPath.IsTame fun x => P.F ((W i).eqEq17 x)))) 𝒰
      (𝓝 (FinSystem.dimOf (M := M) (w.eval (oneStepCoreLib2 VarPath.IsTame F)))) := by
  refine r.tendsto_eq_gt_dimOf_eq_eval_oneStep plusImp_isTame_varPath_imp (hl.structUnit h𝒰 hW) _ VarPath.IsTame (fun _ h => h) plusImp_isTame_varPath_imp.zero
    (fun _ => P.M) (fun _ => P.rep.mass) _ (fun i => by rw [(W i).eqEq_trivObj_eq_trivObj, P.rep.zero]) (fun s hs => ?_) w
  refine (hl s hs).1.congr fun i => ?_
  rw [← P.rep.deg _ ((W i).eqGt_eqEq_andAnd_isTame hs), finiteEq_eq_gt, finiteEq_eq_gt]
  rfl

private theorem FintypeDecidableEqFintypeImpImpCoordIdx.eq420 {x x' : VarPath CoordIdx} (hx : x.IsTame) (hx' : x'.IsTame) :
    ∃ p q s : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + s ^ 2 ∧ RFiltration.joint (F x) (F x') = gaussianRealZeroOneProdGaussianReal p q s := by
  obtain ⟨p, q, s, hd, lim⟩ := P.eq_of_exists5 hW hx hx'
  refine ⟨p, q, s, hd, eq223 (l := 𝒰)
    (fun i => RFiltration.joint (P.F ((W i).eqEq17 x)) (P.F ((W i).eqEq17 x'))) (fun a b => ?_) fun f hf bound => ?_⟩
  · simp only [RFiltration.joint_real_ici_eq_step]
    have word := hl.tendsto_eq_gt_dimOf_eq_eval_oneStep h𝒰 hW r ((AbsAbs.gen (⟨x, hx⟩, a)).inf (.gen (⟨x', hx'⟩, b)))
    simp only [AbsAbs.eval, oneStepCoreLib2] at word
    exact word
  · have fn166 : ∀ z : ℝ × ℝ, |f z| ≤ 1 * (1 + ‖z‖) := fun z => by linarith [bound z, norm_nonneg z]
    exact (lim f 1 hf fn166).mono_left h𝒰

theorem FintypeDecidableEqFintypeImpImpCoordIdx.dist_eq_dist10 {x x' : VarPath CoordIdx} (hx : x.IsTame) (hx' : x'.IsTame) :
    dist (F x) (F x') = dist (P.F x) (P.F x') := by
  obtain ⟨p, q, s, hd, law⟩ := hl.eq420 h𝒰 hW r hx hx'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, hd, RFiltration.dist_pow_eq_integral_pow, law, integral_one_sub_pow]
theorem FintypeDecidableEqFintypeImpImpCoordIdx.eq_eq6 (x x' : VarPath CoordIdx) (hx : x.IsTame) (hx' : x'.IsTame) : ∃ p q r, ∀ a b,
    FinSystem.dimOf (M := M) ((F x).step a ⊓ (F x').step b) = gaussianRealZeroOne p q r a b := by
  obtain ⟨p, q, s, -, law⟩ := hl.eq420 h𝒰 hW r hx hx'
  exact ⟨p, q, s, fun a b => by rw [← gaussianReal_real_ici_eq, ← law, RFiltration.joint_real_ici_eq_step]; rfl⟩
theorem FintypeDecidableEqFintypeImpImpCoordIdx.aux5 : FinsetDisjointImp VarPath.IsTame F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, on⟩ := struct_eval_oneStep hS
  obtain ⟨w', rfl, field137⟩ := struct_eval_oneStep hT
  obtain ⟨v, fn94⟩ := w.eq357 w'
  have step : ∀ i {A : Finset CoordIdx} (x : VarPath CoordIdx) (a : ℝ), x.IsTame → x.Tame A →
      (P.F ((W i).eqEq17 x)).step a ∈ absExistsAnd VarPath.IsTame P.F ((W i).oneEq A) :=
    fun i _ x a hx hA => ⟨_, a, (W i).eqEq_isTame hx, (W i).eqEq_tame hA, rfl⟩
  have lim := hl.tendsto_eq_gt_dimOf_eq_eval_oneStep h𝒰 hW r v
  rw [fn94 M.toLatticeSystem] at lim
  refine tendsto_nhds_unique (lim.congr fun i => ?_)
    ((hl.tendsto_eq_gt_dimOf_eq_eval_oneStep h𝒰 hW r w).mul (hl.tendsto_eq_gt_dimOf_eq_eval_oneStep h𝒰 hW r w'))
  rw [fn94 P.M.toLatticeSystem]
  exact P.prod _ _ ((W i).disjoint_oneEq2 hd) _ _ (on _ _ _ (step i)) (field137 _ _ _ (step i))

private theorem FintypeDecidableEqFintypeImpImpCoordIdx.eq298 {y x x' : VarPath CoordIdx} (hy : y.IsTame) (hx : x.IsTame) (hx' : x'.IsTame)
    (h : P.F y = P.F x ⊞₂ P.F x') : F y = F x ⊞₂ F x' := by
  have double : ∀ {z : VarPath CoordIdx}, z.IsTame → dist (F y) ((2 : ℝ≥0) • F z) = dist (P.F y) ((2 : ℝ≥0) • P.F z) :=
    fun hz => by
      rw [← r.rescaleBy_eq_smul plusImp_isTame_varPath_imp (hl.structUnit h𝒰 hW) hz two_ne_zero,
        ← P.rep.rescaleBy_eq_smul plusImp_isTame_varPath_imp P.model hz two_ne_zero]
      exact hl.dist_eq_dist10 h𝒰 hW r hy (plusImp_isTame_varPath_imp.scale hz (by norm_num))
  refine eq267 ?_ ?_
  · rw [double hx, h, dist_ge_zero_smul, hl.dist_eq_dist10 h𝒰 hW r hx hx']
  · rw [double hx', h, eq70, dist_ge_zero_smul, hl.dist_eq_dist10 h𝒰 hW r hx hx', dist_comm]

theorem FintypeDecidableEqFintypeImpImpCoordIdx.add (I I' : Finset CoordIdx) (x x' : VarPath CoordIdx) (hx : x.Tame I) (hx' : x'.Tame I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  hl.eq298 h𝒰 hW r ⟨_, hx.add hx' hd⟩ ⟨I, hx⟩ ⟨I', hx'⟩ (P.add I I' x x' hx hx' hd)
theorem FintypeDecidableEqFintypeImpImpCoordIdx.lift (ϱ : ℝ≥0) (I : Finset CoordIdx) (x : VarPath CoordIdx) (hx : x.Tame I) :
    F (x.lift ϱ I) = (ϱ • F (VarPath.F (ofCoords I))) ⊞₂ F x := by
  rcases eq_or_ne ϱ 0 with rfl | ne
  · rw [NNReal.coe_zero, hx.lift_zero_eq, MetricCone.zero_ge_zero_smul, zero_eq10]
  have top : (VarPath.F (ofCoords I)).IsTame := ⟨I, VarPath.tame4 le_rfl⟩
  rw [← r.rescaleBy_eq_smul plusImp_isTame_varPath_imp (hl.structUnit h𝒰 hW) top ne]
  refine hl.eq298 h𝒰 hW r ⟨I, hx.lift ϱ.2⟩ (plusImp_isTame_varPath_imp.scale top (by positivity)) ⟨I, hx⟩ ?_
  rw [P.rep.rescaleBy_eq_smul plusImp_isTame_varPath_imp P.model top ne, P.lift ϱ I x hx]
theorem FintypeDecidableEqFintypeImpImpCoordIdx.aux67 (ϱ : ℝ≥0) (I : Finset CoordIdx) (x x' : VarPath CoordIdx) (hx : x.Tame I) (hx' : x'.Tame I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') :=
  (hl.dist_eq_dist10 h𝒰 hW r ⟨I, hx.lift ϱ.2⟩ ⟨I, hx'.lift ϱ.2⟩).trans
    ((P.aux67 ϱ I x x' hx hx').trans (hl.dist_eq_dist10 h𝒰 hW r ⟨I, hx⟩ ⟨I, hx'⟩).symm)
end CoordIdxImpCoordIdx

end CoreLib
