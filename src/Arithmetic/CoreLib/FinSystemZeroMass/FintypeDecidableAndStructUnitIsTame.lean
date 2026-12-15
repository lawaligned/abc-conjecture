module

public import Arithmetic.CoreLib.CoordIdxImpCoordIdx
import Arithmetic.CoreLib.NSLe.StructUnitIsTameLimUnderAtTop

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

namespace FinSystemZeroMass
variable (m : FinSystemZeroMass CoordIdx)
theorem fintypeDecidable_and_structUnit_isTame : ∃ (J : ImpImpImpStructure CoordIdx) (Δ : ℕ → ImpImpImpStructure CoordIdx), m.FintypeDecidableEqFintype20 J ∧ StructUnitFintype VarPath.IsTame J Δ :=
  ⟨_, _, fun _ _ => (NSLe.tendstoFintype_atTop_finiteEq_limUnder m).tendsto, NSLe.structUnit_isTame_limUnder_atTop m (𝒰 := (hyperfilter ℕ).map Nat.cast)
    (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)⟩

private def subSub (f : ImpImpImpStructure CoordIdx) (x x' : VarPath CoordIdx) (ϑ : ℝ) : ℝ :=
  (f (ImpImp4.paired x x' ϑ) - ϑ) + (f (ImpImp4.paired x' x ϑ) - ϑ)

private theorem dist_add_pow_eq_dist_pow_add {I I' : Finset CoordIdx} {x y x' y' : VarPath CoordIdx} (p3 : x.PosPath) (p4 : y.PosPath)
    (p5 : x'.PosPath) (p6 : y'.PosPath) (hx : x.Tame I) (hy : y.Tame I) (hx' : x'.Tame I') (hy' : y'.Tame I')
    (hd : Disjoint I I') :
    dist (m.F (x.add x')) (m.F (y.add y')) ^ 2 = dist (m.F x) (m.F y) ^ 2 + dist (m.F x') (m.F y') ^ 2 := by
  have mean := fun {z : VarPath CoordIdx} (hz : z.PosPath) => (m.rep.average_eq2 plusImp_posPath_varPath_imp m.structUnit hz).1
  rw [m.add I I' x x' p3 p5 hx hx' hd, m.add I I' y y' p4 p6 hy hy' hd]
  exact FinSystem.Indep.dist_pow_eq_dist_pow_add_dist (m.prod.aux451 hd) (LatticeSystem.closed2_eq_gt_abs _) (LatticeSystem.closed2_eq_gt_abs _) m.mass
    (fun a => .gen ⟨x, a, p3, hx, rfl⟩) (fun a => .gen ⟨x', a, p5, hx', rfl⟩) (fun a => .gen ⟨y, a, p4, hy, rfl⟩)
    (fun a => .gen ⟨y', a, p6, hy', rfl⟩) ((mean p3).trans (mean p4).symm)

private theorem finiteEq_paired_lift_sub {I : Finset CoordIdx} {x x' : VarPath CoordIdx} {r3 ϱ : ℝ}
    (h : NSLe.Le2 r3 I fun b : Bool => if b then x' else x) (h6 : r3 ≤ ϱ) (ϑ : ℝ) :
    finiteEqOfFinite m.F (ImpImp4.paired (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ ∈
      Set.Icc 0 (finiteEqOfFinite m.F (ImpImp4.paired (x.lift r3 I) (x'.lift r3 I) ϑ) - ϑ) := by
  have low := m.structUnit.field133.sum_le3 _ (fun _ => true)
    (NSLe.paired_andAnd (h.chain ϱ h6 false) (h.chain ϱ h6 true) ϑ) fun _ _ => rfl
  have h8 := NSLe.antitoneOn_eq_gt_finiteEq m (s := ImpImp4.paired x x' ϑ) h (fun _ => ⟨true, fun _ => rfl⟩)
    Set.self_mem_Ici h6 h6
  simp only [NSLe.paired_eq_paired_lift] at h8
  exact ⟨sub_nonneg.2 (by simpa [ImpImp4.paired] using low), sub_le_sub_right h8 ϑ⟩

variable {m} {J : ImpImpImpStructure CoordIdx} {Δ : ℕ → ImpImpImpStructure CoordIdx} (tendstoAtTop : m.FintypeDecidableEqFintype20 J) (h : StructUnitFintype VarPath.IsTame J Δ)
  {M : FinSystem.{0} ℚ} {F : VarPath CoordIdx → M.F} (r : Struct41 VarPath.IsTame J M F)

include tendstoAtTop in
private theorem FintypeDecidableEqFintype20.tendsto_eq_gt_finiteEq_paired_lift_atTop {I : Finset CoordIdx} {x x' : VarPath CoordIdx} (hx : x.Tame I) (hx' : x'.Tame I)
    (ϑ : ℝ) : Tendsto (fun ϱ : ℝ => finiteEqOfFinite m.F (ImpImp4.paired (x.lift ϱ I) (x'.lift ϱ I) ϑ)) atTop
      (𝓝 (J (ImpImp4.paired x x' ϑ))) := by
  simpa only [NSLe.paired_eq_paired_lift] using tendstoAtTop _ I (NSLe.paired_andAnd ⟨I, hx⟩ ⟨I, hx'⟩ ϑ) (NSLe.paired_supported hx hx' ϑ)

include tendstoAtTop h r
theorem FintypeDecidableEqFintype20.tendsto_eq_gt_dist2 {I : Finset CoordIdx} {x x' : VarPath CoordIdx} (hx : x.Tame I) (hx' : x'.Tame I) :
    Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I))) atTop (𝓝 (dist (F x) (F x'))) := by
  obtain ⟨r3, start⟩ := NSLe.aux417 (x := fun b : Bool => if b then x' else x) (by rintro (_ | _) <;> assumption)
  have start' : NSLe.Le2 r3 I fun b : Bool => if b then x else x' :=
    ⟨start.nonneg, by rintro (_ | _) <;> assumption, fun ϱ h6 => by
      rintro (_ | _)
      exacts [start.chain ϱ h6 true, start.chain ϱ h6 false]⟩
  have formula := fun ϱ h6 =>
    m.rep.dist_pow_eq_pow_add plusImp_posPath_varPath_imp m.structUnit (start.chain ϱ h6 false) (start.chain ϱ h6 true)
  have lim : Tendsto (fun ϱ : ℝ => ∫ ϑ in Set.Ioi 0, subSub (finiteEqOfFinite m.F) (x.lift ϱ I) (x'.lift ϱ I) ϑ) atTop
      (𝓝 (∫ ϑ in Set.Ioi 0, subSub J x x' ϑ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (subSub (finiteEqOfFinite m.F) (x.lift r3 I) (x'.lift r3 I))
      ((eventually_ge_atTop r3).mono fun ϱ h6 => (formula ϱ h6).1.aestronglyMeasurable)
      ((eventually_ge_atTop r3).mono fun ϱ h6 => .of_forall fun ϑ => ?_) (formula r3 le_rfl).1
      (.of_forall fun ϑ => ((tendstoAtTop.tendsto_eq_gt_finiteEq_paired_lift_atTop hx hx' ϑ).sub_const ϑ).add ((tendstoAtTop.tendsto_eq_gt_finiteEq_paired_lift_atTop hx' hx ϑ).sub_const ϑ))
    have left := m.finiteEq_paired_lift_sub start h6 ϑ
    have right := m.finiteEq_paired_lift_sub start' h6 ϑ
    exact (Real.norm_of_nonneg (add_nonneg left.1 right.1)).trans_le (add_le_add left.2 right.2)
  have limit : √(2 * ∫ ϑ in Set.Ioi 0, subSub J x x' ϑ) = dist (F x) (F x') :=
    (congrArg _ (r.dist_pow_eq_pow_add plusImp_isTame_varPath_imp h ⟨I, hx⟩ ⟨I, hx'⟩).2.symm).trans (Real.sqrt_sq dist_nonneg)
  refine limit ▸ (lim.const_mul 2).sqrt.congr' ((eventually_ge_atTop r3).mono fun ϱ h6 => ?_)
  exact (congrArg _ (formula ϱ h6).2.symm).trans (Real.sqrt_sq dist_nonneg)
theorem FintypeDecidableEqFintype20.aux67 (ϱ : ℝ≥0) (I : Finset CoordIdx) (x x' : VarPath CoordIdx) (hx : x.Tame I) (hx' : x'.Tame I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  have lim := tendstoAtTop.tendsto_eq_gt_dist2 h r (hx.lift ϱ.coe_nonneg) (hx'.lift ϱ.coe_nonneg)
  simp only [hx.lift_eq_lift_add, hx'.lift_eq_lift_add] at lim
  exact tendsto_nhds_unique lim ((tendstoAtTop.tendsto_eq_gt_dist2 h r hx hx').comp (tendsto_atTop_add_const_left _ _ tendsto_id))

private theorem FintypeDecidableEqFintype20.dist_add_pow_eq_dist_pow_add {I I' : Finset CoordIdx} {x y x' y' : VarPath CoordIdx} (hx : x.Tame I) (hy : y.Tame I)
    (hx' : x'.Tame I') (hy' : y'.Tame I') (hd : Disjoint I I') :
    dist (F (x.add x')) (F (y.add y')) ^ 2 = dist (F x) (F y) ^ 2 + dist (F x') (F y') ^ 2 := by
  refine tendsto_nhds_unique (((tendstoAtTop.tendsto_eq_gt_dist2 h r (hx.add hx' hd) (hy.add hy' hd)).pow 2).congr' ?_)
    (((tendstoAtTop.tendsto_eq_gt_dist2 h r hx hy).pow 2).add ((tendstoAtTop.tendsto_eq_gt_dist2 h r hx' hy').pow 2))
  filter_upwards [hx.lift_posPath, hy.lift_posPath, hx'.lift_posPath,
    hy'.lift_posPath, eventually_ge_atTop 0] with ϱ p3 p4 p5 p6 h6
  rw [VarPath.add_lift_union_eq hx hx' hd h6, VarPath.add_lift_union_eq hy hy' hd h6]
  exact m.dist_add_pow_eq_dist_pow_add p3 p4 p5 p6 (hx.lift h6) (hy.lift h6) (hx'.lift h6) (hy'.lift h6) hd

private theorem FintypeDecidableEqFintype20.dist_add_ge_zero {I I' : Finset CoordIdx} {x x' : VarPath CoordIdx} (hx : x.Tame I) (hx' : x'.Tame I')
    (hd : Disjoint I I') : dist (F (x.add x')) ((2 : ℝ≥0) • F x) = dist (F x) (F x') := by
  have double := tendstoAtTop.dist_add_pow_eq_dist_pow_add h r hx (hx.rescaleBy (ξ := (2 : ℝ≥0)) (by norm_num)) hx' VarPath.trivObj_varPath_tame hd
  have field16 := tendstoAtTop.dist_add_pow_eq_dist_pow_add h r hx VarPath.trivObj_varPath_tame VarPath.trivObj_varPath_tame hx' hd
  have fn201 : dist (F x) ((2 : ℝ≥0) • F x) = dist (F x) 0 := by
    simpa [show (1 : ℝ) - 2 = -1 by norm_num] using MetricCone.geZeroDist 1 2 (F x)
  rw [VarPath.add_trivObj_eq, r.rescaleBy_eq_smul plusImp_isTame_varPath_imp h ⟨I, hx⟩ two_ne_zero, fn201, r.zero] at double
  rw [VarPath.add_trivObj_eq, VarPath.add_comm', VarPath.add_trivObj_eq, r.zero, dist_comm 0] at field16
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (double.trans field16.symm)

theorem FintypeDecidableEqFintype20.add (I I' : Finset CoordIdx) (x x' : VarPath CoordIdx) (hx : x.Tame I) (hx' : x'.Tame I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  eq267 (tendstoAtTop.dist_add_ge_zero h r hx hx' hd)
    (by rw [VarPath.add_comm', tendstoAtTop.dist_add_ge_zero h r hx' hx hd.symm, dist_comm])

omit tendstoAtTop in
private theorem inner__eq_innerOn2 {I : Finset CoordIdx} {x x' : VarPath CoordIdx} (hc : VarPath.TameAndTame I x x') :
    inner_ (F x) (F x') = VarPath.innerOn I x x' := by
  rw [inner_, (r.average_eq2 plusImp_isTame_varPath_imp h ⟨I, hc.1⟩).2, (r.average_eq2 plusImp_isTame_varPath_imp h ⟨I, hc.2.1⟩).2,
    r.dist_eq_distOn plusImp_isTame_varPath_imp h ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ hc, VarPath.distOn_pow_eq_innerOn hc.1 hc.2.1, hc.1.norm_pow_eq_innerOn, hc.2.1.norm_pow_eq_innerOn]
  ring

theorem FintypeDecidableEqFintype20.lift (ϱ : ℝ≥0) (I : Finset CoordIdx) (x : VarPath CoordIdx) (hx : x.Tame I) :
    F (x.lift ϱ I) = (ϱ • F (VarPath.F (ofCoords I))) ⊞₂ F x := by
  have top : (VarPath.F (ofCoords I)).Tame I := VarPath.tame4 le_rfl
  have up : (x.lift ϱ I).Tame I := hx.lift ϱ.coe_nonneg
  have sq : ∀ {z : VarPath CoordIdx}, z.Tame I → nrm (F z) ^ 2 = VarPath.innerOn I z z := fun hz => by
    rw [(r.average_eq2 plusImp_isTame_varPath_imp h ⟨I, hz⟩).2, hz.norm_pow_eq_innerOn]
  have up_top := inner__eq_innerOn2 h r (hx.tameAnd_lift_and_tameAnd ϱ.coe_nonneg le_rfl).2.1
  have h8 := inner__eq_innerOn2 h r (hx.tameAnd_lift_and_tameAnd ϱ.coe_nonneg le_rfl).1
  have h9 := inner__eq_innerOn2 h r (hx.tameAnd_lift_and_tameAnd le_rfl le_rfl).2.1
  rw [hx.lift_zero_eq] at h8 h9
  have expand := fun {z : VarPath CoordIdx} (hz : z.Tame I) => VarPath.innerOn_lift_eq_mul hx hz ϱ.coe_nonneg
  have self : nrm (F (x.lift ϱ I)) ^ 2 =
      inner_ (F (x.lift ϱ I)) (ϱ • F (VarPath.F (ofCoords I))) + inner_ (F (x.lift ϱ I)) (F x) := by
    rw [sq up, expand up, inner__smul_eq_mul_inner_2, up_top, h8, VarPath.innerOn_eq_innerOn3 I _ (x.lift ϱ I),
      VarPath.innerOn_eq_innerOn3 I x]
  have box : nrm (ϱ • F (VarPath.F (ofCoords I)) ⊞₂ F x) ^ 2 = nrm (F (x.lift ϱ I)) ^ 2 := by
    rw [self, nrm_pow_eq_nrm_pow_add_nrm, nrm_smul_eq_mul_nrm, mul_pow, sq top, sq hx, inner__smul_eq_mul_inner_, inner__smul_eq_mul_inner_2, inner__eq_inner_ _ (F x), h9, up_top,
      h8, expand top, expand hx, VarPath.innerOn_eq_innerOn3 I x (VarPath.F _)]
    ring
  exact eq298 ((sq_eq_sq₀ (zero_le_nrm _) (zero_le_nrm _)).1 box).ge (box.trans self).le
end FinSystemZeroMass

end CoreLib
