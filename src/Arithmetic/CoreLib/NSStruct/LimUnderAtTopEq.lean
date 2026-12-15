module

public import Arithmetic.CoreLib.VarPath.Disjoint
import Arithmetic.CoreLib.NSStruct.ContinuousAtEqGtGaussianReal
import Arithmetic.CoreLib.NSAlongEqGt.ISupEqTopEq
import Arithmetic.CoreLib.AbsAbs.StructEvalOneStep
import Arithmetic.CoreLib.RFiltration.TendstoEqGtSpread

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.NSStruct2
open MetricCone VarPath ModularVal

variable {I : Finset CoordIdx} {x x' : VarPath CoordIdx}

theorem trivObj_varPath_coordIdx_pull (k : ℕ) : (trivObj : VarPath CoordIdx).pull k = trivObj := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [pull, trivObj, F, ht, ite_true]
  · simp only [pull, trivObj, F, ht, ite_false, ite_self]
    rfl

theorem pull_posPath (hx : x.PosPath) (k : ℕ) : (x.pull k).PosPath := let ⟨_, h⟩ := hx.1; (pull_posPath_and_pull_tame k hx h).1

theorem tameAnd (h : x.Tame I) : TameAndTame I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun le => sup_le_sup_right (h.mono le) _)
    fun le => sup_le_sup_right (h.mono le) _⟩

theorem tendsto_eq_gt_pull (hx : x.PosPath) : Tendsto (fun k => (x.pull k).norm) atTop (𝓝 x.norm) := by
  obtain ⟨I, h⟩ := hx.1
  have lim := (tendsto_eq_gt_innerOn_pull_atTop_innerOn hx hx (tameAnd h)).sqrt
  simpa only [← h.norm_pow_eq_innerOn, fun k => (pull_posPath_and_pull_tame k hx h).2.norm_pow_eq_innerOn.symm, Real.sqrt_sq (VarPath.zero_le_norm _)] using lim

theorem abs_dimOf_iSup_sub {M : FinSystem.{0} ℚ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (U V : κ → M.Sub Unit) : |FinSystem.dimOf (iSupAlongEq v U) - FinSystem.dimOf (iSupAlongEq v V)| ≤ ∑ i, spread (U i) (V i) := by
  have fn230 : ∀ U V : κ → M.Sub Unit, FinSystem.dimOf (iSupAlongEq v U) - FinSystem.dimOf (iSupAlongEq v V) ≤ ∑ i, spread (U i) (V i) :=
    fun U V => (NSAlongEqGt2.dimOf_iSup_sub_dimOf_iSup_le_sum v U V).trans (Finset.sum_le_sum fun i _ => by
      rw [spread_eq_rel_add]; exact le_add_of_nonneg_right (zero_le_rel _ _))
  exact abs_sub_le_iff.2 ⟨fn230 U V, by simpa only [spread_eq_spread2] using fn230 V U⟩

variable (m : FinSystemZeroMass BitIdx)

def limUnderAtTopEq (x : VarPath CoordIdx) : m.M.F := limUnder atTop fun k => m.F (x.pull k)

theorem tendsto_eq_gt_pull_atTop_limUnder (hx : x.PosPath) : Tendsto (fun k => m.F (x.pull k)) atTop (𝓝 (limUnderAtTopEq m x)) :=
  haveI := RFiltration.completeSpace2 (L := m.M.Sub Unit)
  (m.cauchySeq_eq_gt_pull hx).tendsto_limUnder

theorem limUnder_trivObj_eq_trivObj : limUnderAtTopEq m trivObj = m.F trivObj :=
  tendsto_nhds_unique (tendsto_eq_gt_pull_atTop_limUnder m plusImp_posPath_varPath_imp.zero) (by simpa only [trivObj_varPath_coordIdx_pull] using tendsto_const_nhds)

theorem limUnder_step_eq_gaussianReal (hx : x.PosPath) (ne : x ≠ trivObj) (b : ℝ) : val ((limUnderAtTopEq m x).step b) = gaussianRealZeroOneRealAbs x.norm b := by
  have pos : x.norm ≠ 0 := fun e => ne (hx.1.norm_eq_zero_iff_eq_trivObj.1 e)
  refine RFiltration.step_eq (L := m.M.Sub Unit) m.mass (tendsto_eq_gt_pull_atTop_limUnder m hx)
    (continuous_iff_continuousAt.2 fun c =>
      (continuousAt_eq_gt_gaussianReal pos c).comp (continuousAt_const.prodMk continuousAt_id)) (fun c => ?_) b
  refine ((continuousAt_eq_gt_gaussianReal pos c).tendsto.comp
    ((tendsto_eq_gt_pull hx).prodMk_nhds tendsto_const_nhds)).congr fun k => ?_
  exact (m.rep.dimOf_step_eq_gaussianReal_norm plusImp_posPath_varPath_imp m.structUnit (pull_posPath hx k) c).symm

structure Struct40 (y : ℕ → VarPath BitIdx) (x : VarPath CoordIdx) : Prop where
  chain : x.PosPath
  tendsto : Tendsto (fun k => m.F (y k)) atTop (𝓝 (limUnderAtTopEq m x))
  zero : x = trivObj → ∀ k, y k = trivObj

theorem struct_eq_gt_pull (hx : x.PosPath) : Struct40 m (fun k => x.pull k) x :=
  ⟨hx, tendsto_eq_gt_pull_atTop_limUnder m hx, fun e k => e ▸ trivObj_varPath_coordIdx_pull k⟩

variable {m} in
theorem Struct40.tendsto_eq_gt_spread6 {y : ℕ → VarPath BitIdx} (h : Struct40 m y x) (b : ℝ) :
    Tendsto (fun k => spread ((m.F (y k)).step b) ((limUnderAtTopEq m x).step b)) atTop (𝓝 0) := by
  by_cases e : x = VarPath.trivObj
  · simpa only [h.zero e, e, limUnder_trivObj_eq_trivObj, spread_eq_zero] using tendsto_const_nhds
  refine RFiltration.tendsto_eq_gt_spread (L := m.M.Sub Unit) m.mass h.tendsto ?_
  simp only [limUnder_step_eq_gaussianReal m h.chain e]
  exact (continuousAt_eq_gt_gaussianReal (fun n => e (h.chain.1.norm_eq_zero_iff_eq_trivObj.1 n)) b).comp
    (continuousAt_const.prodMk continuousAt_id)

theorem perm_sample_bitIdx_isRenaming {κ : Type} [Finite κ] {x : κ → VarPath CoordIdx} (hx : ∀ i, (x i).PosPath)
    {g : Equiv.Perm (Sample CoordIdx)} (hg : IsRenaming g) : ∃ h : ℕ → Equiv.Perm (Sample BitIdx),
      (∀ k, IsRenaming (h k)) ∧ ∀ i, Struct40 m (fun k => ((x i).pull k).move (h k)) ((x i).move g) := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨I', on⟩ := and10 x fun i => (hx i).1
  obtain ⟨h, eq_gt_eq_gt2, lim⟩ := m.tendsto_eq_gt_dist_of_exists (hI.mono (Finset.subset_union_left (s₂ := I')))
  have chain := fun i => plusImp_posPath_varPath_imp.move (hx i) ⟨I, hI⟩
  refine ⟨h, eq_gt_eq_gt2, fun i => ⟨chain i, (tendsto_eq_gt_pull_atTop_limUnder m (chain i)).congr_dist
    (lim _ (hx i) ((on i).tame2 Finset.subset_union_right)), fun e k => ?_⟩⟩
  have : x i = VarPath.trivObj := by
    rw [← (hx i).1.norm_eq_zero_iff_eq_trivObj, ← (hx i).1.move_norm_eq_norm ⟨I, hI⟩, (chain i).1.norm_eq_zero_iff_eq_trivObj, e]
  rw [this, trivObj_varPath_coordIdx_pull, move_eq]

theorem tendsto_eq_gt_dimOf_iSup_eq_gt {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {x : κ → VarPath CoordIdx}
    {y : κ → ℕ → VarPath BitIdx} (h : ∀ i, Struct40 m (y i) (x i)) (a : κ → ℝ) :
    Tendsto (fun k => FinSystem.dimOf (iSupAlongEq v fun i => (m.F (y i k)).step (a i))) atTop
      (𝓝 (FinSystem.dimOf (iSupAlongEq v fun i => (limUnderAtTopEq m (x i)).step (a i)))) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun k => abs_dimOf_iSup_sub v _ _) ?_)
  simpa using tendsto_finsetSum Finset.univ fun i _ => (h i).tendsto_eq_gt_spread6 (a i)

theorem dimOf_iSup_eq_gt_limUnder_move_step {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → VarPath CoordIdx) (a : κ → ℝ)
    (g : Equiv.Perm (Sample CoordIdx)) (hx : ∀ i, (x i).PosPath) (hg : IsRenaming g) :
    FinSystem.dimOf (iSupAlongEq v fun i => (limUnderAtTopEq m ((x i).move g)).step (a i)) =
      FinSystem.dimOf (iSupAlongEq v fun i => (limUnderAtTopEq m (x i)).step (a i)) := by
  obtain ⟨h, eq_gt_eq_gt2, approx⟩ := perm_sample_bitIdx_isRenaming m hx hg
  exact tendsto_nhds_unique ((tendsto_eq_gt_dimOf_iSup_eq_gt m v approx a).congr fun k =>
    m.move v _ a (h k) (fun i => pull_posPath (hx i) k) (eq_gt_eq_gt2 k))
    (tendsto_eq_gt_dimOf_iSup_eq_gt m v (fun i => struct_eq_gt_pull m (hx i)) a)

theorem tendsto_eq_gt_dimOf_eq_eval_oneStep {ι : Type} [Fintype ι] (w : AbsAbs ℚ ({x : VarPath CoordIdx // x.PosPath} × ℝ) ι) :
    Tendsto (fun k => FinSystem.dimOf (M := m.M) (w.eval (oneStepCoreLib2 VarPath.PosPath fun x => m.F (x.pull k)))) atTop
      (𝓝 (FinSystem.dimOf (M := m.M) (w.eval (oneStepCoreLib2 VarPath.PosPath (limUnderAtTopEq m))))) := by
  obtain ⟨l, subLe⟩ := w.spread_eq_eval_le.{0}
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun k => (abs_sub_abs_le3 (L := m.M.Sub ι) _ _).trans (subLe _ _ _)) ?_)
  simpa [oneStepCoreLib2] using tendsto_list_sum l fun a _ => (struct_eq_gt_pull m a.1.2).tendsto_eq_gt_spread6 a.2

theorem norm_pow_eq_innerOn_and_norm_mul {N : Type} [Alphabet N] [DecidableEq N] {I : Finset N} {x x' : VarPath N}
    (hc : TameAndTame I x x') : x.norm ^ 2 = innerOn I x x ∧ x.norm * (innerOn I x x' / x.norm) = innerOn I x x' ∧
      (innerOn I x x' / x.norm) ^ 2 + √(innerOn I x' x' - (innerOn I x x' / x.norm) ^ 2) ^ 2 = innerOn I x' x' := by
  have root : √(innerOn I x x) = x.norm := by rw [← hc.1.norm_pow_eq_innerOn, Real.sqrt_sq x.zero_le_norm]
  exact root ▸ sqrt_pow_eq_and (hc.1.norm_pow_eq_innerOn ▸ sq_nonneg _) (hc.2.1.norm_pow_eq_innerOn ▸ sq_nonneg _) (innerOn_pow_le_innerOn hc.1 hc.2.1)

theorem tendsto_eq_gt_innerOn (hx : x.PosPath) (hx' : x'.PosPath) (hc : TameAndTame I x x') :
    Tendsto (fun k => innerOn (CoordIdx.fn190 k I) (x.pull k) (x'.pull k) / (x.pull k).norm) atTop
      (𝓝 (innerOn I x x' / x.norm)) := by
  by_cases e : x.norm = 0
  · have zero : ∀ k, (x.pull k).norm = 0 := fun k => by
      rw [(pull_posPath hx k).1.norm_eq_zero_iff_eq_trivObj, hx.1.norm_eq_zero_iff_eq_trivObj.1 e, trivObj_varPath_coordIdx_pull]
    simpa only [e, zero, div_zero] using tendsto_const_nhds
  · exact (tendsto_eq_gt_innerOn_pull_atTop_innerOn hx hx' hc).div (tendsto_eq_gt_pull hx) e

theorem finsetVar_posPath_limUnder : FinsetVarPathImp VarPath.PosPath (limUnderAtTopEq m) := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  have law : ∀ k, RFiltration.joint (m.F (x.pull k)) (m.F (x'.pull k)) = gaussianRealZeroOneProdGaussianReal _ _ _ := fun k =>
    have h := norm_pow_eq_innerOn_and_norm_mul (tameAnd_pull k hx hx' hc)
    RFiltration.joint_eq _ _ fun a b => (gaussianReal_real_ici_eq _ _ _ a b).trans (m.normal _ _ _ (pull_posPath hx k)
      (pull_posPath hx' k) (tameAnd_pull k hx hx' hc) _ _ _ h.1 h.2.1 h.2.2 a b).symm
  obtain ⟨h₁, h₂, h₃⟩ := norm_pow_eq_innerOn_and_norm_mul hc
  rw [← gaussianReal_real_ici_eq, gaussianReal_eq_gaussianReal (hp.trans h₁.symm) (hq.trans h₂.symm) (hr.trans h₃.symm),
    ← FinSystem.eq_dimOf, ← RFiltration.joint_real_ici_eq_step]
  congr 1
  refine eq223 (l := atTop) (fun k => RFiltration.joint (m.F (x.pull k)) (m.F (x'.pull k)))
    (fun a b => ?_) fun f hf bound => ?_
  · have word := tendsto_eq_gt_dimOf_eq_eval_oneStep m ((AbsAbs.gen (⟨x, hx⟩, a)).inf (.gen (⟨x', hx'⟩, b)))
    simp only [AbsAbs.eval, oneStepCoreLib2] at word
    simp only [RFiltration.joint_real_ici_eq_step]
    exact word
  · have h6 := tendsto_eq_gt_innerOn hx hx' hc
    simp only [law]
    exact tendsto_eq_gt_integral_gaussianReal_atTop (tendsto_eq_gt_pull hx) h6
      ((tendsto_eq_gt_innerOn_pull_atTop_innerOn hx' hx' (tameAnd hc.2.1)).sub (h6.pow 2)).sqrt hf bound

theorem limUnder_add_eq_limUnder (I I' : Finset CoordIdx) (x x' : VarPath CoordIdx) (hx : x.PosPath) (hx' : x'.PosPath) (on : x.Tame I)
    (field137 : x'.Tame I') (hd : Disjoint I I') : limUnderAtTopEq m (x.add x') = limUnderAtTopEq m x ⊞₂ limUnderAtTopEq m x' := by
  refine tendsto_nhds_unique (tendsto_eq_gt_pull_atTop_limUnder m (plusImp_posPath_varPath_imp.add hx hx' on field137 hd))
    (((continuous_eq_gt_one.tendsto _).comp ((tendsto_eq_gt_pull_atTop_limUnder m hx).prodMk_nhds (tendsto_eq_gt_pull_atTop_limUnder m hx'))).congr fun k => ?_)
  rw [add_pull_eq_pull]
  exact (m.add _ _ _ _ (pull_posPath hx k) (pull_posPath hx' k) (pull_posPath_and_pull_tame k hx on).2 (pull_posPath_and_pull_tame k hx' field137).2
    (disjoint6 k hd k)).symm

theorem finsetDisjoint_posPath_limUnder : FinsetDisjointImp VarPath.PosPath (limUnderAtTopEq m) := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, on⟩ := struct_eval_oneStep hS
  obtain ⟨w', rfl, field137⟩ := struct_eval_oneStep hT
  obtain ⟨v, fn94⟩ := w.eq357 w'
  have step : ∀ k {A : Finset CoordIdx} (x : VarPath CoordIdx) (a : ℝ), x.PosPath → x.Tame A →
      (m.F (x.pull k)).step a ∈ absExistsAnd VarPath.PosPath m.F (CoordIdx.fn190 k A) :=
    fun k _ x a hx hA => ⟨_, a, pull_posPath hx k, (pull_posPath_and_pull_tame k hx hA).2, rfl⟩
  have lim := tendsto_eq_gt_dimOf_eq_eval_oneStep m v
  rw [fn94 m.M.toLatticeSystem] at lim
  refine tendsto_nhds_unique (lim.congr fun k => ?_) ((tendsto_eq_gt_dimOf_eq_eval_oneStep m w).mul (tendsto_eq_gt_dimOf_eq_eval_oneStep m w'))
  rw [fn94 m.M.toLatticeSystem]
  exact m.prod _ _ (disjoint6 k hd k) _ _ (on _ _ _ (step k)) (field137 _ _ _ (step k))

end CoreLib.NSStruct2
