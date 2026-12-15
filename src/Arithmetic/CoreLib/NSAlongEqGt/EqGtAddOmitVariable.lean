module

public import Arithmetic.CoreLib.NSAlongEqGt.PairedEqPaired
public import Arithmetic.CoreLib.NSAlongEqGt.FromColsOneEqGt

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace CoreLib.NSAlongEqGt

variable (Z : Full) {ℓ : ℕ} (hℓ : ℓ.Prime) (R : Closed2VarPathImp VarPath.IsTame (Z.Δ ℓ)) (hp : FinsetVarPathImpTameAndImp VarPath.IsTame (Z.Δ ℓ))
  {ρ κ : Type} [Fintype ρ] [Fintype κ]
include hℓ hp

theorem memAnd4 {x : VarPath CoordIdx} (hx : x.IsTame) (β : ℝ) : R.T.MemAndLe (R.fn201 x β) :=
  (R.memAnd4 plusImp_isTame_varPath_imp (Z.model.struct4.field133 ℓ hℓ) hp hx β).1

theorem eq_gt_mem_and (v : Matrix ρ κ ℤ) {x : κ → VarPath CoordIdx} (hx : ∀ i, (x i).IsTame) (b : κ → ℝ) :
    LatticeSystem.Sub.fn46 v (fun i => R.fn201 (x i) (b i)) ∈ R.T.C ρ ∧
      LatticeSystem.Sub.fn46 v (fun i => R.fn201 (x i) (b i)) ≤ R.T.o.pow ρ :=
  ⟨Closed2.mem60 v fun i => (memAnd4 Z hℓ R hp (hx i) _).1,
    le_pow17 v fun i => (memAnd4 Z hℓ R hp (hx i) _).2.1.trans (LatticeSystem.Sub.pow_unit_eq2 _).le⟩

theorem integral_eqGt_sub_lt [DecidableEq ρ] {s : ImpImp4 CoordIdx ρ κ} (hs : s.AndAnd VarPath.IsTame) :
    ∫ b, (R.T.fn262 (R.T.eq2 (R.eqGtSub2 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) = Z.J s := by
  obtain ⟨int, le_le⟩ := R.integrable_eq_gt_eqGt_of_integrable_eq plusImp_isTame_varPath_imp (Z.model.struct4.field133 ℓ hℓ) hp s hs
  have valid : ∀ {ξ : ℝ}, 0 < ξ → (s.rescaleBy ξ).AndAnd VarPath.IsTame :=
    fun hξ => ⟨fun i => plusImp_isTame_varPath_imp.scale (hs.1 i) hξ, hs.2⟩
  refine le_antisymm ?_ ?_
  ·
    have pos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => n.cast_add_one_pos
    have mem := fun b => eq_gt_mem_and Z hℓ R hp s.v hs.1 fun i => b - s.β i
    refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone (fun n : ℕ => (le_le _ 1 (pos n) one_pos).1) int
      (.of_forall fun b n n' h => ?_) (.of_forall fun b => ?_)) fun n => le43 fun ξ hξ =>
        (le_le _ ξ (pos n) hξ).2.1.trans ((Z.model.struct4.le ℓ hℓ _ (valid hξ)).trans (Z.model.scale s ξ hξ hs).le)
    · exact sub_le_sub_right (monotoneOn_eq_gt_div (mem b).1 (mem b).2 (pos n) (pos n') (by simpa using h)) _
    · exact ((Closed2.memAnd_and_le_and2 (mem b).1 (mem b).2).2.2.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).sub_const _
  ·
    obtain ⟨C, hC⟩ := sumMul_le s.v
    refine le43 (C := C / Real.log ℓ) fun ξ hξ => le_trans ?_ (le_le 1 ξ one_pos hξ).2.2
    rw [← Z.model.scale s ξ hξ hs, sub_le_comm, le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))]
    exact log_mul_sub_le Z hℓ (valid hξ) hC

variable (v : Matrix ρ κ ℤ) {x : κ → VarPath CoordIdx} (hx : ∀ i, (x i).IsTame) (b : κ → ℝ)

omit hℓ hp in
variable (x) in
def eqGtAddOmitVariable (t : ℝ) : ℝ := R.T.fn262 (R.T.eq2 (LatticeSystem.Sub.fn46 v fun i => R.fn201 (x i) (t + b i)))

omit hℓ hp in
variable (x) in
def dimOfEqGt2 (t : ℝ) : ℝ := FinSystem.dimOf (M := Z.M) (LatticeSystem.Sub.fn46 (castMat ℚ v) fun i => (Z.F (x i)).step (t + b i))

include hx
theorem antitone_eqGt3 : Antitone (eqGtAddOmitVariable Z R v x b) := fun _ _ h =>
  le228 (eq_gt_mem_and Z hℓ R hp v hx _).1 (eq_gt_mem_and Z hℓ R hp v hx _).1 (eq_gt_mem_and Z hℓ R hp v hx _).2
    (le230 v fun i => R.antitone6 plusImp_isTame_varPath_imp (Z.model.struct4.field133 ℓ hℓ) hp (hx i) (add_le_add h le_rfl))

omit hℓ hp hx in
theorem antitone_dimOf : Antitone (dimOfEqGt2 Z v x b) := fun _ _ h =>
  FinSystem.dimOf_le_dimOf2 (le230 _ fun i => (Z.F (x i)).anti (add_le_add h le_rfl))

theorem eqGt_sub_eqGt_zero {ε : ℝ} (hε : 0 < ε) : eqGtAddOmitVariable Z R v x b (-ε) - eqGtAddOmitVariable Z R v x b 0 ≤
    ∑ i, (gaussianRealZeroOneRealAbs (x i).norm (b i - ε) - gaussianRealZeroOneRealAbs (x i).norm (b i)) := by
  have hf := Z.model.struct4.field133 ℓ hℓ
  refine (sub_le_sum_sub v (fun i => memAnd4 Z hℓ R hp (hx i) _) (fun i => memAnd4 Z hℓ R hp (hx i) _)
    fun i => R.antitone6 plusImp_isTame_varPath_imp hf hp (hx i) (by linarith)).trans_eq ?_
  simp only [(R.memAnd4 plusImp_isTame_varPath_imp hf hp (hx _) _).2, zero_add, neg_add_eq_sub]

omit hℓ hp in
theorem dimOf_sub_dimOf_zero {ε : ℝ} (hε : 0 < ε) : dimOfEqGt2 Z v x b (-ε) - dimOfEqGt2 Z v x b 0 ≤
    ∑ i, (gaussianRealZeroOneRealAbs (x i).norm (b i - ε) - gaussianRealZeroOneRealAbs (x i).norm (b i)) := by
  refine (dimOf_eq_sub_dimOf_eq_le_sum _ fun i => (Z.F (x i)).anti (by linarith)).trans_eq ?_
  simp only [Z.rep.dimOf_step_eq_gaussianReal_norm plusImp_isTame_varPath_imp Z.model (hx _), zero_add, neg_add_eq_sub]

section Cut
variable [DecidableEq ρ]

omit hℓ hp hx in
variable (x) in
def zero3 (δ : ℝ) : ImpImp4 CoordIdx ρ (κ ⊕ ρ) :=
  ⟨Matrix.fromCols v 1, Sum.elim x fun _ => VarPath.trivObj, Sum.elim (fun i => -b i) fun _ => δ⟩

omit hℓ hp [Fintype ρ] [Fintype κ] in
theorem zero_andAnd_isTame (δ : ℝ) : (zero3 v x b δ).AndAnd VarPath.IsTame :=
  ⟨by rintro (i | j); exacts [hx i, plusImp_isTame_varPath_imp.zero], fun j => ⟨.inr j, fun _ => Matrix.one_apply⟩⟩

theorem eqGt_zero_eq_le (δ t : ℝ) : R.T.fn262 (R.T.eq2 (R.eqGtSub2 (zero3 v x b δ) t)) =
    if t ≤ δ then (Fintype.card ρ : ℝ) else eqGtAddOmitVariable Z R v x b t := by
  rw [Closed2VarPathImp.eqGtSub2, zero3, fromCols_one_eq_gt v fun _ => R.trivObj_eq_le_zero plusImp_isTame_varPath_imp (Z.model.struct4.field133 ℓ hℓ) hp (t - δ)]
  simp only [Sum.elim_inl, sub_neg_eq_add, sub_nonpos]
  split_ifs
  · rw [sup_eq_right.2 (eq_gt_mem_and Z hℓ R hp v hx _).2, pow_eq_card2]
  · rw [LatticeSystem.Sub.bot_sub_unit_pow, sup_bot_eq, eqGtAddOmitVariable]

omit hℓ hp hx in
theorem dimOf_zero_eq_gt (δ t : ℝ) : dimOfEqGt (zero3 v x b δ).v (fun i => Z.F ((zero3 v x b δ).x i)) (zero3 v x b δ).β t =
    (if t ≤ δ then (Fintype.card ρ : ℝ) else dimOfEqGt2 Z v x b t) - if t < 0 then (Fintype.card ρ : ℝ) else 0 := by
  have e : castMat ℚ (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) = Matrix.fromCols (castMat ℚ v) 1 := by
    rw [castMat, Matrix.fromCols_map, Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [dimOfEqGt, iSup_eq_castMat, zero3, e, fromCols_one_eq_gt (V := (Z.F VarPath.trivObj).step (t - δ)) _ fun _ => rfl,
    Z.rep.zero, RFiltration.zero_rFiltration_step_zero]
  simp only [Sum.elim_inl, sub_neg_eq_add, sub_nonpos]
  congr 1
  split_ifs
  · rw [LatticeSystem.Sub.pow_top_sub_unit_eq_top, sup_top_eq, FinSystem.dimOf_top_sub_eq, Z.rep.mass, mul_one]
  · rw [LatticeSystem.Sub.bot_sub_unit_pow, sup_bot_eq, dimOfEqGt2]

theorem integral_eqGt_eq_integral {s t : ℝ} (h : s ≤ t) :
    ∫ r in s..t, eqGtAddOmitVariable Z R v x b r = ∫ r in s..t, dimOfEqGt2 Z v x b r := by
  refine integral_eq_integral (e := fun t => if t < 0 then (Fintype.card ρ : ℝ) else 0) (m := Fintype.card ρ)
    (antitone_eqGt3 Z hℓ R hp v hx b) (antitone_dimOf Z v b) (fun δ => ?_) (fun δ => ?_) (fun δ => ?_) h
  · simpa only [eqGt_zero_eq_le Z hℓ R hp v hx] using
      (R.integrable_eq_gt_eqGt_of_integrable_eq plusImp_isTame_varPath_imp (Z.model.struct4.field133 ℓ hℓ) hp _ (zero_andAnd_isTame v hx b δ)).1
  · simp only [← dimOf_zero_eq_gt]
    exact integrable_dimOf2 Z.rep.mass (zero_andAnd_isTame v hx b δ).2 _ _
  · simp only [← dimOf_zero_eq_gt, ← eqGt_zero_eq_le Z hℓ R hp v hx]
    rw [integral_eqGt_sub_lt Z hℓ R hp (zero_andAnd_isTame v hx b δ), ← Z.rep.deg _ (zero_andAnd_isTame v hx b δ), finiteEq_eq_gt, fn254]
end Cut

theorem eqGt_zero_eq_dimOf : eqGtAddOmitVariable Z R v x b 0 = dimOfEqGt2 Z v x b 0 := by
  classical
  have tail := tendsto_finsetSum Finset.univ fun i _ =>
    (tendsto_eq_gt_gaussianReal (x i).norm (b i)).sub_const (gaussianRealZeroOneRealAbs (x i).norm (b i))
  simp only [sub_self, Finset.sum_const_zero] at tail
  exact le_antisymm
    (zero_le_zero (antitone_eqGt3 Z hℓ R hp v hx b) (antitone_dimOf Z v b)
      (integral_eqGt_eq_integral Z hℓ R hp v hx b) tail fun _ => dimOf_sub_dimOf_zero Z v hx b)
    (zero_le_zero (antitone_dimOf Z v b) (antitone_eqGt3 Z hℓ R hp v hx b)
      (fun h => (integral_eqGt_eq_integral Z hℓ R hp v hx b h).symm) tail fun _ => eqGt_sub_eqGt_zero Z hℓ R hp v hx b)

end CoreLib.NSAlongEqGt
