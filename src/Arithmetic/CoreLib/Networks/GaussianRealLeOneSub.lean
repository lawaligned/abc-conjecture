module

public import Arithmetic.CoreLib.Networks.EqOptionTrivObjEqvEq
public import Arithmetic.CoreLib.Networks.PairedEqPaired

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace CoreLib.Networks.NSAux5

variable {F F' : Flat} {I : Finset BitIdx} {x : VarPath BitIdx} {r : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)}

theorem aux_zero_eq_trivObj (x : VarPath BitIdx) : aux48 x 0 = VarPath.trivObj := ite_eq_left le_rfl

theorem field_pow_eq_innerOn (I : Finset BitIdx) (x : VarPath BitIdx) : field41 I x ^ 2 = VarPath.innerOn I x x :=
  Real.sq_sqrt (zero_le_innerOn I x)

theorem oneGe (h : FinsetBitIdxFintype F r) (hx : field45 I x)
    (one : ∀ y ≥ (0 : ℝ), r.one_one ⟨VarPath.trivObj, 0⟩ ⟨aux48 x y, 0⟩ = Real.exp (y ^ 2 * field41 I x ^ 2 / 2))
    (two : ∀ y ≥ (0 : ℝ), ∀ β, r.fn47 (fun _ : Unit => ⟨VarPath.trivObj, 0⟩)
      (fun o : Bool => if o then ⟨aux48 x y, β⟩ else ⟨VarPath.trivObj, 0⟩) = integralExpMax (y * field41 I x) β 0) :
    OneGeZero F I x where
  one y hy := by
    rw [← one y hy]
    refine (h I (fun _ : Unit => ⟨VarPath.trivObj, 0⟩) (fun _ : Unit => ⟨aux48 x y, 0⟩) 1 (fun _ => field_trivObj2 I)
      fun _ => hx.aux48 y).congr fun j => ?_
    simp only [neg_zero, zero_eq13]
    rw [eqGt_unit_eq_gt]
    exact paired_eq_paired one_pos eqOption_trivObj_eqvEq (eqv10 _)
  two y hy β := by
    rw [← two y hy β]
    refine (h I (fun _ : Unit => ⟨VarPath.trivObj, 0⟩) (fun o : Bool => if o then ⟨aux48 x y, β⟩ else ⟨VarPath.trivObj, 0⟩)
      (fun _ _ => 1) (fun _ => field_trivObj2 I) fun o => ?_).congr fun j => eqGt_eq_eqGt6 one_pos (fun _ => ?_)
        (fun o => ?_) _
    · cases o
      exacts [field_trivObj2 I, hx.aux48 y]
    · rw [neg_zero, zero_eq13]
      exact eqOption_trivObj_eqvEq
    · cases o
      · change ((eqOptionExistsMemAbbrev I j VarPath.trivObj).up 0).EqvEqEqLabelledNetwork
        rw [zero_eq13]
        exact eqOption_trivObj_eqvEq
      · exact eqv10 _

theorem field_bool_eq_gt (h0 : MoveFintypeImp r) (hx : field45 I x) :
    field4 r (fun _ : Bool => aux48 x) (fun _ : Bool => aux48 x) fun _ _ => VarPath.innerOn I x x :=
  h0.chain I (fun _ => x) (fun _ => hx.1) hx.tameAnd4

theorem oneGe2 (h : FinsetBitIdxFintype F r) (h0 : MoveFintypeImp r) (hx : field45 I x) : OneGeZero F I x := by
  have hf := field_bool_eq_gt h0 hx
  refine oneGe h hx (fun y hy => ?_) fun y hy β => ?_
  · rw [hf.oneOne_eq2 (fun _ => aux_zero_eq_trivObj x) (fun _ => aux_zero_eq_trivObj x) true hy, field_pow_eq_innerOn, sub_zero, zero_add]
  · exact hf.unit_eq_gt_zero_bool_eq_gt (fun _ => aux_zero_eq_trivObj x) (fun _ => aux_zero_eq_trivObj x) true hy β 0

theorem oneGe3 (hm : StructPlaneEq F F') (h : FinsetBitIdxFintype F r) (h0 : MoveFintypeImp r) (hx : field45 I x) : OneGeZero F' I x := by
  have hf := field_bool_eq_gt h0 hx
  refine oneGe (h.aux27 hm) hx (fun y hy => ?_) fun y hy β => ?_
  · rw [oneOne_zero_eq_oneOne, hf.oneOne_eq_exp_sub_add_pow_mul (fun _ => aux_zero_eq_trivObj x) (fun _ => aux_zero_eq_trivObj x) true hy, field_pow_eq_innerOn, sub_zero, zero_add]
  · refine Eq.trans ?_ (hf.bool_eq_gt_sub_unit_eq_gt (fun _ => aux_zero_eq_trivObj x) (fun _ => aux_zero_eq_trivObj x) true hy β 0)
    refine congrArg NNReal.toReal ((r.eq_sub_comp_sub_comp_transpose _ _ _).trans ?_)
    congr 1
    · funext o
      cases o <;> rfl
    · funext _
      simp [Tag.sub6]

theorem gaussianReal_le_one_sub {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : gaussianRealZeroOne2 σ b ≤ 1 - gaussianRealZeroOne2 σ (-b) := by
  have hmeas : MeasurableSet {z : ℝ | -b ≤ σ * z} := measurableSet_le measurable_const (by fun_prop)
  have hneg : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hsym : gaussianRealZeroOne2 σ b = (gaussianReal 0 1).real {z | σ * z ≤ -b} := by
    rw [← hneg, map_measureReal_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const), gaussianRealZeroOne2]
    congr 1
    ext z
    simp
  have hsub : {z | σ * z ≤ -b} ⊆ {z | -b ≤ σ * z}ᶜ ∪ {-b / σ} := fun z hz => by
    by_cases h : -b ≤ σ * z
    · exact Or.inr (eq_div_of_mul_eq hσ.ne' (by rw [mul_comm]; exact le_antisymm hz h))
    · exact Or.inl h
  have hatom : (gaussianReal 0 1).real {-b / σ} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [Measure.real, measure_singleton, ENNReal.toReal_zero]
  calc gaussianRealZeroOne2 σ b ≤ (gaussianReal 0 1).real ({z | -b ≤ σ * z}ᶜ ∪ {-b / σ}) := hsym ▸ measureReal_mono hsub
    _ ≤ (gaussianReal 0 1).real {z | -b ≤ σ * z}ᶜ + (gaussianReal 0 1).real {-b / σ} := measureReal_union_le _ _
    _ = 1 - gaussianRealZeroOne2 σ (-b) := by rw [probReal_compl_eq_one_sub hmeas, hatom, add_zero, gaussianRealZeroOne2]

end CoreLib.Networks.NSAux5
