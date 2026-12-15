module

public import Arithmetic.CoreLib.Full.NonemptyLocal
import Arithmetic.CoreLib.InclOfFintypeSub.InclOfStepZeroStep
import Arithmetic.CoreLib.EqOfDataAverage
import Arithmetic.CoreLib.Struct.OneOneEqPairedSub
import Arithmetic.CoreLib.Closed.TendstoEqGt
import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.EqGtSupEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

namespace Full

private theorem oneOne_eq_aux_average (Z : Full) {x x' : VarPath CoordIdx} (hx : x.IsTame) (hx' : x'.IsTame) (β β' : ℝ) :
    Z.J (ImpImp4.one_one2 x β x' β') = ((Z.F x).aux30 β ⊔ (Z.F x').aux30 β').average := by
  have units : ExistsEqOne (ImpImp4.one_one2 x β x' β').v := (ImpImp4.oneOne_andAnd hx hx' β β').2
  rw [← Z.rep.deg _ (ImpImp4.oneOne_andAnd hx hx' β β'), finiteEq_eq_gt, eq_ofData_average Z.rep.mass units]
  refine congrArg _ (RFiltration.ext (funext fun b => ?_))
  rw [ofData_step_eq_iSup, iSup_eq_castMat, LatticeSystem.Sub.eq_false_along_eq]
  exact congrArg₂ _ (LatticeSystem.Sub.along_unit_eq_gt_one_eq _) (LatticeSystem.Sub.along_unit_eq_gt_one_eq _)

namespace Local2
variable {Z : Full} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local2 ℓ)
include hℓ

private theorem rangeEq {x : VarPath CoordIdx} (hx : x.IsTame) : D.inclOf2.RangeEqGtPowerOf (Z.F x) (D.R.U x) := by
  simpa only [InclOfFintypeSub.RangeEqGtPowerOf, D.isTameImpInclOf x _ hx] using
    D.R.memAnd_range_eq_gt plusImp_isTame_varPath_imp (Z.model.fintypeDecidable47 hℓ).field133 (Z.finsetVar_isTame hℓ D.R) hx

private theorem powerOf_sub_powerOf_sub_eq {x x' : VarPath CoordIdx} (hx : x.IsTame) (hx' : x'.IsTame) (β β' : ℝ) :
    D.R.T.toSubUnitFintype.fn269 (D.R.T.powerOf (-β) (D.R.U x) ⊔ D.R.T.powerOf (-β') (D.R.U x')) =
      ((Z.F x).aux30 β ⊔ (Z.F x').aux30 β').average := by
  rw [← Z.oneOne_eq_aux_average hx hx', Z.model.field133.oneOne_eq_paired_sub hx hx', ← Z.paired_eq_paired3 hℓ D.R hx hx',
    ← (Z.model.fintypeDecidable47 hℓ).field133.oneOne_eq_paired_sub hx hx', ← D.R.value _ (ImpImp4.oneOne_andAnd hx hx' β β'), LatticeSystem.Sub.eq_false_along_eq]
  exact congrArg _ (congrArg₂ _ (LatticeSystem.Sub.along_unit_eq_gt_one_eq _).symm (LatticeSystem.Sub.along_unit_eq_gt_one_eq _).symm)

private theorem inclOf_step_le_powerOf2 {x x' : VarPath CoordIdx} (hx : x.IsTame) (hx' : x'.IsTame) (b b' t : ℝ) :
    D.inclOf2.inclOf ((Z.F x).step b ⊔ (Z.F x').step b') ≤ D.R.powerOfExpMul x b t ⊔ D.R.powerOfExpMul x' b' t := by
  have pos := Real.exp_pos t
  have plus : ∀ {y : VarPath CoordIdx}, y.IsTame → (y.rescaleBy (Real.exp t)).IsTame := fun hy => plusImp_isTame_varPath_imp.scale hy pos
  have step : ∀ {y : VarPath CoordIdx}, y.IsTame → ∀ a,
      ((Z.F (y.rescaleBy (Real.exp t))).aux30 (-(Real.exp t * a))).step 0 = (Z.F y).step a := fun {y} hy a => by
    have ne : (⟨Real.exp t, pos.le⟩ : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 pos.ne'
    have scale : Z.F (y.rescaleBy (Real.exp t)) = _ := Z.rep.rescaleBy_eq_smul plusImp_isTame_varPath_imp Z.model hy ne
    rw [RFiltration.aux_step_eq_step_sub, scale, RFiltration.smul_step_step ne, zero_sub, neg_neg]
    exact congrArg _ (mul_div_cancel_left₀ a pos.ne')
  have le := ((D.rangeEq hℓ (plus hx)).aux30 (-(Real.exp t * b))).inclOf_step_zero_step Z.rep.mass
    ((D.rangeEq hℓ (plus hx')).aux30 (-(Real.exp t * b'))) (D.powerOf_sub_powerOf_sub_eq hℓ (plus hx) (plus hx') _ _).ge
  rwa [step hx, step hx', neg_neg, neg_neg, inf_comm _ D.R.T.o, inf_comm _ D.R.T.o] at le

private theorem atTop_powerOf_eq_gt_window {x : VarPath CoordIdx} (hx : x.IsTame) (b φ : ℝ) :
    D.R.T.toLatticeSystemRelFintypeSubImp.Eq7 atTop (D.R.powerOfExpMul x b) fun _ => D.R.T.window φ (D.R.fn201 x b) := by
  refine (Closed2.memAnd_range_existsMem_range (fun t => (D.R.T.C Unit).inf_mem ?_ (D.R.T.fintypeMemPowerOf _ _ (D.R.mem _ ?_)))
    (D.R.antitone_powerOf plusImp_isTame_varPath_imp (Z.model.fintypeDecidable47 hℓ).field133 (Z.finsetVar_isTame hℓ D.R) hx b)).2 φ
  · exact D.R.U_zero ▸ D.R.mem _ plusImp_isTame_varPath_imp.zero
  · exact plusImp_isTame_varPath_imp.scale hx (Real.exp_pos t)

theorem inclOf_step_eq_inclOf {x x' : VarPath CoordIdx} (hx : x.IsTame) (hx' : x'.IsTame) (b b' : ℝ) :
    D.inclOf2.inclOf ((Z.F x).step b ⊔ (Z.F x').step b') =
      D.inclOf2.inclOf ((Z.F x).step b) ⊔ D.inclOf2.inclOf ((Z.F x').step b') := by
  have mem : ∀ S : Z.M.Sub Unit, D.inclOf2.inclOf S ∈ D.R.T.C Unit := fun S => (D.inclOf2.pure S).1.1
  refine le_antisymm (Closed2.le272 (mem _) ((D.R.T.C _).sup_mem (mem _) (mem _)) fun φ => ?_)
    (D.inclOf2.inclOf.mono.le_map_sup _ _)
  rw [D.isTameImpInclOf x b hx, D.isTameImpInclOf x' b' hx', Closed2.window, sup_sup_distrib_right]
  exact D.R.T.toLatticeSystemStrictFintypeSubRel.le93 (((D.atTop_powerOf_eq_gt_window hℓ hx b φ).aux20 (D.atTop_powerOf_eq_gt_window hℓ hx' b' φ)).mono
    (.of_forall (D.inclOf_step_le_powerOf2 hℓ hx hx' b b')) (.of_forall fun _ => le_rfl))

theorem eq_gt_pow_eq_gt_foldrAdd_ofFn {m : ℕ} (c : FinImpFinset m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → VarPath CoordIdx) (a : κ → ℝ) (h : ∀ i j, (x i j).Tame (c.I j)) :
    D.R.T.fn262 (LatticeSystem.Sub.fn46 v fun i => D.R.fn201 (c.pow (x i)) (a i)) =
      D.R.T.fn262 (LatticeSystem.Sub.fn46 v fun i => D.R.fn201 (VarPath.foldrAddTrivObj (List.ofFn (x i))) (a i)) := by
  have key := D.R.eq_gt_mul_eq_mul_eq_gt plusImp_isTame_varPath_imp (Z.model.fintypeDecidable47 hℓ).field133 (Z.finsetVar_isTame hℓ D.R)
    (arg48 := {y : Fin m → VarPath CoordIdx // ∀ j, (y j).Tame (c.I j)}) (fun y => VarPath.foldrAddTrivObj (List.ofFn y.1))
    (fun y => c.pow y.1) (fun y => (c.pow_isTame_and_foldrAdd y.2).2) (fun y => (c.pow_isTame_and_foldrAdd y.2).1)
    ⟨⟨fun _ => VarPath.trivObj, fun _ => VarPath.trivObj_varPath_tame⟩, c.pow_eq_gt_trivObj.2, c.pow_eq_gt_trivObj.1⟩ 1 one_pos
    (fun v y ξ β hξ fn94 => by
      simpa only [one_mul, (c.pow_eq_gt_rescaleBy (hξ _) _).1, (c.pow_eq_gt_rescaleBy (hξ _) _).2] using
        Z.primeImpFinImp ℓ hℓ c v (fun i j => ((y i).1 j).rescaleBy (ξ i)) β fn94 fun i j => ((y i).2 j).rescaleBy (hξ i))
    v (fun i => ⟨x i, h i⟩) a zero_le_one
  simp only [one_mul] at key
  exact key
end Local2
end Full

end CoreLib
