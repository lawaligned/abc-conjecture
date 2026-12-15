module

public import Arithmetic.CoreLib.ISupAlongEq
import Arithmetic.CoreLib.RFiltration.RealIciEqStep

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace CoreLib.Networks.NSNamesFilterSubset
universe u

variable {N : Type} [Alphabet N] [DecidableEq N] {I : Finset N} {x : VarPath N}

private theorem zero_le_entropy (I : Finset N) (Y : VarT N) : 0 ≤ entropy I Y :=
  Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) (by exact_mod_cast Finset.dens_le_one))

private theorem zero_le_innerOn (I : Finset N) (x : VarPath N) : 0 ≤ VarPath.innerOn I x x :=
  intervalIntegral.integral_nonneg (zero_le_entropy _ _) fun _ _ => mul_self_nonneg _

omit [DecidableEq N] in
private theorem tameAnd (h : x.Tame I) : VarPath.TameAndTame I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun e => sup_le_sup_right (h.mono e) _) fun e => sup_le_sup_right (h.mono e) _⟩

theorem average_eq_zero2 {K : Type} [Field K] {M : FinSystem.{u} K} {Q : VarPath N → Prop} {F : VarPath N → M.F}
    (h : FinsetVarPathImp Q F) (hx : Q x) (hI : x.Tame I) : (F x).average = 0 := by
  set p := √(VarPath.innerOn I x x)
  have sq : p ^ 2 = VarPath.innerOn I x x := Real.sq_sqrt (zero_le_innerOn I x)
  have law : (F x).lawOn = (gaussianReal 0 1).map fun z => p * z := RFiltration.lawOn_eq _ fun a => by
    have corner := h I x x hx hx (tameAnd hI) p p 0 sq (by rw [← sq, pow_two]) (by simp [sq]) a a
    have aux22 : {z : ℝ × ℝ | a ≤ p * z.1 ∧ a ≤ p * z.1 + 0 * z.2} = {z | a ≤ p * z} ×ˢ Set.univ := by
      ext
      simp
    rw [inf_idem, gaussianRealZeroOne, aux22, measureReal_prod_prod, probReal_univ, mul_one] at corner
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, FinSystem.eq_dimOf, corner]
    rfl
  rw [RFiltration.average, law, integral_map (by fun_prop) (by fun_prop), integral_const_mul, integral_id_gaussianReal, mul_zero]

end CoreLib.Networks.NSNamesFilterSubset
