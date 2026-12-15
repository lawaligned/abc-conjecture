module

public import Arithmetic.CoreLib.DegreeFn.DataFinStructMul
public import Arithmetic.CoreLib.NSAuxTruncLe.CastMatEqBinaryMonomialsOne
import Arithmetic.CoreLib.NSAddLeAdd.MemUnit
import Arithmetic.CoreLib.RFiltration.InnerConstEqMul
import Arithmetic.CoreLib.RFiltration.SmulAverageEqSmul
import Arithmetic.CoreLib.RFiltration.AverageEqAverageAddAverage

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.NSAuxTruncLe
open LatticeSystem LatticeSystem.Sub Closed2 ProjLine GlobalSystem MetricCone

section Place2
variable {𝔏 : Type} [ValLattice 𝔏] (v : Place2 𝔏) {z : RFiltration 𝔏}

theorem step_le_smul_step (z : RFiltration 𝔏) (q : ℝ≥0) (a : ℝ) : z.step a ≤ (q • z).step (q * a) := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [MetricCone.zero_smul', NNReal.coe_zero, zero_mul, RFiltration.zero_rFiltration_step_zero, ite_eq_left le_rfl]
    exact le_top
  · rw [RFiltration.smul_step_step hq, mul_div_cancel_left₀ a (NNReal.coe_ne_zero.2 hq)]

theorem powerOf_mul_inclOf_step_sub_le_powerOf (hz : (Set.range z.step).Finite) (q : ℝ≥0) (R i : ℝ) :
    v.T.powerOf (i * q) (v.inclOf (z.step (R - i))) ≤ v.T.powerOf (R * q) (v.rFiltrationImp (q • z)).pt.1 := by
  have mem : ∀ S, v.inclOf S ∈ v.T.C Unit := fun S => (v.pure S).1
  have h := (v.rFiltrationRangeStep _ (RFiltration.range_smul_step_finite hz q)).1 ⟨q * (R - i), rfl⟩
  rw [show i * q = R * q + -(q * (R - i)) by ring, powerOf_add_powerOf _ _ (mem _),
    powerOf_le_powerOf_iff _ (v.T.fintypeMemPowerOf _ _ (mem _)) (v.T.fintypeLe _ (v.rFiltrationImp (q • z)).pt.2)]
  exact ((powerOf_le_powerOf_iff _ (mem _) (mem _)).2 (v.inclOf.mono (step_le_smul_step z q _))).trans h

theorem sub_average_mul_sub {S : v.T.Sub Unit} (hS : v.T.MemAndLe S) (z : RFiltration 𝔏) (q : ℝ≥0) (R : ℝ) :
    (R - z.average) * q * v.T.fn262 S - (v.T.rel S (v.T.powerOf (R * q) (v.rFiltrationImp (q • z)).pt.1)).toReal ≤
      v.T.limUnderAtTopEqGtPow S (v.eq55 (q • z)).pt.1 := by
  have hL := (v.rFiltrationImp (q • z)).pt.2
  have h6 := powerOf_mem (R * q) hL
  have h := le_limUnder hS h6 (φ := 0) (X := S ⊓ v.T.powerOf (R * q) (v.rFiltrationImp (q • z)).pt.1)
    (inf_le_right.trans_eq (Closed2.pow_unit_eq2 _).symm) (by rw [neg_zero, powerOf_zero_eq2 hS.1]; exact inf_le_left)
    (by rw [v.T.fintypeSubRelEqRel]; exact NSAddLeAdd2.rel_ne6 hS.1 h6)
  rw [NSAddLeAdd2.eq_sub_rel_toReal inf_le_left, v.T.fintypeSubRelEqRel] at h
  rw [v.one_eq_powerOf_average, RFiltration.smul_average_eq_mul, show q * z.average = -((R - z.average) * q) + R * q by ring, powerOf_add_powerOf _ _ (v.T.fintypeLe _ hL),
    limUnder_powerOf_sub_eq hS h6]
  linarith
end Place2

variable {A : GlobalSystem} (d : DegreeFn A) {k : ℕ} (E : Data2FinImpMatrixFin A k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}

theorem aux_trunc_le_theoremPred (e n : ℕ) : aux23 (trunc ℤ n e) (E.fn138 e) ≤ (E.theoremPredEq e).fn125 1 n := by
  refine le_iSup_of_le e ?_
  rw [linFactor_one_matrix_fin_eq_one, pullback_one_matrix_eq, aux23, castMat_trunc_eq_trunc]
  exact map_le_map2 _ (E.le_add16 le_rfl)

theorem dimOf_eq_eq (h : E.Pred49 (u, 1)) (e : ℕ) : FinSystem.dimOf (aux23 (ev u e) (E.fn138 e)) = E.fn258 e := by
  rw [aux23, castMat_eq_binaryMonomials_one]
  exact E.dimOf_eq_eq h e

include d in
theorem padicValInt_mul_theoremPred_sub (h₀ : E.Pred49 (0, 1)) (hu : u ≠ 0) (hoff : E.Pred49 (u, 1)) (fin : A.RangeStepFinite z) (hz : IntegralIn z R)
    (e : ℕ) : padicValInt ℓ u * ((E.theoremPredEq e).sub3 1 z R - z.average * E.fn258 e) -
      2 * R * A.relInclOfMapCastMatInclOf ℓ (ev 0 e) (E.fn138 e) ≤
      A.inclOfOneDef ℓ (aux23 (ev u e) (E.fn138 e)) ((A.pl ℓ).eq55 ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have det : (1 : Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0 := by simp
  have key := rel_inclOf_aux_add ℓ hu (n := 2 * R) (U := fun i => z.step (R - i))
    (fun i j h => z.anti (sub_le_sub_left (Nat.cast_le.2 h) _))
    (by rw [← hz.2.1]; congr 1; push_cast; ring)
    (𝔫 := (A.pl ℓ).T.powerOf (R * (padicValInt ℓ u : ℝ≥0)) ((A.pl ℓ).rFiltrationImp ((padicValInt ℓ u : ℝ≥0) • z)).pt.1)
    (fun i => by rw [A.inclOfEqInclOf]; exact powerOf_mul_inclOf_step_sub_le_powerOf (A.pl ℓ) fin.1 (padicValInt ℓ u) R i)
    (Γ := E.fn138 e) (by rw [dimOf_eq_eq E hoff, dimOf_eq_eq E (by exact_mod_cast h₀)]) (aux_trunc_le_theoremPred E e _)
    (by rw [aux23, castMat_shift_eq_mulMatrix]; exact (E.theoremPredEq e).map_mulMatrix_le3 det _ _)
  have x2 := relIncl_ne ℓ (d.summable (ev 0 e) _ (struct40 E.toData2 E.fin e))
  have pos : ∀ {n : ℕ} (S : A.M.Sub (Fin n)), 0 ≤ padicValInt ℓ u * FinSystem.dimOf S := fun S =>
    mul_nonneg (Nat.cast_nonneg _) (FinSystem.zero_le_dimOf S)
  have x3 := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) x2,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * FinSystem.dimOf ((E.theoremPredEq e).fn125 1 (2 * R)))⟩
  have h6 := ENNReal.toReal_mono x3 key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top x3 (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 x3).1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (pos _),
    ENNReal.toReal_ofReal (pos _), ENNReal.toReal_mul, ENNReal.toReal_natCast, ← relIncl_eq_relIncl_toReal, SatIsSaturatedNamespace.dimOf_eq_mul _ det,
    E.theoremPred_eq] at h6
  have low := sub_average_mul_sub (A.pl ℓ) (A.fintypeSubMemAnd ℓ (aux23 (ev u e) (E.fn138 e))).1 z (padicValInt ℓ u) R
  rw [(A.fintypeSubMemAnd ℓ _).2, dimOf_eq_eq E hoff] at low
  rw [SatIsSaturatedNamespace.sub3, boxProdFinMulEqGt, E.theoremPred_eq, inclOfOneDef]
  push_cast at h6 low
  linarith

theorem sum_mem_ioc_sub_eqAdd_eq_sum (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.eq_add : ℤ)) E.eq_add, f (E.fn248 i) =
    ∑ e ∈ Finset.range (2 * E.eq_add), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.eq_add - i).toNat) (fun e => E.eq_add - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, Data2.fn248, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem sum_mem_range_mul_eqAdd_add_one : ∑ e ∈ Finset.range (2 * E.eq_add), E.fn258 (e + 1) = E.eq_add + ∑ v, (E.z v).average := by
  have field167 := E.dimOf_add_mul_eqAdd 0
  have zero : FinSystem.dimOf (E.fn138 0) = 0 := by rw [eq250 (E.fn138 0) ⊥, FinSystem.dimOf_bot_sub_eq]
  rw [zero_add (2 * E.eq_add)] at field167
  refine (Finset.sum_range_sub (fun e => FinSystem.dimOf (E.fn138 e)) _).trans ?_
  rw [zero, field167, A.mass, Finset.sum_add_distrib]
  simp [Data2.eq_add, add_comm]

theorem theoremPred_zero_sub_one (z : A.M.F) (R : ℕ) : (E.theoremPredEq 0).sub3 1 z R = 0 := by
  have e : E.theoremPredEq 0 = SatIsSaturatedNamespace.const ⊥ := SatIsSaturatedNamespace.ext (funext fun e' => (E.add_zero_eq_bot e').trans (SatIsSaturatedNamespace.const_bot_sub_unit e').symm)
  rw [e, SatIsSaturatedNamespace.sub3, SatIsSaturatedNamespace.const_eq_boxProd_eq_gt _ (by simp), SatIsSaturatedNamespace.const_eq_dimOf, boxProd_eq_gt_bot_sub_unit_eq, bot_inf_eq, FinSystem.dimOf_bot_sub_eq, FinSystem.dimOf_bot_sub_eq,
    mul_zero, sub_zero]

theorem theoremPred_sub_one_eq (hz : IntegralIn z R) {e : ℕ} (he : 2 * E.eq_add < e) : (E.theoremPredEq e).sub3 1 z R = z.average := by
  have top : E.theoremPredEq e = SatIsSaturatedNamespace.const ⊤ := SatIsSaturatedNamespace.ext (funext fun e' => (E.add_eq_top he e').trans (SatIsSaturatedNamespace.const_top_sub_unit e').symm)
  rw [top, SatIsSaturatedNamespace.sub3, SatIsSaturatedNamespace.const_eq_boxProd_eq_gt _ (by simp), SatIsSaturatedNamespace.const_eq_dimOf, boxProd_eq_gt_top, top_inf_eq, boxProdFinMulEqGt, dimOf_boxProd_eq_sum_dimOf,
    Fin.sum_univ_eq_sum_range fun i => FinSystem.dimOf (z.step (R - i)), ← hz.average_eq2, FinSystem.totalOf, add_sub_cancel_right]

theorem mass_sub_one_eq (hz : IntegralIn z R) : (E.h A.mass).sub3 1 z R =
    ∑ e ∈ Finset.range (2 * E.eq_add), (E.theoremPredEq (e + 1)).sub3 1 z R - E.eq_add * z.average := by
  have ae : (fun a : ℝ => (E.theoremPredEq (E.fn248 a)).sub3 1 z R - if a < 0 then z.average else 0) =ᵐ[volume]
      fun a => (E.theoremPredEq (E.fn248 a)).sub3 1 z R - if a ≤ 0 then z.average else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.eq_add : ℤ)) E.eq_add, (if (i : ℝ) ≤ 0 then z.average else 0) = E.eq_add * z.average := by
    have : (Finset.Ioc (-(E.eq_add : ℤ)) E.eq_add).filter (fun i : ℤ => (i : ℝ) ≤ 0) = Finset.Ioc (-(E.eq_add : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [integral_eq_mul_sum one_pos (r := E.eq_add) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, sum_mem_ioc_sub_eqAdd_eq_sum E fun e => (E.theoremPredEq e).sub3 1 z R]
  · simp only [div_one, one_mul, Data2.fn248, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.eq_add : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [theoremPred_sub_one_eq E hz (by rw [Data2.fn248]; omega), ite_eq_left (ha.trans (by simp)), sub_self]
  · have : (E.eq_add : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.fn248 a = 0 by rw [Data2.fn248]; omega, theoremPred_zero_sub_one,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

include d in
theorem padicValInt_mul_mass_sub (h₀ : E.Pred49 (0, 1)) (hu : u ≠ 0) (hoff : E.Pred49 (u, 1)) (fin : A.RangeStepFinite z) (hz : IntegralIn z R) :
    padicValInt ℓ u * ((E.h A.mass).sub3 1 z R - z.average * ∑ v, (E.z v).average) -
      2 * R * ∑ e ∈ Finset.range (2 * E.eq_add), A.relInclOfMapCastMatInclOf ℓ (ev 0 (e + 1)) (E.fn138 (e + 1)) ≤
      (A.pl ℓ).b (E.eq20 (u, 1)) ((A.pl ℓ).eq55 ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have fn225 := E.integralIn13 hoff.1
  rw [E.eq502 hoff] at fn225
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.eq_add)) =>
    padicValInt_mul_theoremPred_sub d E ℓ h₀ hu hoff fin hz (e + 1)
  rw [eq_sum_mem_ioc ℓ fn225 _ ((A.pl ℓ).of_dist_le _ 0).2.1]
  simp only [E.step_eq_map_binaryMonomials hoff, ← castMat_eq_binaryMonomials_one]
  rw [sum_mem_ioc_sub_eqAdd_eq_sum E fun e => A.inclOfOneDef ℓ (aux23 (ev u e) (E.fn138 e)) _, mass_sub_one_eq E hz]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_mem_range_mul_eqAdd_add_one]
  ring

end CoreLib.NSAuxTruncLe
