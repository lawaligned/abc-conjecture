module

public import Arithmetic.CoreLib.ImpSubFin.PredEqGtSelMat
public import Arithmetic.CoreLib.Closed.EqApp

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity

theorem zeroLe_sub_le_one (u : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) : zeroLeExp u (-φ) ≤ 1 := by
  unfold zeroLeExp
  split_ifs with h
  · simp [le_antisymm (neg_nonneg.1 h) hφ]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_ceil_iff.2 (Real.exp_pos _))

theorem UltrafilterFilterLe.tendsto_eq_gt_div_zero (σ : UltrafilterFilterLe) (c : ℝ) : Tendsto (fun J => c / σ.u J) σ.𝒰 (𝓝 0) :=
  σ.tendstoAtTop2.const_div_atTop c

theorem UltrafilterFilterLe.tendsto_eq_gt_div4 (σ : UltrafilterFilterLe) {f g : ℕ → ℝ} {a c : ℝ}
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a)) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J - g J| ≤ c) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a) := by
  refine hg.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (σ.tendsto_eq_gt_div_zero c))
  filter_upwards [h, σ.zero_lt2] with J tendstoAtTop pos
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos pos, abs_sub_comm]
  gcongr

theorem UltrafilterFilterLe.tendsto_eq_gt_log4 (σ : UltrafilterFilterLe) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (zeroLeExp (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine σ.tendsto_eq_gt_div4 (g := fun J => ϑ * σ.u J) (tendsto_const_nhds.congr' ?_)
    (σ.zero_lt2.mono fun J tendstoAtTop => abs_log_zeroLe_sub_mul_abs_le tendstoAtTop.le ϑ)
  filter_upwards [σ.zero_lt2] with J tendstoAtTop using (mul_div_cancel_right₀ _ tendstoAtTop.ne').symm

namespace ImpSubFin
open GlobalSystem
variable {A : GlobalSystem} {σ : UltrafilterFilterLe}

theorem aux259 (d : DegreeFn A) {S : A.M.Sub Unit} (hS : A.Struct70 S) {n : ℚ} (h₀ : 0 < n) (h₁ : n ≤ 1) :
    |d.prodOneSubDimOf (aux51 S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) -
      (1 - FinSystem.dimOf S) * Real.log n| ≤ 3 * mulLogMul 3 := by
  have unit : IsUnit n := h₀.ne'.isUnit
  have fn269 : ∀ {U : A.M.Sub Unit}, A.Struct70 U → d.prodOneSubDimOf U (n • (1 : Matrix Unit Unit ℚ)) = FinSystem.dimOf U * Real.log n :=
    fun hU => by rw [d.prodOne_smul_eq_prodOne hU _ h₀.ne', d.prodOne_one_matrix_eq hU, LatticeSystem.Sub.map_one_matrix_eq, zero_add, ← Rat.cast_abs, abs_of_pos h₀]
  have swap : d.prodOneSubDimOf (aux51 S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) =
      d.prodOneSubDimOf (aux51 (⊤ : A.M.Sub Unit) S) (Matrix.fromCols (n • (1 : Matrix Unit Unit ℚ)) ((1 : ℚ) • 1)) :=
    prodOne_eq_prodOne d (Equiv.sumComm _ _) (struct_aux2 struct_top_sub hS) (fun _ => and_comm) (by rintro _ (_ | _) <;> simp)
  have key := d.abs_prodOne_sub_prodOne_sub_prodOne_aux (t := n • (1 : Matrix Unit Unit ℚ)) struct_top_sub
    (by rw [LatticeSystem.Sub.map_smul_eq_map2 unit, LatticeSystem.Sub.map_one_matrix_eq]) hS one_pos
    (fun _ _ => by
      simpa [abs_of_pos (show (0 : ℝ) < n by exact_mod_cast h₀)] using (show (n : ℝ) ≤ 1 by exact_mod_cast h₁))
  rw [DegreeFn.prodOnePullbackDef, top_inf_eq, LatticeSystem.Sub.pullback_smul_eq_pullback unit, LatticeSystem.Sub.pullback_one_matrix_eq, fn269 hS, fn269 struct_top_sub,
    ← swap] at key
  have mass : FinSystem.dimOf (⊤ : A.M.Sub Unit) = 1 := A.mass
  refine (congrArg abs ?_).trans_le key
  simp only [mass, Rat.cast_one, Real.log_one]
  ring

theorem aux_impSub_le_aux {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.Struct70 (S J)) (h' : ∀ J, A.Struct70 (S' J))
    (le : ∀ J, S J ≤ S' J) : (aux36 S h : ImpSubFin A σ) ≤ aux36 S' h' :=
  ofData_impSub_le_ofData.2 ⟨fun _ => selMat ℚ id, pred_eq_gt_selMat _, .of_forall fun J x hx => by
    rw [actOn_selMat_eq_comp]
    exact ⟨le J hx, rfl⟩⟩

theorem aux_impSub_le {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Struct70 (S J)) : (aux36 S h : ImpSubFin A σ) ≤ o :=
  aux_impSub_le_aux h _ fun _ => le_top

theorem tendsto_eq_gt_dimOf_eq_gt_dimOf (S : ℕ → A.M.Sub Unit) :
    Tendsto (fun J => FinSystem.dimOf (S J)) σ.𝒰 (𝓝 (fn139 σ.𝒰 fun J => FinSystem.dimOf (S J))) :=
  tendsto5 σ.𝒰 (C := 1) (.of_forall fun J => by
    rw [abs_of_nonneg (FinSystem.zero_le_dimOf _), ← A.mass]
    exact FinSystem.dimOf_le_dimOf2 le_top)

variable {d : DegreeFn A} (R : (eqGtEq6 d σ).Real)

theorem aux_le_pow_unit {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Struct70 (S J)) : R.U (aux36 S h) ≤ R.C.o.pow Unit := by
  rw [Closed2.pow_unit_eq2, ← R.eq72]
  exact R.mono (aux_impSub_le h)

theorem aux_eq_mul_eq {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Struct70 (S J)) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.C.fn87 (R.U (aux36 S h)) φ = φ * fn139 σ.𝒰 fun J => FinSystem.dimOf (S J) := by
  have lim := σ.tendsto_eq_gt_div4 (a := (1 - fn139 σ.𝒰 fun J => FinSystem.dimOf (S J)) * -φ) ?_
    (.of_forall fun J => aux259 d (h J) (zero_lt_zeroLe2 (σ.u J) (-φ)) (zeroLe_sub_le_one _ hφ))
  · have fn269 := tendsto_nhds_unique (tendsto_eq_gt_prodOne3 R φ (w := h) (r := aux260 σ) (n := absLe_one_matrix_unit σ)) lim
    have x2 := R.C.mem_unit Unit
    rw [Closed2.fn87, ← LatticeSystemRelFintypeSubImp.rel_eq_rel8, Closed2.rel_toReal_eq_sub (R.C.fintypeMemPowerOfPowMem φ _ (R.mem _))
      (Closed2.powerOf_mem φ x2) le_sup_right, Closed2.powerOf_eq_sub_mul φ x2, SubUnitFintype.eq_zero109]
    refine (congrArg (· - _) fn269).trans ?_
    simp only [Fintype.card_unit, Nat.cast_one]
    ring
  · simpa only [mul_div_assoc] using (tendsto_const_nhds.sub (tendsto_eq_gt_dimOf_eq_gt_dimOf S)).mul (σ.tendsto_eq_gt_log4 (-φ))

theorem aux_eq_gt_dimOf {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Struct70 (S J)) :
    R.C.fn262 (R.U (aux36 S h)) = fn139 σ.𝒰 fun J => FinSystem.dimOf (S J) :=
  (aux_eq_mul_eq R h zero_le_one).trans (one_mul _)

theorem memAnd_aux {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Struct70 (S J)) : R.C.MemAndLe (R.U (aux36 S h)) :=
  (Closed2.eq_mul_of_memAnd_iff (R.mem _) (aux_le_pow_unit R h)).2 fun φ hφ => by rw [aux_eq_mul_eq R h hφ, aux_eq_gt_dimOf]

theorem aux_eq_gt_eq_gt_struct_eq {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.Struct70 (S J)) (h' : ∀ J, A.Struct70 (S' J))
    (e : Tendsto (fun J => ModularVal.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (aux36 (fun J => S J ⊓ S' J) fun J => struct43 (h J) (h' J)) = R.U (aux36 S h) := by
  refine (memAnd_aux R _).eq135 (memAnd_aux R h) (R.mono (aux_impSub_le_aux _ _ fun _ => inf_le_left)) ?_
  rw [aux_eq_gt_dimOf, aux_eq_gt_dimOf]
  exact (sub_eq_zero.1 (tendsto_nhds_unique ((tendsto_eq_gt_dimOf_eq_gt_dimOf S).sub (tendsto_eq_gt_dimOf_eq_gt_dimOf fun J => S J ⊓ S' J)) e)).le

end ImpSubFin
end CoreLib
