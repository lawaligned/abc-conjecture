module

public import Arithmetic.CoreLib.NSAbsFinEq.UpdateLinFormEq2
import Arithmetic.CoreLib.NSAbsFinEq.InnerEqSumFinSumFinMul

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq

namespace FintypeDecidableEqImp
variable {R : UltrafilterFilterLeAtTopImp} {a b c : ℕ → ℕ} (W : FintypeDecidableEqImp R a b c)
theorem pred_inf_univ (hn : 0 < R.n) {u : ℕ → ℕ} (h : (fn3.inf u).IsValid R) {w w' : ℕ → ℝ}
    (hw : R.FilterLeAnd w) (hw' : R.FilterLeAnd w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toConeActMulAction.Pred28 (.inf u) Set.univ w w' := by
  intro σ _ _ Z z α γ x x2 eqGt5 hα hγ _ hx
  subst hα hγ
  let y : Fin 2 → Fin R.n → ℝ≥0 := ![fun j => x (α, j), fun j => x (γ, j)]
  rw [fn3.eq6, one_smul]
  refine dist_le_zero.1 (W.toConeActMulAction.dist_le5 h _ _ 0
    √(∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨C, -, -, hC⟩ := UltrafilterFilterLeAtTopImp.locAnd_elim_eq_gt eqGt5.1 fun k : Fin m × Fin 2 => ValLatticePlace2Cls.filterLe_eqGt hw hw' h2 k.2
  have locAnd : R.LocAndFilterLe (Sum.elim Z C) _ := hC (fun β _ v => v β) z eqGt5
  have x3 := ValLatticePlace2Cls.locAnd_update_add locAnd (Sum.inl_injective.ne x2) (by
    filter_upwards [h2, ValLatticePlace2Cls.zero_le_log4] with i h₁ h₂
    change z γ i + Real.log (R.J i) ≤ z α i
    linarith [Real.log_natCast_nonneg (u i)])
  have eq37 := ConeActMulAction.fn2.aux433 locAnd
  have h6 := ConeActMulAction.fn2.aux433 x3
  have clean := @W.fintypeImp_univ R a b c hn _ h (h.2.2 u rfl)
  refine ⟨_, inferInstance, _, _, ValLatticePlace2Cls.ext m x, ValLatticePlace2Cls.ext m x, ValLatticePlace2Cls.fn175 σ y, ValLatticePlace2Cls.fn175 σ y, h6, eq37,
    clean _ _ x3 fun _ => trivial, clean _ _ locAnd fun _ => trivial, ?_, ValLatticePlace2Cls.ext_eq_comp_inl _ eq37 x,
    ValLatticePlace2Cls.update_inl_eq _ eq37 h6 y, fun l => ?_, fun l l' e => ?_, fun l => dist_le_zero.2 ?_⟩
  · rw [ValLatticePlace2Cls.ext_eq_comp_inl _ h6, Function.update_comp_eq_of_injective _ Sum.inl_injective]
    rfl
  · refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [MetricSpaceZeroMulAction.nrm_pow_eq, ValLatticePlace2Cls.inner__eq_sum_fin_sum_fin_mul _ h6, ite_eq_left rfl]
  · exact (ValLatticePlace2Cls.inner__eq_sum_fin_sum_fin_mul _ h6 y l l').trans (ite_eq_right e)
  · refine ValLatticePlace2Cls.inf_update_add_eq W hn h (ValLatticePlace2Cls.struct_elim_fin_eq x2 h1 h2 l) locAnd ?_ (fun j => ?_) fun j => ?_
    · simpa [ValLatticePlace2Cls.ext, ValLatticePlace2Cls.fn175, y] using hx
    · simp [ValLatticePlace2Cls.ext, ValLatticePlace2Cls.fn175, y]
    · simp [ValLatticePlace2Cls.ext, ValLatticePlace2Cls.fn175, y]
theorem pred_univ (hn : 0 < R.n) {𝔭 : fn3} (h : 𝔭.IsValid R) (hd : 0 < 𝔭.depth R) {w w' : ℕ → ℝ} (hw : R.FilterLeAnd w)
    (hw' : R.FilterLeAnd w') (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (𝔭.u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (𝔭.u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toConeActMulAction.Pred28 𝔭 Set.univ w w' := by
  cases 𝔭 with
  | fin u => exact W.pred_fin_univ hn h hd hw hw' h1 h2
  | inf u => exact W.pred_inf_univ hn h hw hw' h1 h2
end FintypeDecidableEqImp

end CoreLib.NSAbsFinEq
