module
public import Arithmetic.CoreLib.JetTheory.ProdVarTDep
public import Arithmetic.CoreLib.JetTheory.WeightEqMapDomainOneOneEq
import Arithmetic.CoreLib.JetTheory.MulEqDualMap

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

open NSPred2 in
theorem surjLe_dep_prodVar_dep {c : ℕ → ℕ} (hc : ZeroEqOneEqOne p c) (K : Type) [Field K] [CharP K p] [Infinite K] :
    ∃ π, SurjLeImp p dep K π (prodVarTDep p dep c K) := by
  classical
  choose π₀ x2 h6 using fun (N : ℝ) (hN : N ≤ p) => eq_eq_of_exists (dep := dep) (K := K) hc hN
  have h8 : ∀ N hN τ γ, (fn100 p dep K τ γ).map (π₀ N hN) = annih p dep K N (wtLT p dep K τ γ) := fun N hN τ γ => by
    simpa only [fn100, wtLT, weightEq_eq_pow_dep, wdeg_eq_pow_dep, not_le] using x2 N hN fun w => γ ≤ pow5 p dep τ w
  have hle : ∀ N hN τ γ, (restrictSupportAbsWeightEqLeDef p dep K τ γ).map (π₀ N hN) = annih p dep K N (wtGT p dep K τ γ) := fun N hN τ γ => by
    simpa only [restrictSupportAbsWeightEqLeDef, wtGT, weightEq_eq_pow_dep, wdeg_eq_pow_dep, not_le] using x2 N hN fun w => pow5 p dep τ w ≤ γ
  have hlt : ∀ N hN, (restrictSupportAbsWeightEq p dep K 1 N).map (π₀ N hN) = ⊤ := fun N hN => by
    rw [← annih_dep_wtGE_dep]
    simpa only [restrictSupportAbsWeightEq, wtGE, weightEq_eq_pow_dep, wdeg_eq_pow_dep, not_lt] using x2 N hN fun w => pow5 p dep 1 w < N
  refine ⟨fun N => if hN : N ≤ p then π₀ N hN else 0, fun N hN => ?_, fun N hN => ?_, constantCoeff_prodVar_dep_eq hc.zero,
    fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩ <;> simp only [dite_eq_left hN]
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hlt N hN]
    exact LinearMap.map_le_range
  · exact ker_eq_dep_one _ (hlt N hN) ((h8 N hN 1 N).trans annih_dep_wtLT_dep)
  · exact h6 N hN z _ _ (hle N hN _ θ)
  · exact h8 N hN τ γ

end CoreLib.JetTheory.Jet
