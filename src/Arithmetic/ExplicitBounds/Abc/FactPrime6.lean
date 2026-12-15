import Arithmetic.ExplicitBounds.Abc.Basic
import Arithmetic.CoreLib.JetTheory.OneVariableImp

noncomputable section
namespace ExplicitBounds2.Abc.AbcReduction
open MvPolynomial CoreLib.JetTheory.Jet
open CoreLib.JetTheory.Jet.NSEq30 (oneVariableImp eq_gt_genPt_eq map_rename_oneVariable_alg rename_oneVariable_mem_wtLE)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

omit [Fact p.Prime] in
private theorem toAbcJets_eq_rename_oneVariable :
    toAbcJets p K r m = rename (oneVariableImp (Sum.inl : Fin 2 → AbcVars r)
      (arg9 := constDep 2 (m + 1)) (dep := fun _ : AbcVars r => m + 1) fun _ => rfl) :=
  eq_gt_genPt_eq (p := p) _

private theorem map_toAbcJets_toRingHom_genPt (i : Fin 2) :
    WittVector.map (toAbcJets p K r m).toRingHom (genPt p (constDep 2 (m + 1)) K i) =
      genPt p (fun _ : AbcVars r => m + 1) K (.inl i) := by
  rw [toAbcJets_eq_rename_oneVariable]
  exact map_rename_oneVariable_alg _ i

private theorem toAbcJets_inclOf_eq_inclOf (f : MvPolynomial (Fin 2) K) :
    toAbcJets p K r m (inclOf p _ K f) = inclOf p _ K (rename Sum.inl f) := by
  have key : (toAbcJets p K r m).comp (inclOf p (constDep 2 (m + 1)) K) =
      (inclOf p (fun _ : AbcVars r => m + 1) K).comp (rename Sum.inl) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, inclOf, inclOf, aeval_X, aeval_X, map_pow,
      ← map_toAbcJets_toRingHom_genPt p K r m i, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

omit [Fact p.Prime] in
private theorem toAbcJets_mem_wtLE (τ : AbcVars r → ℝ) (γ : ℝ) (P : Alg K (constDep 2 (m + 1)))
    (hP : P ∈ wtLE p _ K (fun i => τ (.inl i)) γ) : toAbcJets p K r m P ∈ wtLE p _ K τ γ := by
  rw [toAbcJets_eq_rename_oneVariable]
  exact rename_oneVariable_mem_wtLE (ω := τ) _ hP

end

theorem factPrime76 : FactPrimeField30 := fun p _ K _ r m =>
  ⟨toAbcJets_mem_wtLE p K r m, toAbcJets_inclOf_eq_inclOf p K r m⟩

end ExplicitBounds2.Abc.AbcReduction
