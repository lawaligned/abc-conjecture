import Arithmetic.E.NSIsUniformP.EqCastSuccAdd

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid MetricCone

namespace FactPrimeNeZero2

variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {Q : ℕ} {Δ : Type}

theorem smul_condProj_eq_condProj_permute {Z : Omega → Δ} {x : Δ → ZMod Q} {a : W.M.F} (l : ℝ≥0) (eqGt5 : Loc Z) (ha : DependsOnRV Z a)
    {V : Omega → ℤ} (hV : Loc V) {g : Ren} (hg : permute g Z = Z) :
    g • condProjSmulOfRV Z x a l V = condProjSmulOfRV Z x a l (permute g V) := by
  have loc : Loc (fn210 (x ∘ Z) V) := (eqGt5.paired hV).aux405 fun ω ω' h => by
    simp only [paired, fn210, Function.comp, Prod.mk.injEq] at h ⊢
    rw [h.1, h.2]
  rw [condProjSmulOfRV, condProjSmulOfRV, smul_condProj_eq_condProj, smulEqSmul, ha g hg, smul_comm, smul_ofRV_eq_ofRV g loc]
  have move : permute g (fn210 (x ∘ Z) V) = fn210 (x ∘ permute g Z) (permute g V) := rfl
  rw [move, hg]

end FactPrimeNeZero2

open FactPrimeNeZero2 in
theorem factPrime117 : FactPrimeNeZero2 := by
  intro p _ _ W _ j Q _ Δ l J m Z x a hs
  obtain ⟨E₀, h₀, i₀⟩ := isUniform_and_indep_of_exists_omega (ZMod (p ^ j)) hs.loc
  have d4 : DependsOnRV E₀ (condProjSmulOfRV Z x a l (toInt E₀)) :=
    (dependsOnRV_condProj (toInt E₀) _).mono fun ω ω' h => by simp only [toInt, h]
  obtain ⟨eqv, -⟩ := eqv_existsRen_and_existsRen h₀ d4
  refine ⟨existsRenPermute E₀ (condProjSmulOfRV Z x a l (toInt E₀)), eqv, fun E hE h6 => ?_⟩
  obtain ⟨g, hg⟩ := conj' (i₀.1.paired i₀.2.1) (h6.1.paired h6.2.1)
    (NSImpFinSize.eqGt_paired i₀ h6 (NSImpFinSize.eqGt32 h₀ hE) fun _ => rfl)
  have addOneMulDefEq : permute g E₀ = E := congrArg (Prod.fst ∘ ·) hg
  have h8 : permute g Z = Z := congrArg (Prod.snd ∘ ·) hg
  rw [← addOneMulDefEq, existsRen_permute_eq_smul d4, smul_condProj_eq_condProj_permute l hs.loc hs.fix (i₀.1.aux405 fun ω ω' h => by simp only [toInt, h]) h8]
  rfl

end Arithmetic2.E.NSIsUniformP
