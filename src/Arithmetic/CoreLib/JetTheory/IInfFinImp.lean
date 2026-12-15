module
public import Arithmetic.CoreLib.JetTheory.ConstDep
public import Arithmetic.CoreLib.JetTheory.InclOfDepMemWtEq
import Arithmetic.CoreLib.JetTheory.ZeroSuccPosVariableDefAlg

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet
open MvPolynomial

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def eqEq : Alg K (constDep 2 (m + 1)) →ₐ[K] Alg K (eqOneDef (m + 1)) :=
  ev K _ ![genPt p (eqOneDef (m + 1)) K 0, genPt p (eqOneDef (m + 1)) K 1]

def iInfFinImpVanishAtIntPt (v : Fin 3) (e : ℕ) (θ : ℝ) : Submodule K (Alg K (eqOneDef (m + 1))) :=
  ⨅ z : Fin 3 → ℤ, vanishAt _ K (intPt p K (sig v e z)) (indWt one_one) θ

def iInfFinImp (v : Fin 3) (θ : ℝ) : Submodule K (Alg K (eqOneDef (m + 1))) :=
  ⨅ z : Fin 2 → ℤ, vanishAt _ K (intPt p K (zeroOneZero v z)) (indWt Finset.univ) θ

variable {p K m}

omit [Fact p.Prime] in
private theorem eqEq_eq_gt_genPt : eqEq p K m = ev K _ fun k => genPt p (eqOneDef (m + 1)) K (NSEq30.field15 k) := by
  rw [eqEq]
  congr 1
  funext k
  fin_cases k <;> rfl

theorem eqEq_mem_wtLE {ω : Fin 7 → ℝ} {γ : ℝ} {P : Alg K (constDep 2 (m + 1))} (h : P ∈ wtLE p _ K ![ω 0, ω 1] γ) :
    eqEq p K m P ∈ wtLE p _ K ω γ := by
  have hω : ![ω 0, ω 1] = fun k => ω (NSEq30.field15 k) := by funext k; fin_cases k <;> rfl
  rw [eqEq_eq_gt_genPt, NSEq30.eq_gt_genPt_eq (NSEq30.constDep_eq_eqOne_field (m + 1))]
  exact NSEq30.rename_oneVariable_mem_wtLE _ (hω ▸ h)

theorem eqEq_mul_mem_iInf [CharP K p] {v : Fin 3} {e : ℕ} (he : 1 ≤ e) {g₀ g θ δ ρ N : ℝ} {P : Alg K (constDep 2 (m + 1))}
    {R : Alg K (eqOneDef (m + 1))} (hP : P ∈ iInfMonConstDep p K m v e g₀) (hδ : P ∈ wtLE p _ K 1 δ) (hR : R ∈ wtLE p _ K 1 ρ)
    (hθ : 0 ≤ θ) (hg : g + θ + (e + m + 1) * θ + 1 ≤ g₀) (hN : (e + 1) * δ + ρ < N) :
    eqEq p K m P * R ∈ (iInfFinImpVanishAtIntPt p K m v e θ ⊓ TruncJets p _ K N) ⊔ (wtGT p _ K (indWt {6}) g ⊓ TruncJets p _ K N) := by
  rw [eqEq_eq_gt_genPt, NSEq30.eq_gt_genPt_eqOne v e, Finset.sum_mul]
  refine sum_mem fun I _ => ?_
  have h6 := NSEq30.mem_wtLT_dep (mul_mem_wtLE_dep_add (NSEq30.one_sigGen_mul_invPow v e hδ I) hR) hN
  by_cases hI : θ < wdeg p 1 I
  ·
    refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, h6⟩
    rw [mul_comm (NSEq30.one11 K m v _), mul_assoc]
    exact mul_mem_vanishAt_dep (NSEq30.zero_le_indWt _) (NSEq30.invPow_monomial_one_mem v e z hI) _
  ·
    obtain ⟨B, hB⟩ := NSEq30.zeroSucc_pow_mul_dvd v (mem_iInf_iff_sigGen.1 hP I)
    have hk : g + θ < ⌊g₀ - (e + m + 1) * wdeg p 1 I⌋₊ := by
      have h1 : (e + m + 1 : ℝ) * wdeg p 1 I ≤ (e + m + 1) * θ :=
        mul_le_mul_of_nonneg_left (not_lt.1 hI) (by positivity)
      linarith [Nat.sub_one_lt_floor (g₀ - (e + m + 1) * wdeg p 1 I)]
    rw [hB, mul_assoc, mul_assoc] at h6 ⊢
    exact NSEq30.split v e hk h6

end CoreLib.JetTheory.Jet
