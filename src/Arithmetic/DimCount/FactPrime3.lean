import Arithmetic.DimCount.WeightEqGtMul
import Arithmetic.CoreLib.JetTheory.TheoremVarTDep

namespace Arithmetic2.DimCount
open CoreLib.JetTheory.Jet

section
variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem genPt_constDep_add_one_coeff_mem_eqCarrier (g : ℕ → ℤ) {u : VarT (constDep 2 (m + 1)) → ℤ}
    (hu : ∀ v : VarT (constDep 2 (m + 1)), u v = g v.1.2) (l : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (genPt p (constDep 2 (m + 1)) K l).coeff j ∈ (NSAux32.eqCarrierEqAbsMem K u).F (g j) := by
  rw [NSEq13.genPt_dep_coeff_eq (dep := constDep 2 (m + 1)) (l := l) (Nat.lt_succ_of_le hj)]
  convert NSAux32.mem_eqCarrier (R := K) u (NSEq13.theoremVarTDep l j (Nat.lt_succ_of_le hj)) using 2
  exact (hu (NSEq13.theoremVarTDep l j (Nat.lt_succ_of_le hj))).symm

private theorem actOn_genPt_constDep_add [Fact p.Prime]
    (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (u : VarT (constDep 2 (m + 1)) → ℤ) (γ : ℤ)
    (hu : ∀ v : VarT (constDep 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) (v : VarT (constDep 2 (m + 1))) :
    (NSAux32.actOn B' (genPt p (constDep 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (NSAux32.eqCarrierEqAbsMem K u).F (u v) := by
  rw [hu v]
  exact NSAux32.LeCoeffMemMulPow.actOn (fun c => NSAux32.mem_eqCarrier_zero3 u c) B'
    (fun l j hj => genPt_constDep_add_one_coeff_mem_eqCarrier (fun j => γ * (p : ℤ) ^ j) hu l hj) v.1.1 v.1.2
    (Nat.lt_succ_iff.mp v.2)

private theorem actOn_genPt_constDep_add_one_coeff_one [Fact p.Prime] [CharP K p]
    (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (u : VarT (constDep 2 (m + 1)) → ℤ)
    (hu : ∀ v : VarT (constDep 2 (m + 1)), u v = v.1.2 * (p : ℤ) ^ v.1.2) (v : VarT (constDep 2 (m + 1))) :
    (NSAux32.actOn B' (genPt p (constDep 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (NSAux32.eqCarrierEqAbsMem K u).F (u v) := by
  have h := NSAux32.LeCoeffMemAddMul.actOn (S := Alg K (constDep 2 (m + 1))) (γ := 0) (NSAux32.monotone_eqCarrier4 u)
    (fun c => NSAux32.mem_eqCarrier_zero3 u c) B'
    (fun l j hj => by simpa only [zero_add] using
      genPt_constDep_add_one_coeff_mem_eqCarrier          (p := p) (fun j : ℕ => (j : ℤ) * (p : ℤ) ^ j) hu l hj) v.1.1 v.1.2
    (Nat.lt_succ_iff.mp v.2)
  rwa [zero_add, ← hu] at h

end

theorem factPrime65 : FactPrimeField20 := by
  intro p _ K _ _ m B' a b hb
  have hle (u : VarT (constDep 2 (m + 1)) → ℤ) (γ : ℤ)
      (hu : ∀ v : VarT (constDep 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) :
      Finsupp.weight u b ≤ Finsupp.weight u a :=
    weight_le_weight3 (actOn_genPt_constDep_add B' u γ hu) a b hb
  have h6 := hle (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) 1 fun v => by push_cast; ring
  have h8 := hle (fun v => -1 * ((p ^ v.1.2 : ℕ) : ℤ)) (-1) fun v => by push_cast; ring
  rw [NSAux32.weight_eq_eq_weight (w := fun v : VarT (constDep 2 (m + 1)) => p ^ v.1.2),
    NSAux32.weight_eq_eq_weight (w := fun v : VarT (constDep 2 (m + 1)) => p ^ v.1.2)] at h6
  rw [weight_eq_gt_mul3, weight_eq_gt_mul3] at h8
  refine ⟨?_, ?_⟩
  · rw [pdeg_zero_add_pdeg, pdeg_zero_add_pdeg, NSStruct7.wt, NSStruct7.wt]
    omega
  · have hu (v : VarT (constDep 2 (m + 1))) :
        ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ) = v.1.2 * (p : ℤ) ^ v.1.2 := by push_cast; ring
    have h := weight_le_weight3 (actOn_genPt_constDep_add_one_coeff_one B' _ hu) a b hb
    rwa [NSAux32.weight_eq_eq_weight, NSAux32.weight_eq_eq_weight, Nat.cast_le] at h

end Arithmetic2.DimCount
