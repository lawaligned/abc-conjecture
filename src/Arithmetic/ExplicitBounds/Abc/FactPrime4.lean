import Arithmetic.ExplicitBounds.Abc.Basic
import Arithmetic.CoreLib.JetTheory.OneVariableImp
import Arithmetic.CoreLib.JetTheory.DepMemVanishAtIntPt

namespace ExplicitBounds2.Abc.AbcReduction
open Arithmetic2
open MvPolynomial CoreLib.JetTheory.Jet

private theorem factorRel_totalDegree_le_pow (r : ℕ) (v : Fin 3) :
    (factorRel r v).totalDegree ≤ r ^ 2 + 1 := by
  have h6 : (linForm r v).totalDegree ≤ 1 := by
    fin_cases v <;> simp only [linForm, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact (totalDegree_X _).le
    · exact (totalDegree_X _).le
    · exact (totalDegree_add _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  have x2 : (∏ e : Fin r, (X (.inr (.inr (v, e))) : MvPolynomial (AbcVars r) ℤ) ^
      ((e : ℕ) + 1)).totalDegree
      ≤ r ^ 2 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ e : Fin r, ((X (.inr (.inr (v, e))) : MvPolynomial (AbcVars r) ℤ) ^
        ((e : ℕ) + 1)).totalDegree
        ≤ ∑ _e : Fin r, r := Finset.sum_le_sum fun e _ => by
          rw [totalDegree_X_pow]
          exact e.2
      _ = r ^ 2 := by simp [sq]
  refine (totalDegree_sub _ _).trans (max_le (h6.trans (by omega)) ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  omega

section Prime
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

private theorem leCoeff6 {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (genPt p (fun _ : ι => m + 1) K i) :=
  (leCoeff_dep_mem_pow (p := p) (K := K) (dep := fun _ : ι => m + 1)
      (n := m + 1) Finset.univ i m).aux409 (by simp)

private theorem leCoeff5 (v : Fin 3) (e : ℕ) (l : Fin 2) :
    NSAux32.LeCoeffMemMulPow (eq59 p (constDep 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
        (sigGenPtConstDep p K m v e l) := by
  set z := genPt p (constDep 3 (m + 1)) K
  have hm := NSEq30.monotone17 (p := p) (dep := constDep 3 (m + 1)) (K := K) (n := m + 1)
      (T := Finset.univ)
  have hA : NSAux32.LeCoeffMemMulPow (eq59 p (constDep 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
      (z 1 ^ e * z 2) :=
    (((leCoeff6 p K m 1).pow e).mul (leCoeff6 p K m 2)).aux409 (by push_cast; ring)
  have hB : NSAux32.LeCoeffMemMulPow (eq59 p (constDep 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m (z 0) :=
    (leCoeff6 p K m 0).mono hm (by omega)
  have hC : NSAux32.LeCoeffMemMulPow (eq59 p (constDep 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
      (z 1 ^ e * z 2 - z 0) := by
    rw [sub_eq_add_neg]
    exact hA.add hB.sub6
  have hxo : sigGenPtConstDep p K m v e l = ![![z 1 ^ e * z 2, z 0, z 1 ^ e * z 2 - z 0] v,
      ![z 0, z 1 ^ e * z 2, z 0] v] l := rfl
  rw [hxo]
  fin_cases l <;> fin_cases v
  · exact hA
  · exact hB
  · exact hC
  · exact hB
  · exact hA
  · exact hB

private theorem leCoeff_abcVars_eq_gt (r : ℕ) (v : Fin 3) :
    NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : AbcVars r => m + 1) K (m + 1) Finset.univ) ((r ^ 2 + 1 : ℕ) : ℤ) m
      (relPt p K r m v) :=
  (FactPrimeLtImp.leCoeff_mul_aeval (NSEq30.monotone17) zero_le_one (leCoeff6 p K m)
      (factorRel_totalDegree_le_pow r v)).aux409
    (by push_cast; ring)

end Prime

theorem factPrime51 : FactPrimeFieldFinAlg := by
  intro p _ K _ r m
  refine ⟨fun v e γ P _ hP => ?_, fun γ Q _ hQ => ?_⟩
  · have h := NSEq30.mem_wtLE_dep_mul2 (fun _ => le_rfl) (fun l => leCoeff5 p K m v e l) hP
    simpa using h
  · have h := NSEq30.mem_wtLE_dep_mul2 (fun _ => le_rfl) (fun l => leCoeff_abcVars_eq_gt p K m r l) hQ
    simpa using h

end ExplicitBounds2.Abc.AbcReduction
