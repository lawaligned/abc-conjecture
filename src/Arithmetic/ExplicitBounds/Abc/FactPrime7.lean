import Arithmetic.ExplicitBounds.Abc.Basic
import Arithmetic.CoreLib.JetTheory.OneVariableImp
import Arithmetic.CoreLib.JetTheory.DepMemVanishAtIntPt
import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep

open MvPolynomial
open CoreLib.JetTheory.Jet

noncomputable section
namespace ExplicitBounds2.Abc.AbcReduction
open Arithmetic2

private def inlEqOne (r : ℕ) (v : Fin 3) (e : Fin r) : Fin 3 → MvPolynomial (AbcVars r) ℤ :=
  ![X (.inl (if v = 1 then 0 else 1)), X (.inr (.inr (v, e))),
    X (.inr (.inl v)) * ∏ e' ∈ Finset.univ.erase e, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)]

private theorem inlEq_totalDegree_le_pow (r : ℕ) (v : Fin 3) (e : Fin r) (l : Fin 3) :
    (inlEqOne r v e l).totalDegree ≤ r ^ 2 + 1 := by
  have hX : ∀ x : AbcVars r, (X x : MvPolynomial (AbcVars r) ℤ).totalDegree ≤ r ^ 2 + 1
      := fun x => by
    rw [totalDegree_X]; omega
  have h2 : ∑ e' : Fin r, ((e' : ℕ) + 1) ≤ r ^ 2 := by
    calc ∑ e' : Fin r, ((e' : ℕ) + 1) ≤ ∑ x2 : Fin r, r := Finset.sum_le_sum fun e' _ => e'.2
      _ = r ^ 2 := by simp [sq]
  fin_cases l
  · exact hX _
  · exact hX _
  · show (X _ * ∏ e' ∈ Finset.univ.erase e, _).totalDegree ≤ _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    have h1 : (∏ e' ∈ Finset.univ.erase e,
        (X (.inr (.inr (v, e'))) : MvPolynomial (AbcVars r) ℤ) ^ ((e' : ℕ) + 1)).totalDegree ≤
          ∑ e' : Fin r, ((e' : ℕ) + 1) := by
      refine (totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_sum fun e' _ => (totalDegree_X_pow _ _).le).trans ?_
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    omega

theorem factPrime87 : FactPrimeFieldFinExists := by
  intro p _ K _ r m v e
  set U := genPt p (fun _ : AbcVars r => m + 1) K
  set z : WittPt p (Fin 3) (Alg K fun _ : AbcVars r => m + 1) := fun l => aeval U
      (inlEqOne r v e l) with hz
  refine ⟨ev K _ z, ?_, ?_, ?_⟩
  · rw [eq_one_coeff_one]
    simp [hz, inlEqOne, U, genPt, oneZeroSucc_pos]
  · intro γ Q _ hQ
    have hzI : ∀ l, NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : AbcVars r => m + 1) K (m + 1) Finset.univ)
        ((r ^ 2 + 1 : ℕ) : ℤ) m (z l) := by
      intro l
      have hu : ∀ i, NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : AbcVars r => m + 1) K
          (m + 1) Finset.univ) 1 m (U i) :=
        fun i => (leCoeff_dep_mem_pow Finset.univ i m).aux409 (by simp)
      have h := FactPrimeLtImp.leCoeff_mul_aeval NSEq30.monotone17 zero_le_one hu
          (inlEq_totalDegree_le_pow r v e l)
      simpa using h
    have := NSEq30.mem_wtLE_dep_mul2 (fun _ => le_rfl) hzI hQ
    push_cast at this
    exact this
  · intro P
    refine DFunLike.congr_fun (eq152 fun i => ?_) P
    have h6 : ∀ l : Fin 3, WittVector.truncate (m + 1)
        (WittVector.map (ev K (constDep 3 (m + 1)) z : Alg K (constDep 3 (m + 1)) →+* _)
            (genPt p (constDep 3 (m + 1)) K l)) =
          WittVector.truncate (m + 1) (z l) := fun l => truncate_dep_map_dep (K := K)
              (dep := constDep 3 (m + 1)) z l
    have hR : aeval U ((X (.inr (.inl v)) : MvPolynomial (AbcVars r) ℤ) *
        ∏ e' : Fin r, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)) =
        z 1 ^ ((e : ℕ) + 1) * z 2 := by
      rw [show z 1 = aeval U (X (.inr (.inr (v, e)))) from rfl,
        show z 2 = aeval U ((X (.inr (.inl v)) : MvPolynomial (AbcVars r) ℤ) *
          ∏ e' ∈ Finset.univ.erase e, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)) from rfl,
        ← map_pow, ← map_mul, ← Finset.mul_prod_erase Finset.univ
          (fun e' : Fin r => (X (.inr (.inr (v, e'))) : MvPolynomial (AbcVars r) ℤ) ^
              ((e' : ℕ) + 1))
          (Finset.mem_univ e)]
      congr 1
      ring
    have hrel : WittVector.truncate (m + 1) (relPt p K r m v) =
        WittVector.truncate (m + 1) (aeval U (linForm r v)) -
          WittVector.truncate (m + 1) (z 1) ^ ((e : ℕ) + 1) * WittVector.truncate
              (m + 1) (z 2) := by
      rw [← map_pow, ← map_mul, ← map_sub, ← hR, ← map_sub]
      rfl
    have h0 : z 0 = U (.inl (if v = 1 then 0 else 1)) := by
      simp [hz, inlEqOne]
    show WittVector.truncate (m + 1) (U (.inl i)) = WittVector.truncate (m + 1) _
    simp only [Pi.add_apply, WittPt.map, sigGenPtConstDep]
    fin_cases v <;> fin_cases i <;> simp [CoreLib.JetTheory.sig] <;> simp only
        [h6, h0] <;> simp_all [linForm]

end ExplicitBounds2.Abc.AbcReduction
