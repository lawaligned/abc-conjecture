import Arithmetic.ExplicitBounds.NSAux.EqInlSub
import Arithmetic.CoreLib.JetTheory.OneVariableImp
import Arithmetic.CoreLib.JetTheory.DepMemVanishAtIntPt
import Arithmetic.CoreLib.JetTheory.InclOfDepMemWtEq

section

noncomputable section
namespace ExplicitBounds2.NSAux11
open scoped NNReal BigOperators
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

variable {ι κ φ : Type} {n s : ℕ} {p : ℕ} [Fact p.Prime]

private theorem renameInl_eq_mem_wtLE {γ : ℝ} {Q : Alg (ModP.Fbar p) fun _ : ι => n}
    (hQ : Q ∈ wtLE p _ _ 1 γ) :
    renameInlOneEq (κ := κ) (φ := φ) (s := s) p n Q ∈ wtLE p (absInrInl ι κ φ n s) _ 1 γ :=
  NSEq30.rename_oneVariable_mem_wtLE (dep := absInrInl ι κ φ n s) (φ := Sum.inl) (fun _ => rfl) hQ

private theorem inclOf_eq_gt_mem_wtLE [Finite ι] (hn : 0 < n) {k : ℕ} {P : MvPolynomial ι (ModP.Fbar p)}
    (hP : P.totalDegree ≤ k) :
    inclOf p (fun _ : ι => n) (ModP.Fbar p) P ∈ wtLE p (fun _ : ι => n) (ModP.Fbar p) 1 k := by
  classical
  cases nonempty_fintype ι
  rw [← sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => mem_wtLE_dep_iff.2 fun a ha => ?_
  rw [mem_wtEq_dep_iff.1 (inclOf_dep_mem_wtEq (fun _ => hn) (homogeneousComponent_isHomogeneous δ P)) a ha]
  exact_mod_cast (Finset.mem_range_succ_iff.1 hδ).trans hP

private theorem aux459 [Finite ι] [Finite κ] (ρ : κ → MvPolynomial ι ℤ) {k : ℕ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (hn : 0 < n) (B : Mon fun _ : κ => n) :
    ev (ModP.Fbar p) (fun _ : κ => n)
        (fun c => aeval (genPt p (fun _ : ι => n) (ModP.Fbar p)) (ρ c)) (monomial B 1) ∈
      wtLE p (fun _ : ι => n) (ModP.Fbar p) 1 (k * wdeg p 1 B) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu (l : ι) : NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) (ModP.Fbar p) (m + 1) Finset.univ)
      1 m (genPt p (fun _ : ι => m + 1) (ModP.Fbar p) l) := by
    simpa using leCoeff_dep_mem_pow (p := p) (dep := fun _ : ι => m + 1) (K := ModP.Fbar p)
      (n := m + 1) Finset.univ l m
  have hz (c : κ) : NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) (ModP.Fbar p) (m + 1) Finset.univ)
      (k : ℤ) m (aeval (genPt p (fun _ : ι => m + 1) (ModP.Fbar p)) (ρ c)) := by
    simpa using FactPrimeLtImp.leCoeff_mul_aeval (NSEq30.monotone17 (p := p)) zero_le_one hu (hρ c)
  refine NSEq30.mem_wtLE_dep_mul2 (fun _ => le_rfl) hz (mem_wtLE_dep_iff.2 fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

theorem fintypeImp22 : FintypeImpMvPolynomial := by
  intro ι κ φ _ _ _ n s k ρ u p _ hn hρ hu
  refine ⟨fun j hj f => renameInl_eq_mem_wtLE (inclOf_eq_gt_mem_wtLE hn ?_),
    fun B => renameInl_eq_mem_wtLE (aux459 ρ hρ hn B)⟩
  exact (Finset.sup_mono (support_map_subset _ _)).trans (hu j hj f)

end ExplicitBounds2.NSAux11
