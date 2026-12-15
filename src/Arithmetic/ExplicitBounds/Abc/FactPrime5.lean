import Arithmetic.ExplicitBounds.Abc.Basic

open MvPolynomial
noncomputable section
namespace ExplicitBounds2.Abc.AbcReduction
open Arithmetic2
open CoreLib.JetTheory.Jet
open CoreLib.ModP (Fbar)

private theorem mem_iInf3 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} {v : Fin 3}
    {e : ℕ} {g g' : ℝ}
    {P : Alg K (constDep 2 (m + 1))} (h : P ∈ iInfMonConstDep p K m v e g) (hg : g' ≤ g) :
        P ∈ iInfMonConstDep p K m v e g' := by
  refine mem_iInf_iff_sigGen.2 fun I => ?_
  have hI := mem_iInf_iff_sigGen.1 h I
  rw [restrictSupportAbsLeOneZeroDiv, mem_restrictSupport_iff] at hI ⊢
  intro a ha
  exact (sub_le_sub_right hg _).trans (hI ha)

private theorem mem_auxSpace {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m d i N : ℕ}
    {P : Alg K (constDep 2 (m + 1))} (hr : r < p) (hi : 1 ≤ i) (hPN : P ∈ wtEq p _ K 1 N)
    (h6 : ∀ j : Fin 2, P ∈ wtLE p _ K (indWt {j}) (N - d - i))
    (h8 : ∀ (v : Fin 3) (e : ℕ), ¬ p ∣ e → P ∈ iInfMonConstDep p K m v e ((e - 1) * d))
    {I : Mon (constDep 2 (m + 1))} (hI : wdeg p 1 I ≤ 4 * m + 3) :
        D p K I P ∈ auxSpace p K r m d N := by
  have h1 : 0 ≤ wdeg p 1 I := zero_le36 (fun _ => zero_le_one) I
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  simp only [auxSpace, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨⟨?_, fun j => ?_⟩, fun v e he x2 => ?_⟩
  · have hD := mem_wtLE_dep_sub I (mem_wtLE_dep_iff.2 fun a ha => (mem_wtEq_dep_iff.1 hPN a ha).le)
    exact mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 hD a ha).trans (by linarith)
  · have hj : 0 ≤ wdeg p (indWt {j}) I := zero_le36
      (fun l => by unfold indWt; split_ifs <;> norm_num) I
    have hD := mem_wtLE_dep_sub I (h6 j)
    exact mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 hD a ha).trans (by linarith)
  · have hpe : ¬ p ∣ e := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    refine mem_iInf3 (mem_iInf_sub_add (h8 v e hpe) I) ?_
    have : (0 : ℝ) ≤ e + m + 1 := by positivity
    nlinarith

theorem factPrime94 : FactPrimeImpFactPrimeImpAuxPolyExists := by
  intro aux elim r m d i N T hT hm hi hN x2 p _ hr hκ
  obtain ⟨P, hP0, hPN, h6, h8⟩ := aux p (Fbar p) m d i N T hT hm hi x2
  obtain ⟨h, δ, oneAddListHeight2_2, hh, hδ, hI⟩ := elim p (Fbar p) 2 m N P N hN hκ hP0 hPN le_rfl
  refine ⟨h, δ, oneAddListHeight2_2, hh, hδ, ?_⟩
  refine Submodule.span_le.2 ?_ (mem_span_abs_exists hPN (inclOf_dep_mem_wtEq (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine Submodule.mul_mem_mul (mem_auxSpace hr hi hPN h6 h8 ?_) hA
  push_cast at hIc
  linarith

end ExplicitBounds2.Abc.AbcReduction
