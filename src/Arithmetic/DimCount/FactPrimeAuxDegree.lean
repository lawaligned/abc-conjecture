import Arithmetic.DimCount.Statement

open MvPolynomial
namespace Arithmetic2.DimCount
open CoreLib.JetTheory.Jet

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

private theorem mem_iInf5 {P : Alg K (constDep 2 (m + 1))} {v : Fin 3} {e : ℕ} {g g' : ℝ}
    (hP : P ∈ iInfMonConstDep p K m v e g) (hg : g' ≤ g) : P ∈ iInfMonConstDep p K m v e g' :=
  mem_iInf_iff_sigGen.2 fun I => (mem_restrictSupport_iff _).2 fun _ ha =>
    (sub_le_sub_right hg _).trans ((mem_restrictSupport_iff _).1 (mem_iInf_iff_sigGen.1 hP I) ha)

private theorem mem_iInf2 (P : Alg K (constDep 2 (m + 1))) {v : Fin 3} {e : ℕ} {g : ℝ}
    (hg : g ≤ 0) : P ∈ iInfMonConstDep p K m v e g :=
  mem_iInf_iff_sigGen.2 fun I => (mem_restrictSupport_iff _).2 fun _ _ =>
    (sub_nonpos.2 (hg.trans (mul_nonneg (by positivity)
      (zero_le36 (fun _ => zero_le_one) I)))).trans (by positivity)

private theorem one_alg_mem_wtLE2 {ω : Fin 2 → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) :
    (1 : Alg K (constDep 2 (m + 1))) ∈ wtLE p _ K ω γ := by
  refine mem_wtLE_dep_iff.2 fun a ha => ?_
  rw [support_one, Finset.mem_singleton] at ha
  subst ha
  simpa [wdeg] using hγ

private theorem factPrime_auxDegree {l : ℕ} (hl : l < 3) (k : ℕ) :
    NSFactPrimeField.FactPrimeFieldInfiniteCharP 4 l k (auxDegreePowSubNParam l) := by
  intro p _ K _ _ _ r _ _
  refine ⟨1, 0, one_ne_zero, isHomogeneous_one _ _, Nat.zero_le _, ?_⟩
  rw [map_one]
  refine Submodule.subset_span ⟨1, mem_iInf_mul_sub.2 ⟨fun i => one_alg_mem_wtLE2 (by positivity),
    fun v e he _ => mem_iInf2 _ ?_⟩, 1, one_alg_mem_wtLE2 (by simp), (mul_one 1).symm⟩
  have hl' : (l : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hl
  have h6 : (1 : ℝ) ≤ e := by exact_mod_cast he
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  push_cast
  nlinarith

theorem leImp20 : LeImpImpFactPrimeImpFactPrime := by
  intro le_mul_pow_mul_and aux elim l
  by_cases hl : l < 3
  · exact factPrime_auxDegree hl _
  obtain ⟨h, rfl⟩ : ∃ h, l = h + 3 := ⟨l - 3, by omega⟩
  have h8 : powSubDefNParamEq (h + 3) = 2 ^ h := by simp [powSubDefNParamEq]
  intro p _ K _ _ _ r hr hκ
  unfold auxDegreePowSubNParam at hκ
  rw [h8] at hκ ⊢
  generalize ht : 2 * (2 ^ h + 1) ^ 2 = t
  have h9 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have h10 : 5 ≤ t := by rw [← ht]; nlinarith
  have x2 := le_mul_pow_mul_and h t h10
  have h11 : (0 : ℝ) < 4 * t / Real.log 2 := by
    have : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    exact div_pos (by positivity) (Real.log_pos one_lt_two)
  obtain ⟨P, hP0, hPN, hPdeg, x3⟩ := aux p K (2 ^ h) _ _ _ _ h11 h9 (by omega) x2
  have hN : 8 * t * (h + 3) + 17 * t = NParam (h + 3) := by
    rw [NParam, h8, ← ht]; ring
  rw [hN] at hPN
  obtain ⟨f, δ, x4, hf, hδ, x5⟩ := elim p K 2 (2 ^ h) (NParam (h + 3)) P _
    (Nat.succ_le_of_lt (by unfold NParam; positivity)) hκ hP0 hPN le_rfl
  refine ⟨f, δ, x4, hf, hδ, Submodule.span_mono ?_
    (mem_span_abs_exists hPN (inclOf_dep_mem_wtEq (fun _ => Nat.succ_pos _) hf) x5)⟩
  rintro _ ⟨I, h14, A, hA, rfl⟩
  refine ⟨_, mem_iInf_mul_sub.2 ⟨fun j => ?_, fun v e he x6 => ?_⟩, A, hA, rfl⟩
  ·
    have x7 := mem_wtLE_dep_sub I (hPdeg j)
    have hI0 : 0 ≤ wdeg p (indWt {j}) I :=
      zero_le36 (fun l => by unfold indWt; split_ifs <;> norm_num) I
    refine mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 x7 a ha).trans ?_
    have hsub : ((8 * t * (h + 3) + 17 * t : ℕ) : ℝ) - ((4 * t * (h + 3) : ℕ) : ℝ) - (t : ℝ) =
        ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) * (((h + 3 : ℕ) : ℝ) + ((4 : ℕ) : ℝ)) := by
      subst ht; push_cast; ring
    linarith
  · have hp : ¬ p ∣ e := Nat.not_dvd_of_pos_of_lt he (x6.trans_lt hr)
    refine mem_iInf5 (mem_iInf_sub_add (x3 v e hp) I) ?_
    have hD : ((4 * t * (h + 3) : ℕ) : ℝ) =
        ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) * ((h + 3 : ℕ) : ℝ) := by
      subst ht; push_cast; ring
    have h15 : ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) = 8 * (((2 ^ h : ℕ) : ℝ) + 1) ^ 2 := by
      push_cast; ring
    have hx : (1 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by exact_mod_cast h9
    have hI0 : 0 ≤ wdeg p 1 I := zero_le36 (fun _ => zero_le_one) I
    have h16 : wdeg p 1 I ≤ 4 * ((2 ^ h : ℕ) : ℝ) + 3 := by
      push_cast at h14 ⊢
      linarith
    have h6 : (1 : ℝ) ≤ e := by exact_mod_cast he
    rw [hD, h15, Nat.cast_ofNat]
    set x : ℝ := ((2 ^ h : ℕ) : ℝ)
    have h17 : ((e : ℝ) + x + 1) * wdeg p 1 I ≤ ((e : ℝ) * (x + 2)) * (4 * (x + 1)) :=
      mul_le_mul (by nlinarith) (by linarith) hI0 (by positivity)
    have h18 : 0 ≤ (e : ℝ) * ((x + 1) * (7 * x + 6)) := by positivity
    linarith

end Arithmetic2.DimCount
