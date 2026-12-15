module
public import Arithmetic.CoreLib.JetTheory.Lemmas2
public import Arithmetic.CoreLib.JetTheory.InclOfDepMemWtEq

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet
open MvPolynomial

theorem ne_zero_and_isHomogeneous_of_exists_fact : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K]
    [CharP K p] (r : ℕ), r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      inclOf p _ K h ∈ spanAbsExistsMemExists p K m r l (8 * (m + 1) ^ 2 : ℕ) s₀ δ := by
  obtain ⟨s₀, hs⟩ := aux171
  refine ⟨s₀ + 1, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hs l
  obtain ⟨κ, hκ⟩ := ne_zero_and_isHomogeneous (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s₀)))
  refine ⟨m, κ, fun p _ K _ _ _ r hr hp => ?_⟩
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := ne_zero_and_mem_and_mem_wtEq hP hP0
  have h6 : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s₀)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_wtLE_dep_iff.1 (le_wtLE_one_mul h1) a ha
    rw [mem_wtEq_dep_iff.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, oneAddListHeight2_2, hh, hδ, hI⟩ := hκ p hp K (Fin 2) (constDep 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ h6
  refine ⟨h, δ, oneAddListHeight2_2, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (mem_span_abs_exists hγ (inclOf_dep_mem_wtEq (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := mem_add_one3 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end CoreLib.JetTheory.Jet
