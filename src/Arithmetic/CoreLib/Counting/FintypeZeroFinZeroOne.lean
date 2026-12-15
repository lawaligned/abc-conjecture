module

public import Arithmetic.CoreLib.Counting.FintypeZeroIsValidImpLeLeImp

@[expose] public section

namespace CoreLib.Counting.NSAux
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : FintypeZeroPred → AbbrevTriEq → ℕ → Prop}

private lemma mul_one_add_one {x d r c t : ℕ} {Ψ Φ h6 : ℝ} (hr : 0 < r) (hx : x ≤ h6) (hΦ : x * d * Ψ ≤ Φ)
    (ht : d * r * c ≤ t) : x * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) ≤ 2 * Φ + t * h6 ^ 2 := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have ht' : (d * r * c : ℝ) ≤ t := by exact_mod_cast ht
  calc x * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) = 2 * (x * d * Ψ) + d * r * c * x ^ 2 := by
        push_cast; field_simp; ring
    _ ≤ 2 * Φ + t * h6 ^ 2 := by gcongr

lemma existsFintype_add_mul_fin (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) : ∃ c', ∀ (𝒜 : FintypeZeroFinFintype) (X : Type) [Fintype X]
    (π : D → Equiv.Perm X) (nR N K B : ℕ) (Ψ : ℝ), ExistsFintypeImpBoolImp 𝒜 c nR N (fn37 π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → ExistsFintypeImpBoolImp 𝒜 c' nR (N + 6 * B) (fn37 fun k : Σ _ : D, Fin r => π k.1) (c' * (K + 1))
      ((1 + 1) * (Ψ / r) + c' * card X) := by
  obtain ⟨c', hn⟩ := norm D Unit (fun _ => r) (fun _ => hr) c one_pos
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ h hK hB => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, fn225, V, x2, ref, state, existsFintype_pow, load, sq⟩ := h
  refine (hn 𝒜 X X R Λ (fn37 π) (fun k _ o ω => (n k o ω, (false, true), cl k)) K N B (Ψ / r) fn225 V ref (injective14 _)
    (fun k _ o => (existsFintype_pow k o).map (·, (false, true), cl k)) (state.congr (by simp)) (fun k _ => load k) hK
    (fun ω hω => ?_) fun ω hω => ?_).mono le_rfl x2 le_rfl le_rfl le_rfl
  · simpa using fn72 (sq ω hω) hB
  · simp only [← sum_div]
    gcongr
    simpa [Pred12.eqEq14] using sq ω hω

lemma fintypeZero_fin_zero_one (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) :
    ∃ t, FintypeZeroIsValidImpLeLeImp hyp D (Σ _ : D, Fin r) 0 2 1 c t 0 := by
  obtain ⟨c', hn⟩ := existsFintype_add_mul_fin D hr c
  obtain ⟨t, h1, x2, hd⟩ : ∃ t, c' ≤ t ∧ 6 ≤ t ∧ card D * r * c' ≤ t :=
    ⟨c' + 6 + card D * r * c', by omega, by omega, by omega⟩
  refine ⟨t, fun 𝒜 nR N K x3 s B h6 Φ _ _ _ sd hΦ H => ?_⟩
  obtain ⟨X, _, _, π, Ψ, h8, ⟨Y, _, e, h9, comm⟩, state, field18⟩ := H
  refine ⟨X, _, ‹_›, fun k => π k.1, _, by rwa [one_mul],
    ⟨Y, _, e, h9.trans (Nat.le_mul_of_pos_left _ (by omega)), fun k => comm _⟩,
    (hn 𝒜 X π nR N K B Ψ state (sd.mul_add_one_lt h1) (field18.trans hΦ)).mono h1 (Nat.le_add_right _ _) (by gcongr)
      (by gcongr) le_rfl, ?_⟩
  have h10 : card (Σ _ : D, Fin r) = card D * r := by simp
  rw [h10]
  exact mul_one_add_one hr h8 field18 hd

end
end CoreLib.Counting.NSAux
