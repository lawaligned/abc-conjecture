module
public import Support.NSAux.NSWeightedTotalDegree.WeightedTotalDegreePowEqMul
public import Support.NSAux.InlTrueEq.WeightAddLe
public import Support.NSAux.FactPrimeFieldCharPDef.EqTaylorSubMap

@[expose] public section

noncomputable section
namespace NSAux32
open MvPolynomial
open scoped Polynomial ENNReal

theorem constantCoeff_eq_zero_of_exists_field (l M : ℕ) : ∃ D : ℕ, ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, Struct55 w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → Pred19 w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ Pred19 w D H ∧
        ∀ τ, Struct6 rk τ → Struct48 T τ → MemSupportLe w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    refine ⟨0, fun {σ α k} _ _ {w rk T} hT P N s hP hl hN hs hM => ⟨1, one_ne_zero, ?_, ?_⟩⟩
    · simpa using Pred19.C (w := w) 0 (1 : k)
    · intro τ _ _ h
      exfalso
      have h0 : ({v | rk v < 0} : Set σ) = ∅ := by simp
      rw [h0, supported_empty, Algebra.mem_bot] at hl
      obtain ⟨c, rfl⟩ := hl
      rw [AlgHom.commutes] at h
      have hc : c ≠ 0 := by rintro rfl; simp at hP
      have := h 0 (by simp [mem_support_iff, hc])
      simp at this
      omega
  | succ l ih =>
    obtain ⟨D, hD⟩ := ih (8 * (2 * M + 1) ^ 2)
    refine ⟨2 * M + D, fun {σ α k} _ _ {w rk T} hT P N s hP hl hN hs hM => ?_⟩
    obtain ⟨H, U, P₁, r, hH, x2, h6, x3, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [h6, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; simp at h6; exact hP h6
    have hN₁ := hN.pred22 hP hd
    have hl₁ := mem_supported5 hl hP hd
    obtain ⟨Q, hPQ, x4, hQl, hQ⟩ := fn241 (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hs' : 0 < s - (s - 1) / 2 := by omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) := by
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, x5, x6, hs'', x7, h8⟩ :=
      elim hT.zeroLt hT.aux54 hP₁ hPQ hl₁ hQl hN₁ x4 hs' hM'
    obtain ⟨H', x8, x9, h9⟩ := hD hT R N' s' hR x5 x6 hs'' x7
    refine ⟨H * H', mul_ne_zero hH x8, x2.mul x9, fun τ ht hc h => ?_⟩
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := x3
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [h6, map_mul] at h
      have h₁ := h.aux164 hU
      rw [h9 τ ht hc (h8 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end NSAux32
