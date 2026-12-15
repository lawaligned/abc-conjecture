import Arithmetic.ExplicitBounds.CountingFieldsBounds.ElimEqGtRenameOne
import Arithmetic.ExplicitBounds.CountingFieldsBounds.RenameEqComp

section

noncomputable section
namespace ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2 MvPolynomial
open Arithmetic2.V.NSExistsFiniteImp2 (fn164 PrimeImpPadicNormLePadicNorm)
open Fintype (card)

namespace FintypeImpMvPolynomial2

theorem sub_eq_sub6 {σ R : Type} [Fintype σ] [CommRing R] (e v v' : σ → R)
    (f : MvPolynomial σ ℤ) :
    fn164 e (v - v') f = fn164 e v f - fn164 e v' f := by
  simp [fn164, sub_mul, Finset.sum_sub_distrib]

theorem eq_zero21 {σ : Type} [Fintype σ] {M : ℕ} {e v : σ → ℚ} {f : MvPolynomial σ ℤ}
    (h : PrimeImpPadicNormLePadicNorm M e v f) (h0 : aeval e f = 0) : fn164 e v f = 0 := by
  have := Fact.mk Nat.prime_two
  have h2 := h 2 Nat.prime_two
  rw [h0, padicNorm.zero, zero_mul] at h2
  exact padicNorm.zero_of_padicNorm_eq_zero (le_antisymm h2 (padicNorm.nonneg _))

theorem mul_abs_le_abs {c ρ : ℕ} {η L h6 A h8 : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hη : 4 * c * ρ * η ≤ 1)
    (h1 : 4 * c * |h6| ≤ |h8|) (h2 : |L - h6| ≤ 2 * ρ * |A - h8|) (h3 : |A - h8| ≤ η * |A|) :
    c * |L| ≤ |A| := by
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h9 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h10 : (1 : ℝ) ≤ c * ρ := one_le_mul_of_one_le_of_one_le hc1 h9
  have x2 := abs_nonneg A
  have h11 : η ≤ 1 / 4 := by
    by_contra h0
    have h : 1 / 4 < η := lt_of_not_ge h0
    have : (4 : ℝ) * η ≤ 4 * (c * ρ) * η := by nlinarith
    nlinarith
  have h14 : η * |A| ≤ |A| / 4 := by nlinarith
  have h15 : |h8| ≤ |A| + |A - h8| :=
    abs_le.2 ⟨by linarith [neg_abs_le A, le_abs_self (A - h8)], by
        linarith [le_abs_self A, neg_abs_le (A - h8)]⟩
  have h16 : |L| ≤ |h6| + |L - h6| :=
    abs_le.2 ⟨by linarith [neg_abs_le h6, neg_abs_le (L - h6)], by
        linarith [le_abs_self h6, le_abs_self (L - h6)]⟩
  have h17 : 4 * (c * |h6|) ≤ |A| + |A| / 4 := by linarith
  have h18 : c * |L - h6| ≤ |A| / 2 := by
    calc (c : ℝ) * |L - h6| ≤ c * (2 * ρ * (η * |A|)) := by gcongr; exact h2.trans (by gcongr)
      _ = (4 * c * ρ * η) * |A| / 2 := by ring
      _ ≤ 1 * |A| / 2 := by gcongr
      _ = |A| / 2 := by ring
  have x3 := mul_le_mul_of_nonneg_left h16 (by positivity : (0 : ℝ) ≤ c)
  nlinarith

end FintypeImpMvPolynomial2

theorem fintypeImp4 : FintypeImpMvPolynomial2 := by
  intro c M k ρ σ Φ _ _ ξ η e hc hρ hη x2 x3
  classical
  set y : Option (Fin k) × σ → ℚ := fun l => e l.1 l.2 with hy
  set K : ℕ := 4 * c * ρ with hK
  have h9 : 2 * K < 8 * c * ρ + 1 := by rw [hK]; ring_nf; omega
  let idx : ℚ → Fin (8 * c * ρ + 1) := fun t =>
    ⟨min (Int.toNat (⌊(4 * c : ℚ) * t⌋ + K)) (2 * K), lt_of_le_of_lt (min_le_right _ _) h9⟩
  let ratio : (Option (Fin k) × σ → ℚ) → Φ → ℚ := fun w i =>
    fn164 y w (rename (Prod.mk (none : Option (Fin k))) (ξ i)) / aeval y
        (rename (Prod.mk (none : Option (Fin k))) (ξ i))
  let eqv : (Φ → Fin (8 * c * ρ + 1)) ≃ Fin ((8 * c * ρ + 1) ^ card Φ) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun w => eqv fun i => idx (ratio w i), ?_⟩
  rintro ⟨v, v', h10, hcol, hsym⟩
  set d := v - v' with hd
  have hA : ∀ (j : Option (Fin k)) (f : MvPolynomial σ ℤ), aeval y (rename (Prod.mk j) f) =
      aeval (e j) f := by
    intro j f; rw [aeval_rename]; rfl
  have h11 : ∀ (j : Option (Fin k)) (f : MvPolynomial σ ℤ),
      fn164 y d (rename (Prod.mk j) f) = fn164 (e j) (fun l => d (j, l)) f := by
    intro j f; rw [CountingFieldsBounds2.NSAux27.rename_eq_comp (Prod.mk_right_injective j)]; rfl
  have h14 : ∀ p, aeval y (elimEqGtRenameOne k ξ p) = 0 → fn164 y d (elimEqGtRenameOne k ξ p) = 0 :=
    fun p h0 => FintypeImpMvPolynomial2.eq_zero21 (hsym p).1 h0
  have hdiff : ∀ p, |fn164 y d (elimEqGtRenameOne k ξ p)| ≤
      2 * ρ * |aeval y (elimEqGtRenameOne k ξ p)| := by
    intro p
    by_cases h0 : aeval y (elimEqGtRenameOne k ξ p) = 0
    · rw [h14 p h0, h0]; simp
    · obtain ⟨mulPowLe2, mulPow2⟩ := (hsym p).2 h0
      rw [hd, FintypeImpMvPolynomial2.sub_eq_sub6]
      calc |fn164 y v (elimEqGtRenameOne k ξ p) - fn164 y v' (elimEqGtRenameOne k ξ p)|
          ≤ |fn164 y v (elimEqGtRenameOne k ξ p)| + |fn164 y v' (elimEqGtRenameOne k ξ p)| := abs_sub _ _
        _ ≤ 2 * ρ * |aeval y (elimEqGtRenameOne k ξ p)| := by linarith
  have h15 : ∀ i, 4 * c * |fn164 y d (rename (Prod.mk (none : Option (Fin k))) (ξ i))| ≤
      |aeval y (rename (Prod.mk (none : Option (Fin k))) (ξ i))| := by
    intro i
    have hs : elimEqGtRenameOne k ξ (Sum.inl (none, i)) =
        rename (Prod.mk (none : Option (Fin k))) (ξ i) := rfl
    by_cases h0 : aeval y (rename (Prod.mk (none : Option (Fin k))) (ξ i)) = 0
    · rw [← hs] at h0 ⊢; rw [h14 _ h0, h0]; simp
    · obtain ⟨mulPowLe2, mulPow2⟩ := (hsym (Sum.inl (none, i))).2 (hs ▸ h0)
      rw [hs] at mulPowLe2 mulPow2
      set f := rename (Prod.mk (none : Option (Fin k))) (ξ i) with hf
      have hpos : 0 < |aeval y f| := abs_pos.2 h0
      have hr : ∀ w, |fn164 y w f| ≤ ρ * |aeval y f| → |ratio w i| ≤ ρ := by
        intro w hw
        show |fn164 y w f / aeval y f| ≤ ρ
        rw [abs_div, div_le_iff₀ hpos]; exact hw
      have hidx : idx (ratio v i) = idx (ratio v' i) := congrFun (eqv.injective hcol) i
      have x4 := CountingFieldsBounds2.NSAux27.aux73 (c := 4 * c) (B := ρ)
          (K := K)
        (by positivity) (le_of_eq (by rw [hK]; push_cast; ring)) (hr v mulPowLe2) (hr v' mulPow2)
            (congrArg Fin.val hidx)
      have hLr : fn164 y d f = aeval y f * (ratio v i - ratio v' i) := by
        rw [hd, FintypeImpMvPolynomial2.sub_eq_sub6, mul_sub]
        show _ = aeval y f * (fn164 y v f / aeval y f) - aeval y f * (fn164 y v' f / aeval y f)
        rw [mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0]
      rw [hLr, abs_mul]
      have h4 : (0 : ℚ) < 4 * c := by positivity
      calc (4 * c : ℚ) * (|aeval y f| * |ratio v i - ratio v' i|) ≤
            4 * c * (|aeval y f| * (1 / (4 * c))) := by
            gcongr
        _ = |aeval y f| := by field_simp
  have hsize : ∀ (j : Option (Fin k)) (i : Φ), (c : ℚ) * |fn164 (e j) (fun l => d (j, l)) (ξ i)| ≤
      |aeval (e j) (ξ i)| := by
    rintro (_ | j) i
    · have h := h15 i
      rw [h11, hA] at h
      have : (c : ℚ) * |fn164 (e none) (fun l => d (none, l)) (ξ i)| ≤
          4 * c * |fn164 (e none) (fun l => d (none, l)) (ξ i)| := by
        have := abs_nonneg (fn164 (e none) (fun l => d (none, l)) (ξ i))
        nlinarith
      linarith
    · have h1 := h15 i
      have h2 := hdiff (Sum.inr (j, i))
      have hs : elimEqGtRenameOne k ξ (Sum.inr (j, i)) =
          rename (Prod.mk (some j)) (ξ i) - rename (Prod.mk (none : Option (Fin k))) (ξ i) := rfl
      rw [hs, CountingFieldsBounds2.NSAux27.sub_eq_sub3, map_sub, h11, h11, hA, hA] at h2
      rw [h11, hA] at h1
      have h3 := x3 j i
      generalize fn164 (e (some j)) (fun l => d (some j, l)) (ξ i) = L at h2 ⊢
      generalize fn164 (e none) (fun l => d (none, l)) (ξ i) = h6 at h1 h2
      generalize aeval (e (some j)) (ξ i) = A at h2 h3 ⊢
      generalize aeval (e none) (ξ i) = h8 at h1 h2 h3
      have h16 : 4 * (c : ℝ) * |(h6 : ℝ)| ≤ |(h8 : ℝ)| := by exact_mod_cast h1
      have h2' : |(L : ℝ) - h6| ≤ 2 * ρ * |(A : ℝ) - h8| := by exact_mod_cast h2
      have h17 : |(A : ℝ) - h8| ≤ η * |(A : ℝ)| := by exact_mod_cast h3
      have := FintypeImpMvPolynomial2.mul_abs_le_abs hc hρ hη h16 h2' h17
      exact_mod_cast this
  have h18 : ∀ j, (fun l => d (j, l)) = 0 := by
    intro j
    apply x2 j
    intro i
    refine ⟨hsize j i, fun q hq => ?_⟩
    have h := (hsym (Sum.inl (j, i))).1 q hq
    have hs : elimEqGtRenameOne k ξ (Sum.inl (j, i)) = rename (Prod.mk j) (ξ i) := rfl
    rw [hs, h11, hA] at h
    exact h
  exact h10 (sub_eq_zero.1 (funext fun l => congrFun (h18 l.1) l.2))

end ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
