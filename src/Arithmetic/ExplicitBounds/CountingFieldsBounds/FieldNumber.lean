import Arithmetic.ExplicitBounds.CountingFieldsBounds.ElimEqGtRenameOne
import Arithmetic.ExplicitBounds.NSFieldNumberField.IsIntegral
import Arithmetic.ExplicitBounds.CountingFieldsBounds.MvPolynomial6

section

noncomputable section
namespace ExplicitBounds2.CountingFieldsBounds2.TowerConstants2.FieldNumberImpFieldNumberImpZeroLt
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2 MvPolynomial Arithmetic2.V.NSExistsFiniteImp2.NSCommRingFintype

theorem aux102 {d : ℕ} (a : Fin d) :
    (∑ b, C ((Pi.single a (1 : ℤ) : Fin d → ℤ) b) * X b : MvPolynomial (Fin d) ℤ) = X a := by
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same, map_one, one_mul]

theorem fieldAbsolute5 {B d : ℕ} {Φ : Type} {ξ : Φ → MvPolynomial (Fin d) ℤ} (h : ExistsEqAnd B 1 ξ)
    (a : Fin d) :
    FieldAbsoluteValueFinImpStruct B ξ (X a) := by
  have hd := h.2 (Pi.single a 1) fun b => by
    rcases eq_or_ne b a with rfl | hb
    · simp
    · simp [Pi.single_eq_of_ne hb]
  rwa [aux102] at hd

theorem fieldAbsolute_sub {B d : ℕ} {Φ : Type} {ξ : Φ → MvPolynomial (Fin d) ℤ}
    (h : ExistsEqAnd B 1 ξ)
    {a b : Fin d} (hab : a ≠ b) : FieldAbsoluteValueFinImpStruct B ξ (X a - X b) := by
  have hd := h.2 (Pi.single a 1 - Pi.single b 1) fun c => by
    simp only [Pi.sub_apply, Pi.single_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hab
    · norm_num
    · norm_num
    · norm_num
  simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, aux102] at hd
  exact hd

theorem padicNorm_mul_le_one {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (h : padicNorm p x < 1) :
    padicNorm p x * p ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  rw [padicNorm.eq_zpow_of_nonzero hx] at h ⊢
  have fn94 : -padicValRat p x < 0 := (zpow_lt_one_iff_right₀ hp1).1 h
  calc (p : ℚ) ^ (-padicValRat p x) * p = (p : ℚ) ^ (-padicValRat p x + 1) :=
        (zpow_add_one₀ (by positivity) _).symm
    _ ≤ 1 := zpow_le_one_of_nonpos₀ hp1.le (by omega)

end ExplicitBounds2.CountingFieldsBounds2.TowerConstants2.FieldNumberImpFieldNumberImpZeroLt

namespace ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2 _root_.NumberField MvPolynomial Arithmetic2.V.NSExistsFiniteImp2.NSCommRingFintype
  CountingFieldsBounds2.TowerConstants2.FieldNumberImpFieldNumberImpZeroLt

theorem fieldNumber61 : FieldNumberImpFieldNumberImpZeroLt := by
  intro field161 radical struct2 strict B d m F Φ _ _ τ z R e v a ξ x2 hDL hinj hint x3 he fn94 x4
  generalize hβ : (fun b => Polynomial.aeval (z b) R) = β at fn94
  have h6 : β a = Polynomial.aeval (z a) R := by rw [← hβ]
  rw [← h6]
  have hB0 : 0 < B := lt_of_lt_of_le a.pos x2
  have h8 : B ≤ B * B := Nat.le_mul_self B
  obtain ⟨x5, x6, hw, -⟩ := field161 F
  apply NSFieldNumberField.NSIsIntegral.isIntegral4
  intro w
  obtain ⟨hn, h9, -, -⟩ := hw w
  obtain ⟨p, h10⟩ : ∃ p, x5 w = p := ⟨_, rfl⟩
  rw [h10] at h9
  have := Fact.mk p.2
  have h11 : ∀ k : ℕ, w (k : F) ≤ 1 := fun k =>
    by simpa using NSFieldNumberField.NSIsIntegral.le_one10 (F := F) h9
         (padicNorm.of_nat (p := (p : ℕ)) k)
  by_cases hA : (p : ℕ) ∣ m * (B * B).factorial
  ·
    have hw1 : IsNonarchimedean w.1 := fun x y => FinitePlace.add_le w x y
    have hT := (struct2 B hB0).2 F w.1 hw1
    have h14 : ∀ t : ℚ, w.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ x6 w := h9
    have hΛ : ∀ i, w.1 (fn164 (fn273 z) (fn12 z β) (ξ i)) ≤
        ((1 : ℚ) : ℝ) ^ x6 w * w.1 (aeval (fn273 z) (ξ i)) := by
      intro i
      rw [he, fn94]
      have h := x4 i p p.2
      rw [if_pos (Or.inl hA)] at h
      exact CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpFieldNumber.eq_gt_eq_gt_le_pow_mul w.1 h14 e v (ξ i) zero_le_one h
    have hs := FieldNumberImpFieldNumberImpZeroLt.fieldAbsolute5 hDL a F w.1 _ _ z β 1 hT hinj (by positivity) hΛ
      (by rw [one_mul, aeval_X]; exact NSFieldNumberField.NSIsIntegral.one_le_one (hint a) w)
    rw [one_mul, CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpFieldNumber.eq222, Rat.cast_one, one_pow] at hs
    obtain ⟨c, hc⟩ := CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpFieldNumber.factorial_pow_dvd_mul B B
    have heq : ((B * B).factorial : F) * β a = (c : F) * ((B.factorial : F) ^ B * β a) := by
      rw [hc]
      push_cast
      ring
    rw [heq, map_mul]
    refine mul_le_one₀ (h11 c) (apply_nonneg w _) ?_
    rw [map_mul, map_pow]
    exact hs
  have h15 : ¬ (p : ℕ) ∣ m := fun h => hA (h.mul_right _)
  have h16 : ¬ (p : ℕ) ∣ (B * B).factorial := fun h => hA (h.mul_left m)
  have hwp : w ((p : ℕ) : F) < 1 := by
    have hp1 : (1 : ℚ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
    simpa using NSFieldNumberField.NSIsIntegral.lt_one2 (F := F) h9 hn.ne' (t := ((p : ℕ) : ℚ))
      (by rw [padicNorm.padicNorm_p_of_prime]; exact inv_lt_one_of_one_lt₀ hp1)
  have h17 : ∀ w' : FinitePlace F, w' ((p : ℕ) : F) < 1 →
      w' ((p : ℕ) * Polynomial.aeval (z a) R) < 1 := by
    intro w' hw'
    rw [← h6]
    obtain ⟨hn', h18, -, -⟩ := hw w'
    have hq' : x5 w' = p := by
      by_contra h19
      have := Fact.mk (x5 w').2
      have h1 := h18 ((p : ℕ) : ℚ)
      rw [padicNorm.padicNorm_of_prime_of_ne (fun h => h19 (Subtype.ext h))] at h1
      simp only [Rat.cast_natCast, Rat.cast_one, one_pow] at h1
      rw [h1] at hw'
      exact lt_irrefl _ hw'
    rw [hq'] at h18
    have h20 : x6 w' ≠ 0 := hn'.ne'
    have hv' : ∀ t : ℚ, w'.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ x6 w' := h18
    have hw1 : IsNonarchimedean w'.1 := fun x y => FinitePlace.add_le w' x y
    have h22 : ∀ k : ℕ, k ∣ (B * B).factorial → w'.1 (k : F) = 1 := by
      intro k hk
      have h := hv' (k : ℚ)
      rw [(padicNorm.nat_eq_one_iff k).2 (fun h => h16 (h.trans hk))] at h
      simpa using h
    have hunit : ∀ k : ℕ, 0 < k → k ≤ B * B → w'.1 (k : F) = 1 := fun k hk x7 =>
      h22 k (Nat.dvd_factorial hk x7)
    have s3 : Struct8 w'.1 B 1 := by
      have hT := (struct2 B hB0).2 F w'.1 hw1
      rwa [h22 _ (Nat.factorial_dvd_factorial h8)] at hT
    set Λ : ℝ := (((p : ℕ) : ℚ) : ℝ) ^ x6 w' with h24
    have h25 : 0 < Λ := pow_pos (by exact_mod_cast p.2.pos) _
    have hΛ : ∀ i, w'.1 (fn164 (fn273 z) (fn12 z β) (ξ i)) ≤
        Λ * w'.1 (aeval (fn273 z) (ξ i)) := by
      intro i
      rw [he, fn94]
      have h := x4 i p p.2
      refine CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpFieldNumber.eq_gt_eq_gt_le_pow_mul w'.1 hv' e v (ξ i)
          (by positivity) (h.trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ (padicNorm.nonneg _)
      split_ifs
      · exact_mod_cast p.2.one_lt.le
      · exact le_rfl
    have hdiff : ∀ a₁ b₁, w'.1 (β a₁ - β b₁) ≤ Λ * w'.1 (z a₁ - z b₁) := by
      intro a₁ b₁
      by_cases hab : a₁ = b₁
      · subst hab
        simp
      have hz : z a₁ - z b₁ ≠ 0 := sub_ne_zero.2 (hinj.ne hab)
      have hs := FieldNumberImpFieldNumberImpZeroLt.fieldAbsolute_sub hDL hab F w'.1 1 Λ z β (z a₁ - z b₁)⁻¹ s3 hinj
          h25.le hΛ
        (by rw [map_sub, aeval_X, aeval_X, inv_mul_cancel₀ hz, map_one])
      rw [one_pow, one_mul, CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpFieldNumber.sub_eq_sub5, map_mul, map_inv₀] at hs
      calc w'.1 (β a₁ - β b₁) ≤ w'.1 (z a₁ - z b₁) * Λ := (inv_mul_le_iff₀ (w'.1.pos hz)).1 hs
        _ = Λ * w'.1 (z a₁ - z b₁) := mul_comm _ _
    have he1 : ∀ i, padicNorm (p : ℕ) (e i) ≤ 1 := by
      intro i
      have hc : IsIntegral ℤ ((e i : ℚ) : F) := by
        have h := CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpFieldNumber.isIntegral9 z hint i
        rwa [he] at h
      have h := NSFieldNumberField.NSIsIntegral.one_le_one hc w'
      rw [h18] at h
      exact_mod_cast (pow_le_one_iff_of_nonneg (by exact_mod_cast padicNorm.nonneg _) h20).1 h
    have h26 : ∀ i, w'.1 (fn12 z β i) ≤ 1 := by
      intro i
      rw [fn94]
      show w'.1 ((v i : ℚ) : F) ≤ 1
      have h27 : padicNorm (p : ℕ) (v i) ≤ 1 := by
        obtain ⟨j, hj⟩ := hDL.1 i
        have h := x4 j p p.2
        rw [hj, CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpFieldNumber.eq222, aeval_X] at h
        by_cases h1 : padicNorm (p : ℕ) (e i) = 1
        · rw [if_pos (Or.inr h1), h1] at h
          simpa using h
        · rw [if_neg (fun h2 => h2.elim hA h1)] at h
          exact h.trans (FieldNumberImpFieldNumberImpZeroLt.padicNorm_mul_le_one (lt_of_le_of_ne (he1 i) h1))
      rw [hv']
      exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast h27)
    have h28 : 1 < Λ := one_lt_pow₀ (by exact_mod_cast p.2.one_lt) h20
    have hlt := strict F w'.1 d Λ z β hw1 h28
        (fun k hk h29 => hunit k hk ((h29.trans x2).trans h8))
      (fun b => NSFieldNumberField.NSIsIntegral.one_le_one (hint b) w') h26 hdiff a
    have h30 : w' ((p : ℕ) : F) = Λ⁻¹ := by
      have h := h18 ((p : ℕ) : ℚ)
      rw [padicNorm.padicNorm_p_of_prime] at h
      rw [h24]
      simpa using h
    rw [map_mul, h30]
    exact (inv_mul_lt_iff₀ h25).2 (by rw [mul_one]; exact hlt)
  have hle := radical F τ m p (z a) R x3 p.2 h15 h17 w hwp
  rw [← h6] at hle
  rw [map_mul]
  exact (mul_le_of_le_one_left (apply_nonneg w _) (h11 _)).trans hle

end ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
