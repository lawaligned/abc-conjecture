import Arithmetic.V.NSExistsFiniteImp.MvPolynomialImpZeroLt
import Arithmetic.V.EffectiveForm.LiftPow
import Arithmetic.ExplicitBounds.NSFieldNumberField.IsIntegral

section

noncomputable section
namespace ExplicitBounds2.CountingFieldsBounds2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2
namespace NSCommRingFintype
open Arithmetic2.V.NSExistsFiniteImp2.NSCommRingFintype
namespace MvPolynomialImpFieldNumber
open _root_.NumberField MvPolynomial Arithmetic2.V.EffectiveForm

section Algebra
variable {F : Type} [Field F] [CharZero F]

theorem aeval_eq_gt_eq2 {ι : Type} (e : ι → ℚ) (f : MvPolynomial ι ℤ) :
    aeval (fun i => (e i : F)) f = ((aeval e f : ℚ) : F) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem eq_gt_eq_gt_eq {ι : Type} [Fintype ι] (e v : ι → ℚ) (f : MvPolynomial ι ℤ) :
    fn164 (fun i => (e i : F)) (fun i => (v i : F)) f = ((fn164 e v f : ℚ) : F) := by
  simp only [fn164, aeval_eq_gt_eq2, Rat.cast_sum, Rat.cast_mul]

theorem eq_gt_eq_gt_le_pow_mul (w : AbsoluteValue F ℝ) {p n : ℕ}
    (h6 : ∀ t : ℚ, w (t : F) = ((padicNorm p t : ℚ) : ℝ) ^ n) {ι : Type} [Fintype ι] (e v : ι → ℚ)
    (f : MvPolynomial ι ℤ) {c : ℚ} (hc : 0 ≤ c)
        (h : padicNorm p (fn164 e v f) ≤ padicNorm p (aeval e f) * c) :
    w (fn164 (fun i => (e i : F)) (fun i => (v i : F)) f) ≤ (c : ℝ) ^ n * w
        (aeval (fun i => (e i : F)) f) := by
  rw [eq_gt_eq_gt_eq, aeval_eq_gt_eq2, h6, h6, ← mul_pow]
  refine pow_le_pow_left₀ (by exact_mod_cast padicNorm.nonneg _) ?_ n
  rw [mul_comm]
  exact_mod_cast h

end Algebra

theorem eq222 {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (a : ι) : fn164 y u
    (X a) = u a := by
  classical
  simp [fn164, pderiv_X, Pi.single_apply]

theorem sub_eq_sub5 {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (a b : ι) :
    fn164 y u (X a - X b) = u a - u b := by
  rw [← eq222 y u a, ← eq222 y u b]
  simp only [fn164, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem one_add_eq {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (i : ι) :
    fn164 y u (C 1 + X i) = u i := by
  rw [← eq222 y u i]
  simp only [fn164, map_add, pderiv_C, zero_add]

theorem bounded2_4 (field133 : MvPolynomialLeImp) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (field133 σ σ g g' P P).1 h hP

theorem bounded2_one_mvPolynomial (field133 : MvPolynomialLeImp) {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (field133 σ σ 0 0 0 0).2.2.1 i

theorem bounded2_sub_mvPolynomial (field133 : MvPolynomialLeImp) {σ : Type} (i j : σ) : Bounded2 2
    (X i - X j : MvPolynomial σ ℤ) := by
  rw [sub_eq_add_neg]
  exact (field133 σ σ 1 1 (X i) (-X j)).2.2.2.2.2.1 (bounded2_one_mvPolynomial field133 i)
      ((field133 σ σ 1 1 (X j) 0).2.2.2.2.1 (bounded2_one_mvPolynomial field133 j))

theorem bounded2_one_add_mvPolynomial (field133 : MvPolynomialLeImp) {σ : Type} (i : σ) : Bounded2 2
    (C 1 + X i : MvPolynomial σ ℤ) :=
  (field133 σ σ 1 1 (C 1) (X i)).2.2.2.2.2.1 ((field133 σ σ 1 1 0 0).2.2.2.1 1 (by norm_num))
      (bounded2_one_mvPolynomial field133 i)

theorem aux12 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) : G (g + 2) ≤ G' g ∧ G (g + 2) * G
    (g + 2) ≤ G' g := by
  have h1 : g + 2 ≤ G^[1] g := by simpa using h.1.add_le8 g
  have h2 : G (g + 2) ≤ G^[2] g := h.1.le119 h1
  exact ⟨h.le h2 (by norm_num), h.le (h.1.le_add14 h2 h2) (by norm_num)⟩

theorem factorial_pow_dvd_mul (B : ℕ) : ∀ k : ℕ, B.factorial ^ k ∣ (k * B).factorial
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, add_one_mul]
    exact (mul_dvd_mul_right (factorial_pow_dvd_mul B k) _).trans
        (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem isIntegral9 {F : Type} [Field F] {d : ℕ} (z : Fin d → F)
    (hz : ∀ b, IsIntegral ℤ (z b)) (i : Fin d) :
    IsIntegral ℤ (NSCommRingFintype.fn273 z i) := by
  have h : (∏ a, (Polynomial.X - Polynomial.C (z a))) =
      (∏ a, (Polynomial.X - Polynomial.C (⟨z a, hz a⟩ : integralClosure ℤ F))).map
        (algebraMap (integralClosure ℤ F) F) := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] <;> rfl
  rw [NSCommRingFintype.fn273, h, Polynomial.coeff_map]
  exact (Polynomial.coeff _ _ : integralClosure ℤ F).2

end ExplicitBounds2.CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpFieldNumber

namespace ExplicitBounds2.CountingFieldsBounds2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2
namespace NSCommRingFintype
open Arithmetic2.V.NSExistsFiniteImp2.NSCommRingFintype
open _root_.NumberField MvPolynomial Arithmetic2.V.EffectiveForm
    ExplicitBounds2.CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpFieldNumber

theorem mvPolynomial17 : NSCommRingFintype.MvPolynomialImpFieldNumber := by
  intro field133 field161 radical struct2 strict G G' hG speed g d m F _ _ τ z R e v a x2 hinj hint
      x3 he fn94 x4
  generalize hβ : (fun b => Polynomial.aeval (z b) R) = β at fn94
  have h8 : β a = Polynomial.aeval (z a) R := by rw [← hβ]
  rw [← h8]
  obtain ⟨x5, x6⟩ := aux12 hG g
  have h9 : g + 2 + 2 ≤ G (g + 2) := hG.1.add_le8 _
  have hB0 : 0 < G (g + 2) := by omega
  obtain ⟨x7, x8, hw, -⟩ := field161 F
  apply NSFieldNumberField.NSIsIntegral.isIntegral4
  intro w
  obtain ⟨hn, h6, -, -⟩ := hw w
  obtain ⟨p, h10⟩ : ∃ p, x7 w = p := ⟨_, rfl⟩
  rw [h10] at h6
  have := Fact.mk p.2
  have h11 : ∀ k : ℕ, w (k : F) ≤ 1 := fun k => by
    simpa using NSFieldNumberField.NSIsIntegral.le_one10 (F := F) h6 (padicNorm.of_nat (p := (p
        : ℕ)) k)
  by_cases hA : (p : ℕ) ∣ m * (G' g).factorial
  ·
    have hw1 : IsNonarchimedean w.1 := fun x y => FinitePlace.add_le w x y
    have hT := (struct2 _ hB0).2 F w.1 hw1
    have h14 : ∀ t : ℚ, w.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ x8 w := h6
    have hΛ : ∀ f, Bounded2 (G (g + 2)) f →
        w.1 (fn164 (NSCommRingFintype.fn273 z) (NSCommRingFintype.fn12 z β) f) ≤ ((1 : ℚ) : ℝ) ^ x8 w * w.1
            (aeval (NSCommRingFintype.fn273 z) f) := by
      intro f hf
      rw [he, fn94]
      have h := x4 f (bounded2_4 field133 x5 hf) p p.2
      rw [if_pos (Or.inl hA)] at h
      exact eq_gt_eq_gt_le_pow_mul w.1 h14 e v f zero_le_one h
    have hs := speed (g + 2) d F w.1 _ _ z β (X a) 1 (by omega)
        (bounded2_4 field133 (by omega) (bounded2_one_mvPolynomial field133 a)) hT
      hinj (by positivity) hΛ (by rw [one_mul, aeval_X]; exact
                                    NSFieldNumberField.NSIsIntegral.one_le_one (hint a) w)
    rw [one_mul, eq222, Rat.cast_one, one_pow] at hs
    obtain ⟨c, hc⟩ := (factorial_pow_dvd_mul (G (g + 2)) (G (g + 2))).trans
        (Nat.factorial_dvd_factorial x6)
    have heq : ((G' g).factorial : F) * β a =
        (c : F) * (((G (g + 2)).factorial : F) ^ G (g + 2) * β a) := by
      rw [hc]
      push_cast
      ring
    rw [heq, map_mul]
    refine mul_le_one₀ (h11 c) (apply_nonneg w _) ?_
    rw [map_mul, map_pow]
    exact hs
  have h15 : ¬ (p : ℕ) ∣ m := fun h => hA (h.mul_right _)
  have h16 : ¬ (p : ℕ) ∣ (G' g).factorial := fun h => hA (h.mul_left m)
  have hwp : w ((p : ℕ) : F) < 1 := by
    have hp1 : (1 : ℚ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
    simpa using NSFieldNumberField.NSIsIntegral.lt_one2 (F := F) h6 hn.ne' (t := ((p : ℕ) : ℚ))
      (by rw [padicNorm.padicNorm_p_of_prime]; exact inv_lt_one_of_one_lt₀ hp1)
  have h17 : ∀ w' : FinitePlace F, w' ((p : ℕ) : F) < 1 → w'
      ((p : ℕ) * Polynomial.aeval (z a) R) < 1 := by
    intro w' hw'
    rw [← h8]
    obtain ⟨hn', h18, -, -⟩ := hw w'
    have hq' : x7 w' = p := by
      by_contra h19
      have := Fact.mk (x7 w').2
      have h1 := h18 ((p : ℕ) : ℚ)
      rw [padicNorm.padicNorm_of_prime_of_ne (fun h => h19 (Subtype.ext h))] at h1
      simp only [Rat.cast_natCast, Rat.cast_one, one_pow] at h1
      rw [h1] at hw'
      exact lt_irrefl _ hw'
    rw [hq'] at h18
    have h20 : x8 w' ≠ 0 := hn'.ne'
    have hv' : ∀ t : ℚ, w'.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ x8 w' := h18
    have hw1 : IsNonarchimedean w'.1 := fun x y => FinitePlace.add_le w' x y
    have h22 : ∀ k : ℕ, k ∣ (G' g).factorial → w'.1 (k : F) = 1 := by
      intro k hk
      have h := hv' (k : ℚ)
      rw [(padicNorm.nat_eq_one_iff k).2 (fun h => h16 (h.trans hk))] at h
      simpa using h
    have hunit : ∀ k : ℕ, 0 < k → k ≤ G' g → w'.1 (k : F) = 1 := fun k hk x9 =>
      h22 k (Nat.dvd_factorial hk x9)
    have s3 : NSCommRingFintype.Struct8 w'.1 (G (g + 2)) 1 := by
      have hT := (struct2 _ hB0).2 F w'.1 hw1
      rwa [h22 _ (Nat.factorial_dvd_factorial x5)] at hT
    set Λ : ℝ := (((p : ℕ) : ℚ) : ℝ) ^ x8 w' with h24
    have h25 : 0 < Λ := pow_pos (by exact_mod_cast p.2.pos) _
    have hΛ : ∀ f, Bounded2 (G (g + 2)) f →
        w'.1 (fn164 (NSCommRingFintype.fn273 z) (NSCommRingFintype.fn12 z β) f) ≤ Λ * w'.1 (aeval (NSCommRingFintype.fn273 z) f) := by
      intro f hf
      rw [he, fn94]
      have h := x4 f (bounded2_4 field133 x5 hf) p p.2
      refine eq_gt_eq_gt_le_pow_mul w'.1 hv' e v f (by positivity) (h.trans ?_)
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
      have hs := speed (g + 2) d F w'.1 1 Λ z β (X a₁ - X b₁) (z a₁ - z b₁)⁻¹ (by omega)
        (bounded2_4 field133 (by omega) (bounded2_sub_mvPolynomial field133 a₁ b₁)) s3 hinj h25.le hΛ
        (by rw [map_sub, aeval_X, aeval_X, inv_mul_cancel₀ hz, map_one])
      rw [one_pow, one_mul, sub_eq_sub5, map_mul, map_inv₀] at hs
      calc w'.1 (β a₁ - β b₁) ≤ w'.1 (z a₁ - z b₁) * Λ := (inv_mul_le_iff₀ (w'.1.pos hz)).1 hs
        _ = Λ * w'.1 (z a₁ - z b₁) := mul_comm _ _
    have he1 : ∀ i, padicNorm (p : ℕ) (e i) ≤ 1 := by
      intro i
      have hc : IsIntegral ℤ ((e i : ℚ) : F) := by
        have h := isIntegral9 z hint i
        rwa [he] at h
      have h := NSFieldNumberField.NSIsIntegral.one_le_one hc w'
      rw [h18] at h
      exact_mod_cast (pow_le_one_iff_of_nonneg (by exact_mod_cast padicNorm.nonneg _) h20).1 h
    have h26 : ∀ i, w'.1 (NSCommRingFintype.fn12 z β i) ≤ 1 := by
      intro i
      rw [fn94]
      show w'.1 ((v i : ℚ) : F) ≤ 1
      have h27 : padicNorm (p : ℕ) (v i) ≤ 1 := by
        by_cases h1 : padicNorm (p : ℕ) (e i) = 1
        · have h := x4 (X i) (bounded2_4 field133 (by omega) (bounded2_one_mvPolynomial field133 i)) p p.2
          rw [if_pos (Or.inr (by simpa using h1))] at h
          simpa [eq222, h1] using h
        · have hlt : padicNorm (p : ℕ) (e i) < 1 := lt_of_le_of_ne (he1 i) h1
          have h28 : padicNorm (p : ℕ) (1 + e i) = 1 := by
            rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact (ne_of_lt hlt).symm),
                padicNorm.one]
            exact max_eq_left hlt.le
          have h := x4 (C 1 + X i)
              (bounded2_4 field133 (by omega) (bounded2_one_add_mvPolynomial field133 i)) p p.2
          have h29 : aeval e (C 1 + X i : MvPolynomial (Fin d) ℤ) = 1 + e i := by simp
          rw [h29, if_pos (Or.inr h28), h28, one_add_eq] at h
          simpa using h
      rw [hv']
      exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast h27)
    have h30 : 1 < Λ := one_lt_pow₀ (by exact_mod_cast p.2.one_lt) h20
    have hlt := strict F w'.1 d Λ z β hw1 h30 (fun k hk x10 => hunit k hk (by omega))
      (fun b => NSFieldNumberField.NSIsIntegral.one_le_one (hint b) w') h26 hdiff a
    have h33 : w' ((p : ℕ) : F) = Λ⁻¹ := by
      have h := h18 ((p : ℕ) : ℚ)
      rw [padicNorm.padicNorm_p_of_prime] at h
      rw [h24]
      simpa using h
    rw [map_mul, h33]
    exact (inv_mul_lt_iff₀ h25).2 (by rw [mul_one]; exact hlt)
  have hle := radical F τ m p (z a) R x3 p.2 h15 h17 w hwp
  rw [← h8] at hle
  rw [map_mul]
  exact (mul_le_of_le_one_left (apply_nonneg w _) (h11 _)).trans hle

end ExplicitBounds2.CountingFieldsBounds2.NSCommRingFintype
