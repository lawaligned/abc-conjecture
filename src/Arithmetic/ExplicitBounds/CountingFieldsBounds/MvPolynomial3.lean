import Arithmetic.ExplicitBounds.CountingFieldsBounds.FintypeDecidableImpFintypeFin
import Arithmetic.ExplicitBounds.CountingFieldsBounds.RenameEqComp
import Arithmetic.ExplicitBounds.NSAlgOfSize.NatDegreeOptionEquivLeft

noncomputable section
namespace ExplicitBounds2.CountingFieldsBounds2.TowerConstants2.MvPolynomialImpFintypeImp
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2 MvPolynomial Height Arithmetic2.V.EffectiveForm
open Fintype (card)

def elimDefAbsNone {ι : Type} (u : ℚ) (y : ι → ℚ) : Option ι → ℚ := fun o => o.elim u y

def absNoneEq {ι Φ : Type} (ξ : Φ → MvPolynomial ι ℤ) : Option (Φ ⊕ Φ ⊕ Φ) →
    MvPolynomial (Option ι) ℤ
  | none => X none
  | some (Sum.inl i) => rename some (ξ i)
  | some (Sum.inr (Sum.inl i)) => rename some (ξ i) + X none
  | some (Sum.inr (Sum.inr i)) => rename some (ξ i) + C 1

def divAevalDef {ι : Type} [Fintype ι] {s : ℕ} (y : ι → ℚ) (v : Fin s → ι → ℚ)
    (P : MvPolynomial ι ℤ) :
    Fin s → ℚ := fun a => fn164 y (v a) P / aeval y P

def minToNatMul (K : ℕ) (t : ℚ) : Fin (2 * K + 1) :=
  ⟨min (Int.toNat (⌊(2 : ℚ) * t⌋ + K)) (2 * K),
      lt_of_le_of_lt (min_le_right _ _) (Nat.lt_succ_self _)⟩

theorem add_eq_add11 {σ : Type} [Fintype σ] (e v : σ → ℚ) (p q : MvPolynomial σ ℤ) :
    fn164 e v (p + q) = fn164 e v p + fn164 e v q := by
  simp [fn164, mul_add, Finset.sum_add_distrib]

theorem sub_eq_sub6 {σ : Type} [Fintype σ] (e v w : σ → ℚ) (f : MvPolynomial σ ℤ) :
    fn164 e (v - w) f = fn164 e v f - fn164 e w f := by
  simp [fn164, sub_mul, Finset.sum_sub_distrib]

theorem eq_zero67 {σ : Type} [Fintype σ] (e v : σ → ℚ) (c : ℤ) : fn164 e v (C c) = 0 := by
  simp [fn164]

theorem eq209 {σ : Type} [Fintype σ] (e v : σ → ℚ) (j : σ) : fn164 e v (X j) = v j := by
  unfold fn164
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [pderiv_X_of_ne (Ne.symm hi)]; simp) (by simp)]
  simp [pderiv_X_self]

theorem divAeval_eq_sum_smul {ι : Type} [Fintype ι] {s : ℕ} (y : ι → ℚ) (v : Fin s → ι → ℚ)
    (z : Fin s → ℚ)
    (P : MvPolynomial ι ℤ) : z ⬝ᵥ divAevalDef y v P = fn164 y (∑ a, z a • v a) P / aeval y P := by
  rw [CountingFieldsBounds2.NSAux27.sum_eq_sum6, Finset.sum_div]
  simp only [dotProduct, divAevalDef, mul_div_assoc]

variable {ι Φ : Type} [Fintype ι]

omit [Fintype ι] in
theorem aeval_elimDef_rename_some (u : ℚ) (y : ι → ℚ) (f : MvPolynomial ι ℤ) :
    aeval (elimDefAbsNone u y) (rename some f) = aeval y f := by
  rw [aeval_rename]; rfl

theorem elimDef_rename_some_eq (u : ℚ) (y : ι → ℚ) (w : Option ι → ℚ) (f : MvPolynomial ι ℤ) :
    fn164 (elimDefAbsNone u y) w (rename some f) = fn164 y (w ∘ some) f :=
  CountingFieldsBounds2.NSAux27.rename_eq_comp (Option.some_injective ι) _ _ _

omit [Fintype ι] in
theorem aeval_elimDef_absNone_none (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) :
    aeval (elimDefAbsNone u y) (absNoneEq ξ none) = u := by
  simp [absNoneEq, elimDefAbsNone]

omit [Fintype ι] in
theorem aeval_elimDef_absNone_some_inl_eq_aeval (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (elimDefAbsNone u y) (absNoneEq ξ (some (Sum.inl i))) = aeval y (ξ i) :=
  aeval_elimDef_rename_some u y (ξ i)

omit [Fintype ι] in
theorem aeval_elimDef_absNone_some (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (elimDefAbsNone u y) (absNoneEq ξ (some (Sum.inr (Sum.inl i)))) = aeval y (ξ i) + u := by
  show aeval (elimDefAbsNone u y) (rename some (ξ i) + X none) = _
  rw [map_add, aeval_elimDef_rename_some, aeval_X]; rfl

omit [Fintype ι] in
theorem aeval_elimDef_absNone_some_inr_eq_aeval (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (elimDefAbsNone u y) (absNoneEq ξ (some (Sum.inr (Sum.inr i)))) = aeval y (ξ i) + 1 := by
  show aeval (elimDefAbsNone u y) (rename some (ξ i) + C 1) = _
  rw [map_add, aeval_elimDef_rename_some, aeval_C, map_one]

theorem elimDef_absNone_none_eq (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (w : Option ι → ℚ) :
    fn164 (elimDefAbsNone u y) w (absNoneEq ξ none) = w none :=
  eq209 _ _ _

theorem elimDef_absNone_some_inl (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (w : Option ι → ℚ)
    (i : Φ) :
    fn164 (elimDefAbsNone u y) w (absNoneEq ξ (some (Sum.inl i))) = fn164 y (w ∘ some) (ξ i) :=
  elimDef_rename_some_eq u y w (ξ i)

theorem elimDef_absNone_some_inr (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)
    (w : Option ι → ℚ) (i : Φ) :
    fn164 (elimDefAbsNone u y) w (absNoneEq ξ (some (Sum.inr (Sum.inl i)))) =
        fn164 y (w ∘ some) (ξ i) + w none := by
  show fn164 (elimDefAbsNone u y) w (rename some (ξ i) + X none) = _
  rw [add_eq_add11, elimDef_rename_some_eq, eq209]

theorem elimDef_absNone_some_inr_eq_comp_some (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)
    (w : Option ι → ℚ) (i : Φ) :
    fn164 (elimDefAbsNone u y) w (absNoneEq ξ (some (Sum.inr (Sum.inr i)))) =
        fn164 y (w ∘ some) (ξ i) := by
  show fn164 (elimDefAbsNone u y) w (rename some (ξ i) + C 1) = _
  rw [add_eq_add11, elimDef_rename_some_eq, eq_zero67, add_zero]

theorem logHeight₁_pow_eq_mul (n : ℕ) : logHeight₁ ((2 : ℚ) ^ n) = n * Real.log 2 := by
  rw [logHeight₁_pow]
  congr 1
  simpa using Rat.logHeight₁_natCast 2

theorem eq_zero8 {x : ℚ} (h : ∀ q : ℕ, q.Prime → padicNorm q x ≤ 1)
    (hx : |x| < 1) :
    x = 0 := by
  have hden : x.den = 1 := by
    by_contra hd
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
    haveI := Fact.mk hp
    have hnum : ¬ (p : ℤ) ∣ x.num := by
      intro hn
      have h2 := Nat.dvd_gcd (Int.natCast_dvd.1 hn) hpd
      rw [x.reduced.gcd_eq_one] at h2
      exact hp.not_dvd_one h2
    have hn1 : padicNorm p (x.num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).2 hnum
    have h6 : padicNorm p (x.den : ℚ) < 1 := (padicNorm.nat_lt_one_iff _).2 hpd
    have h8 : 0 < padicNorm p (x.den : ℚ) := by
      rcases (padicNorm.nonneg (p := p) (x.den : ℚ)).lt_or_eq with h' | h'
      · exact h'
      · exact absurd (padicNorm.zero_of_padicNorm_eq_zero h'.symm) (by exact_mod_cast x.den_nz)
    have h3 := h p hp
    rw [← Rat.num_div_den x, padicNorm.div, hn1, div_le_one h8] at h3
    linarith
  obtain ⟨z, rfl⟩ : ∃ z : ℤ, x = z := ⟨x.num, (Rat.coe_int_num_of_den_eq_one hden).symm⟩
  have h3 : |z| < 1 := by exact_mod_cast hx
  have h4 : z = 0 := by rw [abs_lt] at h3; omega
  simp [h4]

theorem mul_le_one {M n q : ℕ} (hq : q.Prime) {x z : ℚ} (hz : z = 2 ^ n)
    (h : padicNorm q x ≤ ((if q ∣ M ∨ padicNorm q z = 1 then 1 else q : ℕ) : ℚ)) :
        padicNorm q (2 * x) ≤ 1 := by
  haveI := Fact.mk hq
  subst hz
  rw [padicNorm.mul]
  by_cases h2 : q = 2
  · subst h2
    have h6 : padicNorm 2 (2 : ℚ) = 2⁻¹ := by
      have := padicNorm.padicNorm_p_of_prime (p := 2)
      exact_mod_cast this
    have hle : padicNorm 2 x ≤ 2 := h.trans (by split_ifs <;> norm_num)
    rw [h6]
    linarith
  · have hnd : ¬ q ∣ 2 ^ n := fun hd => h2
        ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow hd))
    have hu : padicNorm q ((2 : ℚ) ^ n) = 1 := by
      have := (padicNorm.nat_eq_one_iff (p := q) (2 ^ n)).2 hnd
      exact_mod_cast this
    have h2' : padicNorm q (2 : ℚ) = 1 := by
      have := (padicNorm.nat_eq_one_iff (p := q) 2).2
        (fun hd => h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 hd))
      exact_mod_cast this
    rw [if_pos (Or.inr hu), Nat.cast_one] at h
    rw [h2', one_mul]
    exact h

end MvPolynomialImpFintypeImp

open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2 MvPolynomial Height Arithmetic2.V.EffectiveForm
open Fintype (card)

open MvPolynomialImpFintypeImp in
theorem mvPolynomial_prj : MvPolynomialImpFintypeImp := by
  intro _ x2 x3 A m k M ρ C ι Φ _ _ y ξ t J of_exists10 hA hk hM hξ hy tendstoAtTop h6 x4
  classical
  have hJ1 : (1 : ℝ) ≤ J := le_trans (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by omega))) tendstoAtTop
  set n : ℕ := ⌈J⌉₊ with hn
  have h8 : J ≤ n := Nat.le_ceil J
  have hn1 : (n : ℝ) < J + 1 := Nat.ceil_lt_add_one (by linarith)
  have x5 := Real.log_two_gt_d9
  have h9 := Real.log_two_lt_d9
  have h10 : Real.exp (J / 2) < (2 : ℝ) ^ n := by
    have h2 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2, Real.exp_lt_exp]
    nlinarith [mul_le_mul_of_nonneg_right h8 (le_of_lt (lt_trans (by norm_num) x5))]
  have h11 : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  have h14 : 2 ^ A ≤ 2 ^ (3 * A + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hAn : 2 ^ A + 1 ≤ 2 ^ (3 * A + 2) := by
    calc 2 ^ A + 1 ≤ 2 ^ A + 2 ^ A := Nat.add_le_add_left h11 _
      _ = 2 ^ (A + 1) := by ring
      _ ≤ 2 ^ (3 * A + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcard : card (Option ι) + card (Option (Φ ⊕ Φ ⊕ Φ)) ≤ 3 * A + 2 := by
    simp only [Fintype.card_option, Fintype.card_sum]; omega
  have hsym : ∀ o, Bounded2 (2 ^ (3 * A + 2)) (absNoneEq ξ o) := by
    have hX : Bounded2 (2 ^ A) (X none : MvPolynomial (Option ι) ℤ) :=
      NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 h11 (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial _)
    have hC : Bounded2 (2 ^ A) (MvPolynomial.C 1 : MvPolynomial (Option ι) ℤ) :=
      NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mvPolynomial2 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
    rintro (_ | i | i | i)
    · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 Nat.one_le_two_pow
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial _)
    · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 h14
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_rename2 (hξ i) _)
    · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 hAn
          (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_one_add2 (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_rename2
              (hξ i) _) hX)
    · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 hAn
          (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_one_add2 (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_rename2
              (hξ i) _) hC)
  have h15 : (4 : ℝ) ≤ 2 ^ (3 * A + 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (3 * A + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h16 : (2 : ℝ) ^ A ≤ 2 ^ (3 * A + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h17 : ∀ l, logHeight₁ (elimDefAbsNone (2 ^ n) y l) ≤ 2 ^ (3 * A + 2) * J := by
    rintro (_ | l)
    · show logHeight₁ ((2 : ℚ) ^ n) ≤ _
      rw [logHeight₁_pow_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left h9.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
        mul_le_mul_of_nonneg_right h15 (by linarith : (0 : ℝ) ≤ J)]
    · exact (hy l).trans (mul_le_mul_of_nonneg_right h16 (by linarith))
  rcases x3 (3 * A + 2) m k (Option ι) (Option (Φ ⊕ Φ ⊕ Φ)) (elimDefAbsNone (2 ^ n) y)
      (absNoneEq ξ)
      (t.trans Function.Embedding.some) J hcard hk hsym h17 tendstoAtTop with h18 | ⟨s, v, h19, hli, hfr⟩
  · exact Or.inl h18
  right
  have hsA : s ≤ A + 1 := by
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_option] at this
    omega
  have h20 : (0 : ℝ) < (ρ : ℝ) ^ k := lt_of_le_of_lt (by positivity) x4
  have h22 : 1 ≤ ρ := by
    rcases Nat.eq_zero_or_pos ρ with h0 | h0
    · rw [h0, Nat.cast_zero, zero_pow hk.ne'] at h20
      exact absurd h20 (lt_irrefl 0)
    · exact h0
  set R : ℕ := (A + 1) * ρ with hR
  have h24 : (4 * (R : ℚ)) < 2 ^ n := by
    have h : 4 * (R : ℝ) < (2 : ℝ) ^ n := by
      have : (R : ℝ) = (A + 1) * ρ := by rw [hR]; push_cast; ring
      rw [this]
      linarith [h6, h10]
    exact_mod_cast h
  set N : ℕ := 2 * (2 * R) + 1 with hN
  let f3 : (Fin s → ℚ) → Fin (C * N) := fun x =>
    finProdFinEquiv (of_exists10 (fun l => (∑ a, x a • v a) (some l)),
      minToNatMul (2 * R) (x ⬝ᵥ divAevalDef (elimDefAbsNone (2 ^ n) y) v (absNoneEq ξ none)))
  have h25 : ((C * N : ℕ) : ℝ) * M * Real.exp (2 * J) < (ρ : ℝ) ^ s := by
    have h26 : (ρ : ℝ) ^ k ≤ (ρ : ℝ) ^ s := pow_le_pow_right₀ (by exact_mod_cast h22) h19
    have : ((C * N : ℕ) : ℝ) = C * (4 * ((A + 1) * ρ) + 1) := by rw [hN, hR]; push_cast; ring
    rw [this]
    linarith
  obtain ⟨x, x', h27, hcol, x6, x7⟩ :=
      x2 s {o // aeval (elimDefAbsNone (2 ^ n) y) (absNoneEq ξ o) ≠ 0}
      (fun o => aeval (elimDefAbsNone (2 ^ n) y) (absNoneEq ξ o.1))
      (fun o => divAevalDef (elimDefAbsNone (2 ^ n) y) v (absNoneEq ξ o.1)) (2 * J) M ρ
      (C * N) f3 (fun o => o.2) hM hfr h25
  set X₁ : Option ι → ℚ := ∑ a, x a • v a with hX₁
  set X₂ : Option ι → ℚ := ∑ a, x' a • v a with hX₂
  set W : Option ι → ℚ := ∑ a, (x - x') a • v a with hW
  have h28 : W = X₁ - X₂ := by
    simp only [hW, hX₁, hX₂, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have h29 : W ≠ 0 := by
    intro h0
    have := Fintype.linearIndependent_iff.1 hli (x - x') h0
    exact h27 (sub_eq_zero.1 (funext fun a => by simpa using this a))
  have h30 : of_exists10 (fun l => X₁ (some l)) = of_exists10 (fun l => X₂ (some l)) ∧
      minToNatMul (2 * R) (x ⬝ᵥ divAevalDef (elimDefAbsNone (2 ^ n) y) v (absNoneEq ξ none)) =
        minToNatMul (2 * R) (x' ⬝ᵥ divAevalDef (elimDefAbsNone (2 ^ n) y) v (absNoneEq ξ none)) :=
    Prod.mk.inj (finProdFinEquiv.injective hcol)
  have h33 : ∀ P, (x - x') ⬝ᵥ divAevalDef (elimDefAbsNone (2 ^ n) y) v P =
      fn164 (elimDefAbsNone (2 ^ n) y) W P / aeval (elimDefAbsNone (2 ^ n) y) P :=
    fun P => divAeval_eq_sum_smul _ _ (x - x') P
  have h34 : (s : ℚ) * ρ ≤ (R : ℚ) := by
    rw [hR]; push_cast; gcongr; exact_mod_cast hsA
  have hbd' : ∀ o, aeval (elimDefAbsNone (2 ^ n) y) (absNoneEq ξ o) ≠ 0 →
      |x ⬝ᵥ divAevalDef (elimDefAbsNone (2 ^ n) y) v (absNoneEq ξ o)| ≤ R ∧
      |x' ⬝ᵥ divAevalDef (elimDefAbsNone (2 ^ n) y) v (absNoneEq ξ o)| ≤ R := by
    intro o ho
    have h := x6 ⟨o, ho⟩
    exact ⟨h.1.trans h34, h.2.trans h34⟩
  have h35 : ∀ o, aeval (elimDefAbsNone (2 ^ n) y) (absNoneEq ξ o) ≠ 0 →
      |fn164 (elimDefAbsNone (2 ^ n) y) X₁ (absNoneEq ξ o)| ≤
          R * |aeval (elimDefAbsNone (2 ^ n) y) (absNoneEq ξ o)| ∧
      |fn164 (elimDefAbsNone (2 ^ n) y) X₂ (absNoneEq ξ o)| ≤
          R * |aeval (elimDefAbsNone (2 ^ n) y) (absNoneEq ξ o)| := by
    intro o ho
    have h := hbd' o ho
    rw [divAeval_eq_sum_smul, divAeval_eq_sum_smul, abs_div, abs_div,
      div_le_iff₀ (abs_pos.2 ho), div_le_iff₀ (abs_pos.2 ho)] at h
    exact h
  have h36 : ∀ o, aeval (elimDefAbsNone (2 ^ n) y) (absNoneEq ξ o) ≠ 0 → ∀ q : ℕ, q.Prime →
      padicNorm q ((x - x') ⬝ᵥ divAevalDef (elimDefAbsNone (2 ^ n) y) v (absNoneEq ξ o)) ≤
        ((if q ∣ M ∨ padicNorm q (aeval (elimDefAbsNone (2 ^ n) y) (absNoneEq ξ o)) =
            1 then 1 else q : ℕ) : ℚ) :=
    fun o ho q hq => x7 ⟨o, ho⟩ q hq
  have h37 : ∀ o, aeval (elimDefAbsNone (2 ^ n) y) (absNoneEq ξ o) = 2 ^ n →
      |2 * ((x - x') ⬝ᵥ divAevalDef (elimDefAbsNone (2 ^ n) y) v (absNoneEq ξ o))| < 1 →
      (x - x') ⬝ᵥ divAevalDef (elimDefAbsNone (2 ^ n) y) v (absNoneEq ξ o) = 0 := by
    intro o fn94 x8
    have ho : aeval (elimDefAbsNone (2 ^ n) y) (absNoneEq ξ o) ≠ 0 := by rw [fn94]; positivity
    have := eq_zero8 (fun q hq =>
        mul_le_one hq fn94 (h36 o ho q hq)) x8
    linarith
  have h38 : W none = 0 := by
    have h39 : aeval (elimDefAbsNone (2 ^ n) y) (absNoneEq ξ none) ≠ 0 := by
      rw [aeval_elimDef_absNone_none]; positivity
    have hb := hbd' none h39
    have x9 := CountingFieldsBounds2.NSAux27.aux73 (c := 2) (B := (R : ℚ))
      (K := 2 * R) (by norm_num) (le_of_eq (by push_cast; ring)) hb.1 hb.2
      (congrArg Fin.val h30.2)
    have h0 := h37 none (aeval_elimDef_absNone_none _ y ξ) (by
      rw [sub_dotProduct, abs_mul, abs_two]
      linarith)
    rw [h33, elimDef_absNone_none_eq, aeval_elimDef_absNone_none] at h0
    exact (div_eq_zero_iff.1 h0).resolve_right (by positivity)
  have h40 : W ∘ some = X₁ ∘ some - X₂ ∘ some := by rw [h28]; rfl
  have hD : ∀ i, aeval y (ξ i) = 0 → fn164 y (W ∘ some) (ξ i) = 0 := by
    intro i h0
    have hv1 : aeval (elimDefAbsNone (2 ^ n) y)
        (absNoneEq ξ (some (Sum.inr (Sum.inr i)))) = 1 := by
      rw [aeval_elimDef_absNone_some_inr_eq_aeval, h0, zero_add]
    have hb := h35 _ (by rw [hv1]; exact one_ne_zero)
    rw [hv1, elimDef_absNone_some_inr_eq_comp_some, elimDef_absNone_some_inr_eq_comp_some, abs_one, mul_one] at hb
    have h41 : |fn164 y (W ∘ some) (ξ i)| ≤ 2 * R := by
      rw [h40, sub_eq_sub6]
      have h1 := abs_le.1 hb.1
      have h2 := abs_le.1 hb.2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hvu : aeval (elimDefAbsNone (2 ^ n) y) (absNoneEq ξ (some (Sum.inr (Sum.inl i)))) =
        2 ^ n := by
      rw [aeval_elimDef_absNone_some, h0, zero_add]
    have hz := h37 _ hvu (by
      rw [h33, hvu, elimDef_absNone_some_inr, h38, add_zero, abs_mul, abs_two, abs_div,
        abs_of_pos (by positivity : (0 : ℚ) < 2 ^ n)]
      rw [show 2 * (|fn164 y (W ∘ some) (ξ i)| / 2 ^ n) =
          2 * |fn164 y (W ∘ some) (ξ i)| / 2 ^ n by ring,
        div_lt_one (by positivity)]
      linarith)
    rw [h33, hvu, elimDef_absNone_some_inr, h38, add_zero] at hz
    exact (div_eq_zero_iff.1 hz).resolve_right (by positivity)
  have hsome : (fun l => X₁ (some l)) - (fun l => X₂ (some l)) = W ∘ some := by rw [h28]; rfl
  refine ⟨fun l => X₁ (some l), fun l => X₂ (some l), ?_, h30.1, fun i => ⟨?_, fun hi => ?_⟩⟩
  · intro h
    apply h29
    funext o
    rcases o with _ | l
    · exact h38
    · have hl := congrFun h l
      show W (some l) = 0
      rw [h28, Pi.sub_apply]
      exact sub_eq_zero.2 hl
  · intro q hq
    rw [hsome]
    by_cases h0 : aeval y (ξ i) = 0
    · rw [hD i h0, h0]
      simp
    · haveI := Fact.mk hq
      have fn94 := aeval_elimDef_absNone_some_inl_eq_aeval (2 ^ n) y ξ i
      have h := h36 (some (Sum.inl i)) (by rw [fn94]; exact h0) q hq
      rw [h33, fn94, elimDef_absNone_some_inl] at h
      rw [show fn164 y (W ∘ some) (ξ i) =
          aeval y (ξ i) * (fn164 y (W ∘ some) (ξ i) / aeval y (ξ i)) by
        field_simp, padicNorm.mul]
      exact mul_le_mul_of_nonneg_left h (padicNorm.nonneg _)
  · have fn94 := aeval_elimDef_absNone_some_inl_eq_aeval (2 ^ n) y ξ i
    have hb := h35 (some (Sum.inl i)) (by rw [fn94]; exact hi)
    rw [fn94, elimDef_absNone_some_inl, elimDef_absNone_some_inl] at hb
    exact hb

end ExplicitBounds2.CountingFieldsBounds2.TowerConstants2

end
