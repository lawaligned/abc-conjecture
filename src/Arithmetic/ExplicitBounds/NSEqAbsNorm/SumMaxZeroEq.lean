import Arithmetic.ExplicitBounds.NSEqAbsNorm.ComapMapRingEquivToRingEquiv

section

noncomputable section
namespace ExplicitBounds2.NS393.NSEqAbsNorm
open NumberField IsDedekindDomain NSAbsExistsLies

namespace NSAddEqAdd4

section Sec71
variable {L : Type} [Field L] [NumberField L]

def fn20 (S : Finset Nat.Primes) (f : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ) (f' : (L ≃ₐ[ℚ] L) → ℝ) : ℝ :=
  ∑ q ∈ S, ∑ h, f q h * Real.log (q : ℕ) + ∑ h, f' h

theorem add_eq_add4 (S : Finset Nat.Primes) (f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' g' : (L ≃ₐ[ℚ] L) → ℝ) :
    fn20 S (f + g) (f' + g') = fn20 S f f' + fn20 S g g' := by
  simp only [fn20, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem sub_eq_sub2 (S : Finset Nat.Primes) (f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' g' : (L ≃ₐ[ℚ] L) → ℝ) :
    fn20 S (f - g) (f' - g') = fn20 S f f' - fn20 S g g' := by
  simp only [fn20, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

theorem sum_mem_sum_mem_eq_sum_mem (S : Finset Nat.Primes) {ι : Type} (t : Finset ι)
    (f : ι → Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' : ι → (L ≃ₐ[ℚ] L) → ℝ) : fn20 S (∑ a ∈ t, f a) (∑ a ∈ t, f' a) = ∑ a ∈ t,
        fn20 S (f a) (f' a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [fn20]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
                          add_eq_add4, ih]

theorem le78 (S : Finset Nat.Primes) {f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ}
    {f' g' : (L ≃ₐ[ℚ] L) → ℝ}
    (hf : ∀ q ∈ S, ∀ h, f q h ≤ g q h) (hf' : ∀ h, f' h ≤ g' h) : fn20 S f f' ≤ fn20 S g g' :=
  add_le_add (Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun h _ =>
    mul_le_mul_of_nonneg_right (hf q hq h) (Real.log_natCast_nonneg _))
        (Finset.sum_le_sum fun h _ => hf' h)

def divDefDefMaxZero (w : Nat.Primes → NSEq.heightOneSpectrumSectionVariable L) (y : L) : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
  fun q h => NSEq.divDefValuationLe (w q) q (h y)

def maxZeroDef (w : Nat.Primes → NSEq.heightOneSpectrumSectionVariable L) (y : L) : Nat.Primes → (L ≃ₐ[ℚ] L) →
    ℝ :=
  fun q h => max (NSEq.divDefValuationLe (w q) q (h y)) 0

def subLogNorm (τ : L →+* ℂ) (y : L) : (L ≃ₐ[ℚ] L) → ℝ := fun h => -Real.log ‖τ (h y)‖

def maxSubLog (τ : L →+* ℂ) (y : L) : (L ≃ₐ[ℚ] L) → ℝ := fun h => max (-Real.log ‖τ (h y)‖) 0

theorem sumPrimes_mul_card_algEquiv (w : Nat.Primes → NSEq.heightOneSpectrumSectionVariable L) (τ : L →+* ℂ) (φ : ℝ → ℝ) (y : L)
    (S : Finset Nat.Primes)
    (hS : ∀ q ∉ S, ∀ h : L ≃ₐ[ℚ] L, φ (NSEq.divDefValuationLe (w q) q (h y)) = 0) :
    NSEq.sumPrimesSum w τ φ y * Nat.card (L ≃ₐ[ℚ] L) =
      fn20 S (fun q h => φ (NSEq.divDefValuationLe (w q) q (h y)))
          (fun h => φ (-Real.log ‖τ (h y)‖)) := by
  have hG : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) ≠ 0 := by
    have : 0 < Nat.card (L ≃ₐ[ℚ] L) := Nat.card_pos
    positivity
  unfold NSEq.sumPrimesSum fn20
  rw [div_mul_cancel₀ _ hG]
  simp only [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun q hq => ?_]
  by_contra h6
  exact hq (by simp [hS q h6])

end Sec71

section Local
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] {d s : ℕ}

def sumMaxZeroDivDef (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (eq53 : Fin d → Fin s → L) (A : Fin s → Fin d)
    (W : NSEq.heightOneSpectrumSectionVariable L) (q : ℕ)
    (P : Fin d → NSEq.heightOneSpectrumSectionVariable F) : ℝ :=
  ∑ a, (NSEq.maxZeroAdd (NSEq.divDefValuationLe W q) (σ (A a) x₀) - valuationEqOneAndValuation W (σ (A a) x₀)
      (NSEq.subLogValuation (P (A a)) (q : F)).toNat) -
    (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + NSEq.divDefValuationLe W q (d.factorial :
        L)) + 1 else 0) -
    NSEq.divDefValuationLe W q (Matrix.of fun a => eq53 (A a)).det

theorem sum_max_divDef_zero (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (eq53 : Fin d → Fin s → L) (A : Fin s → Fin d)
    {w : NSEq.heightOneSpectrumSectionVariable L}
    {q : ℕ} (hw : NSEq.LiesOver2 w q) (h : L ≃ₐ[ℚ] L) (P : Fin d → NSEq.heightOneSpectrumSectionVariable F) :
    ∑ a, (max (NSEq.divDefValuationLe w q (h (σ (A a) x₀))) 0 + NSEq.divDefValuationLe w q (h
        (1 - σ (A a) x₀))) -
        ∑ a, valuationEqOneAndValuation (comapMapRingEquivToRingEquiv h w) (σ (A a) x₀) (NSEq.subLogValuation (P (A a)) (q : F)).toNat -
        (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + NSEq.divDefValuationLe w q
            (d.factorial : L)) + 1 else 0) -
        NSEq.divDefValuationLe w q (h (Matrix.of fun a => eq53 (A a)).det) ≤
      sumMaxZeroDivDef σ x₀ eq53 A (comapMapRingEquivToRingEquiv h w) q P := by
  have h8 : ∀ y : L, max (NSEq.divDefValuationLe w q (h y)) 0 + NSEq.divDefValuationLe w q (h
      (1 - y)) ≤
      NSEq.maxZeroAdd (NSEq.divDefValuationLe (comapMapRingEquivToRingEquiv h w) q) y := by
    intro y
    have := max_divDef_zero_add (liesOver2_comapMap h hw) y
    rwa [divDef_comapMap_eq_divDef, divDef_comapMap_eq_divDef] at this
  have hsum : ∑ a, (max (NSEq.divDefValuationLe w q (h (σ (A a) x₀))) 0 +
      NSEq.divDefValuationLe w q (h (1 - σ (A a) x₀))) -
      ∑ a, valuationEqOneAndValuation (comapMapRingEquivToRingEquiv h w) (σ (A a) x₀) (NSEq.subLogValuation (P (A a)) (q : F)).toNat ≤
      ∑ a, (NSEq.maxZeroAdd (NSEq.divDefValuationLe (comapMapRingEquivToRingEquiv h w) q) (σ (A a) x₀) -
        valuationEqOneAndValuation (comapMapRingEquivToRingEquiv h w) (σ (A a) x₀) (NSEq.subLogValuation (P (A a)) (q : F)).toNat) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun a _ => by linarith [h8 (σ (A a) x₀)]
  unfold sumMaxZeroDivDef
  simp only [divDef_comapMap_eq_divDef, map_natCast]
  linarith

def sumMaxZeroEq (x : Fin d → L) (eq53 : Fin d → Fin s → L) (A : Fin s → Fin d) (φ : L →+* ℂ) : ℝ :=
  ∑ a, NSEq.maxZeroAdd (fun y => -Real.log ‖φ y‖) (x (A a)) - s *
    (Real.log 2 - Real.log (d.factorial : ℝ)) + Real.log ‖φ (Matrix.of fun a => eq53 (A a)).det‖

theorem sum_max_sub_log (x : Fin d → L) (eq53 : Fin d → Fin s → L) (A : Fin s → Fin d) (τ : L →+* ℂ)
    (h : L ≃ₐ[ℚ] L) :
    ∑ a, (max (-Real.log ‖τ (h (x (A a)))‖) 0 + -Real.log ‖τ (h (1 - x (A a)))‖) -
        s * (2 * Real.log 2 - Real.log (d.factorial : ℝ)) - -Real.log ‖τ
            (h (Matrix.of fun a => eq53 (A a)).det)‖ ≤
      sumMaxZeroEq x eq53 A (τ.comp (h : L →+* L)) := by
  have h8 : ∀ a, max (-Real.log ‖τ (h (x (A a)))‖) 0 + -Real.log ‖τ
      (h (1 - x (A a)))‖ - Real.log 2 ≤ NSEq.maxZeroAdd
          (fun y => -Real.log ‖(τ.comp (h : L →+* L)) y‖)
          (x (A a)) :=
    fun a => max_sub_log_norm (τ.comp (h : L →+* L)) (x (A a))
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h8 a
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
  unfold sumMaxZeroEq
  have : ‖(τ.comp (h : L →+* L)) (Matrix.of fun a => eq53 (A a)).det‖ =
      ‖τ (h (Matrix.of fun a => eq53 (A a)).det)‖ := rfl
  rw [this]
  linarith

theorem valuationEq_subLog_toNat_eq (τ : F →ₐ[ℚ] L) {P : NSEq.heightOneSpectrumSectionVariable F} {W : NSEq.heightOneSpectrumSectionVariable L}
    (hP : ∀ y, P.valuation F y < 1 ↔ W.valuation L (τ y) < 1)
    {x₀ : F} (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) (q : ℕ) :
    valuationEqOneAndValuation W (τ x₀) (NSEq.subLogValuation P (q : F)).toNat =
      if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) =
          1 then 1 - 1 / (NSEq.subLogValuation P (q : F) : ℝ) else 1 := by
  have e1 := valuation_eq_one_iff_valuation_eq_one hP hx0
  have e2 : P.valuation F (x₀ - 1) = 1 ↔ W.valuation L (1 - τ x₀) = 1 := by
    rw [Valuation.map_sub_swap, ← map_one τ, ← map_sub]
    exact valuation_eq_one_iff_valuation_eq_one hP (sub_ne_zero.2 hx1.symm)
  have hcast : (((NSEq.subLogValuation P (q : F)).toNat : ℕ) : ℝ) = (NSEq.subLogValuation P (q : F)
      : ℝ) := by
    have h0 : ((NSEq.subLogValuation P (q : F)).toNat : ℤ) = NSEq.subLogValuation P (q : F) :=
      Int.toNat_of_nonneg (zero_le_le (valuation_le_one2 P q))
    exact_mod_cast h0
  unfold valuationEqOneAndValuation
  rw [hcast]
  by_cases hc : P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) = 1
  · have hc' : W.valuation L (τ x₀) = 1 ∧ W.valuation L (1 - τ x₀) = 1 := ⟨e1.1 hc.1, e2.1 hc.2⟩
    simp only [hc, hc', and_self, ↓reduceIte]
  · have hc' : ¬ (W.valuation L (τ x₀) = 1 ∧ W.valuation L (1 - τ x₀) = 1) :=
      fun h' => hc ⟨e1.2 h'.1, e2.2 h'.2⟩
    simp only [hc, hc', ↓reduceIte]

end Local

theorem sum_mem_le_mul (S : Finset Nat.Primes) (G s : ℕ) (o : Nat.Primes → ℝ) (ho : ∀ q, 0 ≤ o q) :
    ∑ q ∈ S, (if (q : ℕ) ≤ G then s * (Real.log 2 + o q) + 1 else 0) * Real.log (q : ℕ) ≤
      s * ∑ q ∈ S, o q * Real.log (q : ℕ) + (s + 1) * (G * (G + 1)) := by
  have h9 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have arg18 : ∀ q ∈ S, (if (q : ℕ) ≤ G then s * (Real.log 2 + o q) + 1 else 0) * Real.log (q : ℕ) ≤
      s * (o q * Real.log (q : ℕ)) + (s + 1) * (if (q : ℕ) ≤ G then (G : ℝ) else 0) := by
    intro q _
    have x2 := Real.log_natCast_nonneg (q : ℕ)
    have hsn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have h10 : 0 ≤ o q * Real.log (q : ℕ) := mul_nonneg (ho q) x2
    split_ifs with hq
    · have hlq : Real.log (q : ℕ) ≤ G := by
        have := Real.log_le_sub_one_of_pos (by exact_mod_cast q.2.pos : (0 : ℝ) < (q : ℕ))
        have : ((q : ℕ) : ℝ) ≤ G := by exact_mod_cast hq
        linarith
      have h1 : Real.log 2 * Real.log (q : ℕ) ≤ G := by nlinarith [Real.log_nonneg one_le_two]
      have h2 : (s : ℝ) * (Real.log 2 * Real.log (q : ℕ)) ≤ s * G :=
          mul_le_mul_of_nonneg_left h1 hsn
      have h3 : (s * (Real.log 2 + o q) + 1) * Real.log (q : ℕ) =
          s * (Real.log 2 * Real.log (q : ℕ)) + s * (o q * Real.log (q : ℕ)) + Real.log
              (q : ℕ) := by ring
      rw [h3]
      linarith
    · nlinarith
  have h11 : ∑ q ∈ S, (if (q : ℕ) ≤ G then (G : ℝ) else 0) ≤ G * (G + 1) := by
    rw [← Finset.sum_filter (p := fun q : Nat.Primes => (q : ℕ) ≤ G), Finset.sum_const,
        nsmul_eq_mul]
    have hc : (S.filter fun q : Nat.Primes => (q : ℕ) ≤ G).card ≤ G + 1 := by
      have := Finset.card_le_card_of_injOn (s := S.filter fun q : Nat.Primes => (q : ℕ) ≤ G)
        (t := Finset.range (G + 1)) (fun q : Nat.Primes => (q : ℕ))
        (fun q hq => by
          rw [Finset.mem_coe, Finset.mem_filter] at hq
          rw [Finset.mem_coe, Finset.mem_range]
          exact Nat.lt_succ_of_le hq.2)
        (fun a _ b _ hab => Subtype.ext hab)
      simpa using this
    have : ((S.filter fun q : Nat.Primes => (q : ℕ) ≤ G).card : ℝ) ≤ G + 1 := by exact_mod_cast hc
    nlinarith [(Nat.cast_nonneg G : (0 : ℝ) ≤ G)]
  calc _ ≤ ∑ q ∈ S, (s * (o q * Real.log (q : ℕ)) + (s + 1) *
        (if (q : ℕ) ≤ G then (G : ℝ) else 0)) :=
        Finset.sum_le_sum arg18
    _ = s * ∑ q ∈ S, o q * Real.log (q : ℕ) + (s + 1) * ∑ q ∈ S,
        (if (q : ℕ) ≤ G then (G : ℝ) else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) s]

end NSAddEqAdd4

open NSAddEqAdd4 in
theorem fieldNumber67 : NSEq.FieldNumberImpFieldNumberImpFieldNumber := by
  intro x3 hFI hIP x4 x5 h10 x6 x7 x8 L F _ _ _ _ _ d s σ x₀ ζ eq53 A hd hgen x9
  classical
  have h11 : 0 < d := hd ▸ Module.finrank_pos
  have h14 : d ≤ Nat.card (L ≃ₐ[ℚ] L) := hd ▸ finrank_le_card_algEquiv (σ ⟨0, h11⟩)
  have h15 : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast h11.trans_le h14
  have hcard : ((Finset.univ : Finset (L ≃ₐ[ℚ] L)).card : ℝ) = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  have hx0 : x₀ ≠ 0 := fun h => (hgen.ne ⟨0, h11⟩).1 (by simp [h])
  have hx1 : x₀ ≠ 1 := fun h => (hgen.ne ⟨0, h11⟩).2 (by simp [h])
  have hfac : ((d.factorial : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  have hsub : ∀ i, 1 - σ i x₀ ≠ 0 := fun i => sub_ne_zero.2 (hgen.ne i).2.symm
  choose w₀ hw₀ using fun q : Nat.Primes => aux113 (L := L) q.2
  obtain ⟨τ₀⟩ : Nonempty (L →+* ℂ) := inferInstance
  choose P hP using fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) (i : Fin d) =>
    aux467 ((h : L →ₐ[ℚ] L).comp (σ i)) (hw₀ q)
  have hPc : ∀ q h i y, (P q h i).valuation F y < 1 ↔
      (comapMapRingEquivToRingEquiv h (w₀ q)).valuation L (σ i y) < 1 := by
    intro q h i y
    rw [hP, comapMap_valuation_eq_valuation]
    rfl
  choose H x10 x11 using fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
    permFin_eqGt_eq_gt x3 hFI hIP x4 x5 σ x₀ ζ eq53 A hgen x9 h14 (liesOver2_comapMap h (hw₀ q)) (P q h)
        (hPc q h)
  choose x12 _ x13 using fun q : Nat.Primes => Finset.exists_max_image Finset.univ
    (fun h => sumMaxZeroDivDef σ x₀ eq53 A (comapMapRingEquivToRingEquiv h (w₀ q)) q (P q h)) Finset.univ_nonempty
  choose OmegaImpIndep x14 x15 using fun h : L ≃ₐ[ℚ] L =>
    permFin_eqGt_ne_zero x5 ζ (fun i => σ i x₀) eq53 A hgen.ne x9 (τ₀.comp (h : L →+* L))
  obtain ⟨x16, -, x17⟩ := Finset.exists_max_image Finset.univ
    (fun h : L ≃ₐ[ℚ] L => sumMaxZeroEq (fun i => σ i x₀) eq53 A (τ₀.comp (h : L →+* L)))
        Finset.univ_nonempty
  have hfin : ((⋃ J ∈ {J : Fin s → NSEq.PermFinCoord d | NSEq.eqGt ζ
      (fun i => σ i x₀) eq53 J ≠ 0},
      absExistsLiesOver2 (NSEq.eqGt ζ (fun i => σ i x₀) eq53 J)) ∪
      (⋃ b ∈ {b : NSEq.PermFinCoord d | b.eqEq16 ζ (fun i => σ i x₀) ≠ 0},
      absExistsLiesOver2 (b.eqEq16 ζ (fun i => σ i x₀))) ∪
      (absExistsLiesOver2 (Matrix.of fun a => eq53 (A a)).det ∪ absExistsLiesOver2 ((d.factorial : ℕ) : L)) ∪ ⋃ i,
      (absExistsLiesOver2 (σ i x₀) ∪ absExistsLiesOver2 (1 - σ i x₀))).Finite :=
    (((Set.Finite.biUnion (Set.toFinite _) fun J tendstoAtTop => absExists_finite tendstoAtTop).union
      (Set.Finite.biUnion (Set.toFinite _) fun b hb => absExists_finite hb)).union
      ((absExists_finite x9).union (absExists_finite hfac))).union
      (Set.finite_iUnion fun i => (absExists_finite (hgen.ne i).1).union
          (absExists_finite (hsub i)))
  set S := hfin.toFinset with hS
  have h16 : ∀ q ∉ S, ∀ J, NSEq.eqGt ζ (fun i => σ i x₀) eq53 J ≠ 0 →
      q ∉ absExistsLiesOver2 (NSEq.eqGt ζ (fun i => σ i x₀) eq53 J) :=
    fun q hq J tendstoAtTop hb => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inl (Or.inl (Or.inl (Set.mem_biUnion (x := J) tendstoAtTop hb)))))
  have h17 : ∀ q ∉ S, ∀ b : NSEq.PermFinCoord d, b.eqEq16 ζ (fun i => σ i x₀) ≠ 0 →
      q ∉ absExistsLiesOver2 (b.eqEq16 ζ (fun i => σ i x₀)) :=
    fun q hq b hb hb' => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inl (Or.inl (Or.inr (Set.mem_biUnion (x := b) hb hb')))))
  have h18 : ∀ q ∉ S, q ∉ absExistsLiesOver2 (Matrix.of fun a => eq53 (A a)).det :=
    fun q hq hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inr (Or.inl hb))))
  have h19 : ∀ q ∉ S, q ∉ absExistsLiesOver2 ((d.factorial : ℕ) : L) :=
    fun q hq hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inr (Or.inr hb))))
  have h20 : ∀ q ∉ S, ∀ i, q ∉ absExistsLiesOver2 (σ i x₀) :=
    fun q hq i hb => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inl hb⟩)))
  have h22 : ∀ q ∉ S, ∀ i, q ∉ absExistsLiesOver2 (1 - σ i x₀) :=
    fun q hq i hb => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inr hb⟩)))
  have h24 : ∀ y : L, (∀ q ∉ S, q ∉ absExistsLiesOver2 y) → ∀ q ∉ S, ∀ h : L ≃ₐ[ℚ] L,
      NSEq.divDefValuationLe (w₀ q) q (h y) = 0 := by
    intro y hy q hq h
    rw [← divDef_comapMap_eq_divDef]
    exact divDef_eq_zero (liesOver2_comapMap h (hw₀ q)) (hy q hq)
  refine ⟨fun q => comapMapRingEquivToRingEquiv (x12 q) (w₀ q), fun q => H q (x12 q), τ₀.comp (x16 : L →+* L),
    OmegaImpIndep x16, fun q => ⟨liesOver2_comapMap _ (hw₀ q), x10 q (x12 q)⟩, (x14 x16).1,
    (x14 x16).2, ?_⟩
  dsimp only
  have hsupp : Function.support (fun q : Nat.Primes =>
      (-NSEq.divDefValuationLe (comapMapRingEquivToRingEquiv (x12 q) (w₀ q)) q (NSEq.eqGt ζ
          (fun i => σ i x₀) eq53 (H q (x12 q))) -
        NSEq.classicalValuationEqOneZero ζ
            (fun i => σ i x₀) (comapMapRingEquivToRingEquiv (x12 q) (w₀ q)) (H q (x12 q))) * Real.log
            (q : ℕ)) ⊆ ↑S := by
    intro q hq
    by_contra h6
    apply hq
    have tendstoAtTop := (x10 q (x12 q)).1
    have hO := liesOver2_comapMap (x12 q) (hw₀ q)
    have h1 := divDef_eq_zero hO (h16 q h6 _ tendstoAtTop)
    have h2 : NSEq.classicalValuationEqOneZero ζ
        (fun i => σ i x₀) (comapMapRingEquivToRingEquiv (x12 q) (w₀ q)) (H q (x12 q)) = 0 := by
      unfold NSEq.classicalValuationEqOneZero
      have h25 : ∀ a, (comapMapRingEquivToRingEquiv (x12 q) (w₀ q)).valuation L
          ((H q (x12 q) a).eqEq16 ζ (fun i => σ i x₀)) = 1 :=
        fun a => by
          by_contra fn94
          exact h17 q h6 _ (eqEq_ne_zero4 tendstoAtTop a) ⟨_, hO, fn94⟩
      simp only [h25, implies_true, ↓reduceIte]
    simp [h1, h2]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have h26 : ((Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [Nat.card_eq_fintype_card]
  have zeroZeroEq : fn20 S (fun q h => sumMaxZeroDivDef σ x₀ eq53 A (comapMapRingEquivToRingEquiv h (w₀ q)) q (P q h))
      (fun h => sumMaxZeroEq (fun i => σ i x₀) eq53 A (τ₀.comp (h : L →+* L))) ≤
      Nat.card (L ≃ₐ[ℚ] L) * (∑ q ∈ S, (-NSEq.divDefValuationLe (comapMapRingEquivToRingEquiv (x12 q) (w₀ q)) q
        (NSEq.eqGt ζ (fun i => σ i x₀) eq53 (H q (x12 q))) -
        NSEq.classicalValuationEqOneZero ζ
            (fun i => σ i x₀) (comapMapRingEquivToRingEquiv (x12 q) (w₀ q)) (H q (x12 q))) * Real.log
        (q : ℕ) + Real.log ‖(τ₀.comp (x16 : L →+* L))
            (NSEq.eqGt ζ (fun i => σ i x₀) eq53 (OmegaImpIndep x16))‖) := by
    unfold fn20
    rw [mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun q _ => ?_) ?_
    · rw [← Finset.sum_mul]
      have h1 : ∑ h, sumMaxZeroDivDef σ x₀ eq53 A (comapMapRingEquivToRingEquiv h (w₀ q)) q (P q h) ≤
          Nat.card (L ≃ₐ[ℚ] L) * sumMaxZeroDivDef σ x₀ eq53 A (comapMapRingEquivToRingEquiv (x12 q) (w₀ q)) q
              (P q (x12 q)) := by
        calc _ ≤ ∑ _h : L ≃ₐ[ℚ] L, sumMaxZeroDivDef σ x₀ eq53 A (comapMapRingEquivToRingEquiv (x12 q) (w₀ q)) q
              (P q (x12 q)) :=
              Finset.sum_le_sum fun h _ => x13 q h (Finset.mem_univ _)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      have x2 := Real.log_natCast_nonneg (q : ℕ)
      calc _ ≤ (Nat.card (L ≃ₐ[ℚ] L) * sumMaxZeroDivDef σ x₀ eq53 A (comapMapRingEquivToRingEquiv (x12 q) (w₀ q)) q
            (P q (x12 q))) *
            Real.log (q : ℕ) := mul_le_mul_of_nonneg_right h1 x2
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (x11 q (x12 q)) x2) h15.le
    · calc _ ≤ ∑ _h : L ≃ₐ[ℚ] L, sumMaxZeroEq (fun i => σ i x₀) eq53 A (τ₀.comp (x16 : L →+* L)) :=
            Finset.sum_le_sum fun h _ => x17 h (Finset.mem_univ _)
        _ = Nat.card (L ≃ₐ[ℚ] L) * sumMaxZeroEq (fun i => σ i x₀) eq53 A
            (τ₀.comp (x16 : L →+* L)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ _ := mul_le_mul_of_nonneg_left (x15 x16) h15.le
  have h27 : fn20 S ((∑ a, (maxZeroDef w₀ (σ (A a) x₀) + divDefDefMaxZero w₀ (1 - σ (A a) x₀))) -
      (∑ a, fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
        valuationEqOneAndValuation (comapMapRingEquivToRingEquiv h (w₀ q)) (σ (A a) x₀) (NSEq.subLogValuation (P q h (A a)) ((q : ℕ) :
            F)).toNat) -
      (fun (q : Nat.Primes) (_ : L ≃ₐ[ℚ] L) => if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then
        s * (Real.log 2 + NSEq.divDefValuationLe (w₀ q) q (d.factorial : L)) + 1 else 0) -
      divDefDefMaxZero w₀ (Matrix.of fun a => eq53 (A a)).det)
      ((∑ a, (maxSubLog τ₀ (σ (A a) x₀) + subLogNorm τ₀ (1 - σ (A a) x₀))) -
      (∑ _a : Fin s, fun _ : L ≃ₐ[ℚ] L => (0 : ℝ)) -
      (fun _ => s * (2 * Real.log 2 - Real.log (d.factorial : ℝ))) - subLogNorm τ₀
      (Matrix.of fun a => eq53 (A a)).det) ≤
          fn20 S (fun q h => sumMaxZeroDivDef σ x₀ eq53 A (comapMapRingEquivToRingEquiv h (w₀ q)) q (P q h))
        (fun h => sumMaxZeroEq (fun i => σ i x₀) eq53 A (τ₀.comp (h : L →+* L))) := by
    refine le78 S (fun q _ h => ?_) fun h => ?_
    · simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, maxZeroDef, divDefDefMaxZero]
      exact sum_max_divDef_zero σ x₀ eq53 A (hw₀ q) h (P q h)
    · simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, maxSubLog, subLogNorm,
        Finset.sum_const_zero, sub_zero]
      exact sum_max_sub_log (fun i => σ i x₀) eq53 A τ₀ h
  rw [sub_eq_sub2, sub_eq_sub2, sub_eq_sub2, sum_mem_sum_mem_eq_sum_mem, sum_mem_sum_mem_eq_sum_mem] at h27
  simp only [add_eq_add4] at h27
  have h28 : ∀ a, Nat.card (L ≃ₐ[ℚ] L) * AbcStatement2.ht x₀ ≤
      fn20 S (maxZeroDef w₀ (σ (A a) x₀)) (maxSubLog τ₀ (σ (A a) x₀)) := by
    intro a
    have e := sumPrimes_mul_card_algEquiv w₀ τ₀ (fun v => max v 0) (σ (A a) x₀) S
      (fun q hq h => by simp [h24 _ (fun q hq => h20 q hq (A a)) q hq h])
    calc _ ≤ Nat.card (L ≃ₐ[ℚ] L) * NSEq.sumPrimesSum w₀ τ₀ (fun v => max v 0) (σ (A a) x₀) :=
          mul_le_mul_of_nonneg_left (x7 x6 L F (σ (A a)) w₀ τ₀ x₀ hw₀ hx0) h15.le
      _ = _ := by
          rw [mul_comm]
          exact e
  have h29 : ∀ y : L, y ≠ 0 → (∀ q ∉ S, q ∉ absExistsLiesOver2 y) →
      fn20 S (divDefDefMaxZero w₀ y) (subLogNorm τ₀ y) = 0 := by
    intro y hy hyS
    have e := sumPrimes_mul_card_algEquiv w₀ τ₀ id y S (fun q hq h => by simp [h24 _ hyS q hq h])
    rw [h10 L w₀ τ₀ y hw₀ hy, zero_mul] at e
    exact e.symm
  have h30 : ∀ a, fn20 S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
      valuationEqOneAndValuation (comapMapRingEquivToRingEquiv h (w₀ q)) (σ (A a) x₀) (NSEq.subLogValuation (P q h (A a)) ((q : ℕ) :
          F)).toNat)
      (fun _ => 0) ≤ Nat.card (L ≃ₐ[ℚ] L) * (AbcStatement2.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d) := by
    intro a
    have e := x8 x6 L F (σ (A a)) w₀ x₀ (fun q h => P q h (A a)) S hw₀ hx0 hx1
        (fun q h y => hP q h (A a) y)
    rw [div_le_iff₀ h15, hd] at e
    have he : fn20 S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
        valuationEqOneAndValuation (comapMapRingEquivToRingEquiv h (w₀ q)) (σ (A a) x₀) (NSEq.subLogValuation (P q h (A a)) ((q : ℕ) :
            F)).toNat)
        (fun _ => 0) = ∑ q ∈ S, ∑ᶠ h : L ≃ₐ[ℚ] L,
          (if (P q h (A a)).valuation F x₀ = 1 ∧ (P q h (A a)).valuation F (x₀ - 1) =
              1 then 1 - 1 / (NSEq.subLogValuation (P q h (A a)) ((q : ℕ) : F) : ℝ) else 1) *
                  Real.log (q : ℕ) := by
      unfold fn20
      simp only [finsum_eq_sum_of_fintype, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun h _ => ?_
      rw [valuationEq_subLog_toNat_eq (σ (A a)) (hPc q h (A a)) hx0 hx1]
    rw [he, mul_comm]
    exact e
  have h33 : ∑ q ∈ S, NSEq.divDefValuationLe (w₀ q) q (d.factorial : L) * Real.log (q : ℕ) =
      Real.log (d.factorial : ℝ) := by
    have e := h29 _ hfac h19
    unfold fn20 divDefDefMaxZero subLogNorm at e
    simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        h26] at e
    rw [← Finset.mul_sum] at e
    have e' : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) *
        (∑ q ∈ S, NSEq.divDefValuationLe (w₀ q) q (d.factorial : L) * Real.log (q : ℕ) - Real.log
            (d.factorial : ℝ)) = 0 := by
      rw [mul_sub]
      linarith
    linarith [(mul_eq_zero.1 e').resolve_left h15.ne']
  have h34 : fn20 S (fun (q : Nat.Primes) (_ : L ≃ₐ[ℚ] L) => if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then
        s * (Real.log 2 + NSEq.divDefValuationLe (w₀ q) q (d.factorial : L)) + 1 else 0)
      (fun _ => s * (2 * Real.log 2 - Real.log (d.factorial : ℝ))) ≤
      Nat.card (L ≃ₐ[ℚ] L) * ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 *
          s * Real.log 2) := by
    have hc := sum_mem_le_mul S (Nat.card (L ≃ₐ[ℚ] L)) s
        (fun q => NSEq.divDefValuationLe (w₀ q) q (d.factorial : L))
      (fun q => zero_le_divDef (hw₀ q) (valuation_le_one2 _ _))
    rw [h33] at hc
    unfold fn20
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h26]
    rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ h15.le
    linarith
  have h35 : (s : ℝ) * (Nat.card (L ≃ₐ[ℚ] L) * AbcStatement2.ht x₀) ≤ ∑ a : Fin s,
      (fn20 S (maxZeroDef w₀ (σ (A a) x₀)) (maxSubLog τ₀ (σ (A a) x₀)) +
        fn20 S (divDefDefMaxZero w₀ (1 - σ (A a) x₀)) (subLogNorm τ₀ (1 - σ (A a) x₀))) := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      (h28 a).trans_eq (add_zero _).symm |>.trans_eq
          (congrArg _ (h29 _ (hsub (A a)) fun q hq => h22 q hq (A a))).symm
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have x18 : ∑ a : Fin s, fn20 S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
      valuationEqOneAndValuation (comapMapRingEquivToRingEquiv h (w₀ q)) (σ (A a) x₀) (NSEq.subLogValuation (P q h (A a)) ((q : ℕ) :
          F)).toNat)
      (fun _ => 0) ≤ s * (Nat.card (L ≃ₐ[ℚ] L) *
          (AbcStatement2.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h30 a
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have h36 := h29 _ x9 h18
  have x19 : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) *
      (s * (AbcStatement2.ht x₀ - (AbcStatement2.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) - ((s + 1) *
          (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2)) ≤
      Nat.card (L ≃ₐ[ℚ] L) * (∑ q ∈ S, (-NSEq.divDefValuationLe (comapMapRingEquivToRingEquiv (x12 q) (w₀ q)) q
        (NSEq.eqGt ζ (fun i => σ i x₀) eq53 (H q (x12 q))) -
        NSEq.classicalValuationEqOneZero ζ
            (fun i => σ i x₀) (comapMapRingEquivToRingEquiv (x12 q) (w₀ q)) (H q (x12 q))) * Real.log
        (q : ℕ) + Real.log ‖(τ₀.comp (x16 : L →+* L))
            (NSEq.eqGt ζ (fun i => σ i x₀) eq53 (OmegaImpIndep x16))‖) := by
    have x20 : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) *
        (s * (AbcStatement2.ht x₀ - (AbcStatement2.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) - ((s + 1) *
            (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2)) =
        s * (Nat.card (L ≃ₐ[ℚ] L) * AbcStatement2.ht x₀) -
          s * (Nat.card (L ≃ₐ[ℚ] L) * (AbcStatement2.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) -
          Nat.card (L ≃ₐ[ℚ] L) * ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) +
            2 * s * Real.log 2) := by ring
    rw [x20]
    refine le_trans ?_ (h27.trans zeroZeroEq)
    rw [h36, sub_zero]
    exact sub_le_sub (sub_le_sub h35 x18) h34
  have x21 := le_of_mul_le_mul_left x19 h15
  have h9 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hsn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have h37 : (0 : ℝ) ≤ Nat.card (L ≃ₐ[ℚ] L) := h15.le
  have hB : (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2 ≤
      4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by
    have g1 : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ≤
        (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by
      nlinarith
    have g2 : (1 : ℝ) ≤ (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by nlinarith
    have x22 := mul_le_mul_of_nonneg_left g1 (by linarith : (0 : ℝ) ≤ s + 1)
    have x23 := mul_le_mul_of_nonneg_left g2 (by linarith : (0 : ℝ) ≤ s + 1)
    have x24 := mul_le_mul_of_nonneg_left h9 hsn
    nlinarith
  have h38 : (s : ℝ) * (AbcStatement2.ht x₀ - AbcStatement2.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) =
      s * (AbcStatement2.ht x₀ - (AbcStatement2.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) := by ring
  rw [h38]
  linarith

end ExplicitBounds2.NS393.NSEqAbsNorm
