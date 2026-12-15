import Arithmetic.ExplicitBounds.NSLeExpSub.LetI
import Arithmetic.ExplicitBounds.NSLeExpSub.MulSubAlgebraMapPow

section

noncomputable section

open NS287.V IntermediateField Polynomial
open scoped WithZero

namespace ExplicitBounds2.NSLeExpSub

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

private theorem abs_mul_ne_zero {x : F} (hx : TranscendentalAndIsSeparable k x) (h : F) :
    {P : fn3 k F | mul3 k x P h ≠ 0} ⊆
      Function.support (varWt k h) ∪ Function.support (supportEqGt k x) := by
  intro P hP
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
  apply hP
  apply mul_eq_zero13 hx
  rw [map_mul]
  refine mul_le_one' ?_ ?_
  · rw [← fn3.zero_le_le, ← varWt_eq, hnot.1]
  · rw [← fn3.zero_le_le]
    have e := supportEq_eq_existsDerivation hx P
    rw [hnot.2] at e
    exact le_of_eq e

theorem abs_mul_ne_zero_finite {x : F} (hx : TranscendentalAndIsSeparable k x) (h : F) :
    {P : fn3 k F | mul3 k x P h ≠ 0}.Finite :=
  (Set.Finite.union (varWt k h).hasFiniteSupport (supportEqGt k x).hasFiniteSupport).subset
    (abs_mul_ne_zero hx h)

private theorem sum_mul_add_eq {x : F} (hx : TranscendentalAndIsSeparable k x) (g h : F) :
    ∑ᶠ P : fn3 k F, mul3 k x P (g + h) =
      ∑ᶠ P : fn3 k F, mul3 k x P g + ∑ᶠ P : fn3 k F, mul3 k x P h := by
  simp_rw [mul_add_eq_mul3 hx]
  exact finsum_add_distrib (abs_mul_ne_zero_finite hx g) (abs_mul_ne_zero_finite hx h)

private theorem sum_mul_algebraMap_mul {x : F} (hx : TranscendentalAndIsSeparable k x) (a : k) (h : F) :
    ∑ᶠ P : fn3 k F, mul3 k x P (algebraMap k F a * h) =
      a * ∑ᶠ P : fn3 k F, mul3 k x P h := by
  simp_rw [mul_algebraMap_mul_eq hx]
  exact (mul_finsum _ _).symm

private theorem sum_mul_pow_eq {t : F} (ht : TranscendentalAndIsSeparable k t) (n : ℤ) :
    ∑ᶠ P : fn3 k F, mul3 k t P (t ^ n) = 0 := by
  have h6 : t ≠ 0 := fun e => ht.1 (e ▸ isAlgebraic_zero)
  by_cases hn : n = -1
  · subst hn
    have e : ∀ P : fn3 k F, mul3 k t P (t ^ (-1 : ℤ)) = ((varWt k t P : ℤ) : k) := by
      intro P
      rw [varWt_eq, ← mul_existsDerivation_div_eq ht P h6, existsDerivation_eq_one ht, zpow_neg_one, one_div]
    simp_rw [e]
    rw [finsum_eq_sum_of_support_subset _ (s := (varWt k t).support), ← Int.cast_sum]
    · have := varWt_degree_eq_zero (k := k) t
      rw [Finsupp.degree_apply] at this
      rw [this, Int.cast_zero]
    · intro P hP
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h0
      exact hP (by simp [h0])
  refine finsum_eq_zero_of_forall_eq_zero fun P => ?_
  rcases lt_or_ge (P.fn66 t) 0 with hlt | x3
  · rw [mul_pow_eq_sub2 ht n P hlt]
    simp [hn]
  by_cases hreg : 0 ≤ n * P.fn66 t
  · apply mul_eq_zero13 ht
    rw [map_mul]
    refine mul_le_one' ?_ (one_existsDerivation_le_one P ((fn3.zero_le_le P t).1 x3))
    rw [← fn3.zero_le_le, fn3.pow_eq_mul2]
    exact hreg
  have hpos : 0 < P.fn66 t := by
    rcases x3.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hreg
      exact absurd le_rfl hreg
  have hneg : n < 0 := by
    by_contra hn'
    exact hreg (mul_nonneg (not_lt.1 hn') x3)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
  have hm : m ≠ 1 := by omega
  have e : t ^ (-(m : ℤ)) = ((t - algebraMap k F 0) ^ m)⁻¹ := by
    rw [map_zero, sub_zero, zpow_neg, zpow_natCast]
  rw [e, mul_sub_algebraMap_pow ht 0 m P (by rwa [map_zero, sub_zero])]
  simp [hm]

private theorem sum_mul_sub_algebraMap {x : F} (hx : TranscendentalAndIsSeparable k x) (c : k) (n : ℤ) :
    ∑ᶠ P : fn3 k F, mul3 k x P ((x - algebraMap k F c) ^ n) = 0 := by
  set t := x - algebraMap k F c with h6
  have hdt : existsDerivationEq k x t = 1 := by
    rw [h6, map_sub, existsDerivation_eq_one hx, Derivation.map_algebraMap, sub_zero]
  have ht : TranscendentalAndIsSeparable k t := (transcendentalAnd_iff_existsDerivation_ne hx).2 (by rw [hdt]; exact one_ne_zero)
  have hdx : existsDerivationEq k t x = 1 := by
    have : x = t + algebraMap k F c := by rw [h6, sub_add_cancel]
    rw [this, map_add, existsDerivation_eq_one ht, Derivation.map_algebraMap, add_zero]
  have e : ∀ P : fn3 k F, mul3 k x P (t ^ n) = mul3 k t P (t ^ n) := fun P => by
    rw [mul_eq_mul_existsDerivation2 ht hx P, hdx, mul_one]
  simp_rw [e]
  exact sum_mul_pow_eq ht n

omit [IsAlgClosed k] [Struct69 k F] in
private theorem sub_algebraMap_ne_zero {x : F} (hx : TranscendentalAndIsSeparable k x) (c : k) :
    x - algebraMap k F c ≠ 0 :=
  sub_ne_zero.2 fun e => hx.1 (by rw [e]; exact isAlgebraic_algebraMap c)

private theorem sum_mul_aeval_eq {x : F} (hx : TranscendentalAndIsSeparable k x) (B : k[X]) :
    ∑ᶠ P : fn3 k F, mul3 k x P (aeval x B) = 0 := by
  induction B using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, sum_mul_add_eq hx, hp, hq, add_zero]
  | monomial j a =>
    have e : aeval x (monomial j a) = algebraMap k F a * (x - algebraMap k F 0) ^ (j : ℤ) := by
      rw [aeval_monomial, map_zero, sub_zero, zpow_natCast]
    rw [e, sum_mul_algebraMap_mul hx, sum_mul_sub_algebraMap hx, mul_zero]

private theorem sum_mul_aeval_div {x : F} (hx : TranscendentalAndIsSeparable k x) (c : k) (m : ℕ) :
    ∀ B : k[X],
      ∑ᶠ P : fn3 k F, mul3 k x P (aeval x B / (x - algebraMap k F c) ^ m) = 0 := by
  induction m with
  | zero =>
    intro B
    rw [pow_zero, div_one]
    exact sum_mul_aeval_eq hx B
  | succ m ih =>
    intro B
    have hB := modByMonic_add_div B (X - C c)
    rw [modByMonic_X_sub_C_eq_C_eval] at hB
    have x2 := sub_algebraMap_ne_zero hx c
    have e : aeval x B / (x - algebraMap k F c) ^ (m + 1) =
        aeval x (B /ₘ (X - C c)) / (x - algebraMap k F c) ^ m +
          algebraMap k F (B.eval c) * (x - algebraMap k F c) ^ (-((m + 1 : ℕ) : ℤ)) := by
      conv_lhs => rw [← hB]
      rw [map_add, map_mul, aeval_C, map_sub, aeval_X, aeval_C, zpow_neg, zpow_natCast]
      field_simp
      ring
    rw [e, sum_mul_add_eq hx, ih, sum_mul_algebraMap_mul hx, sum_mul_sub_algebraMap hx,
      mul_zero, add_zero]

private theorem sum_mul_aeval_div_of_natDegree_le {x : F} (hx : TranscendentalAndIsSeparable k x) (n : ℕ) :
    ∀ q : k[X], q.natDegree ≤ n → ∀ p : k[X],
      ∑ᶠ P : fn3 k F, mul3 k x P (aeval x p / aeval x q) = 0 := by
  induction n with
  | zero =>
    intro q hq p
    rw [eq_C_of_natDegree_le_zero hq, aeval_C, div_eq_mul_inv, ← map_inv₀, mul_comm,
      sum_mul_algebraMap_mul hx, sum_mul_aeval_eq hx, mul_zero]
  | succ n ih =>
    intro q hq p
    by_cases h6 : q.natDegree = 0
    · exact ih q (by omega) p
    have h8 : q ≠ 0 := by
      rintro rfl
      exact h6 natDegree_zero
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q fun h => h6 (natDegree_eq_of_degree_eq_some h)
    obtain ⟨R, h9, x3⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q h8 c
    have hm : 0 < rootMultiplicity c q := (rootMultiplicity_pos h8).2 hc
    have h10 : R ≠ 0 := by
      rintro rfl
      rw [mul_zero] at h9
      exact h8 h9
    have h11 : R.natDegree ≤ n := by
      have h14 := congrArg natDegree h9
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) h10, natDegree_pow,
        natDegree_X_sub_C] at h14
      omega
    obtain ⟨A, B, hAB⟩ :=
      ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 x3).pow_left (m := rootMultiplicity c q)
    have hAB' := congrArg (aeval x) hAB
    rw [map_add, map_mul, map_mul, map_one, map_pow, map_sub, aeval_X, aeval_C] at hAB'
    have x2 := pow_ne_zero (rootMultiplicity c q) (sub_algebraMap_ne_zero hx c)
    have h15 : aeval x R ≠ 0 := fun e => hx.1 ⟨R, h10, e⟩
    have e : aeval x p / aeval x q = aeval x (p * A) / aeval x R +
        aeval x (p * B) / (x - algebraMap k F c) ^ rootMultiplicity c q := by
      conv_lhs => rw [h9]
      rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_mul,
        div_add_div _ _ h15 x2, div_eq_div_iff (mul_ne_zero x2 h15) (mul_ne_zero h15 x2)]
      linear_combination
        (-(aeval x p * aeval x R * (x - algebraMap k F c) ^ rootMultiplicity c q)) * hAB'
    rw [e, sum_mul_add_eq hx, ih R h11, sum_mul_aeval_div hx, add_zero]

private theorem struct23 {x : F} (hx : TranscendentalAndIsSeparable k x) (g : k⟮x⟯) :
    let _ : Struct69 k k⟮x⟯ := struct9 (k := k) hx
    ∑ᶠ b : fn3 k k⟮x⟯, mul3 k (AdjoinSimple.gen k x) b g = 0 := by
  let _ : Struct69 k k⟮x⟯ := struct9 (k := k) hx
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := k) g.1).1 g.2
  have e : g = aeval (AdjoinSimple.gen k x) r / aeval (AdjoinSimple.gen k x) s := by
    apply Subtype.ext
    rw [hrs]
    simp
  rw [e]
  exact sum_mul_aeval_div_of_natDegree_le (transcendentalAnd_gen hx) _ s le_rfl r

private theorem sum_eq_sum_eq {α β M : Type} [AddCommMonoid M] (f : α → M)
    (g : α → β) (hf : (Function.support f).Finite) :
    ∑ᶠ a, f a = ∑ᶠ (b : β), ∑ᶠ (a : α) (_ : g a = b), f a := by
  classical
  have hs : Function.support f ⊆ hf.toFinset := by simp
  have fib : ∀ b, ∑ᶠ (a : α) (_ : g a = b), f a = ∑ a ∈ hf.toFinset with g a = b, f a :=
    fun b => finsum_cond_eq_sum_of_cond_iff f fun {a} ha => by simp [ha]
  simp_rw [fib]
  rw [finsum_eq_sum_of_support_subset _ hs,
    finsum_eq_sum_of_support_subset _ (hf.toFinset.support_of_fiberwise_sum_subset_image f g),
    Finset.sum_fiberwise_of_maps_to fun a ha => Finset.mem_image_of_mem g ha]

theorem sum_mul_eq_zero {x : F} (hx : TranscendentalAndIsSeparable k x) (h : F) :
    ∑ᶠ P : fn3 k F, mul3 k x P h = 0 := by
  let _ : Struct69 k k⟮x⟯ := struct9 (k := k) hx
  rw [sum_eq_sum_eq _ (variableTranscendentalAndInclude x).eq52 (abs_mul_ne_zero_finite hx h)]
  refine (finsum_congr fun b => letI7 hx h b).trans ?_
  exact struct23 hx _

end ExplicitBounds2.NSLeExpSub
