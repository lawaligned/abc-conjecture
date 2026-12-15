import Arithmetic.ExplicitBounds.NSOneAlgebraMap.AbsExistsOver

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

private lemma eval₂_le_one {Ω R : Type} [Field Ω] [CommSemiring R] (v : Valuation Ω ℤᵐ⁰)
    (f : R →+* Ω) (hf : ∀ a, v (f a) ≤ 1) {x : Ω} (hx : v x ≤ 1) (p : R[X]) :
    v (p.eval₂ f x) ≤ 1 := by
  rw [eval₂_eq_sum_range]
  refine v.map_sum_le fun n _ => ?_
  rw [v.map_mul, v.map_pow]
  exact mul_le_one' (hf _) (pow_le_one' hx n)

private lemma one_algebraMap_algebraicNumbers2_le_one {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers2 Ω] (v : Place2 Ω)
    (a : AlgebraicNumbers2) : v.1 (algebraMap AlgebraicNumbers2 Ω a) ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact (v.2.2 a ha).le

private lemma one_value2_algebraMap_algebraicNumbers2 {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω]
    [Algebra AlgebraicNumbers2 Ω] (v : Place2 Ω) (i : K →+* AlgebraicNumbers2) {t y : Ω} (ht : v.1 t ≤ 1) (hy : v.1 y ≤ 1)
    (P : (𝓞 K)[X][X]) : v.1 (value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) t y P) ≤ 1 :=
  eval₂_le_one v.1 _ (fun p => eval₂_le_one v.1 _
    (fun a => by simpa using one_algebraMap_algebraicNumbers2_le_one v (i a)) ht p) hy P

private lemma value2_algebraMap_algebraicNumbers2_comp_eq {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers2 Ω]
    (i : K →+* AlgebraicNumbers2) (t y : Ω) (P : (𝓞 K)[X]) :
    value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) t y (.C P) =
      aeval t (P.map (i.comp (algebraMap (𝓞 K) K))) := by
  simp [value2, aeval_def, eval₂_map, RingHom.comp_assoc]

private lemma one_le_one6 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers2 Ω] (C : Struct21 Ω) {v : Place2 Ω}
    {b : AlgebraicNumbers2} {e : ℕ} (fn94 : C.Over v b e) : v.1 C.t ≤ 1 := by
  have h : v.1 (C.t - algebraMap AlgebraicNumbers2 Ω b) ≤ 1 := by
    rw [fn94.2, ← exp_zero, exp_le_exp]
    omega
  simpa using v.1.map_add_le h (one_algebraMap_algebraicNumbers2_le_one v b)

private lemma one_aeval_eq_one {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers2 Ω] (C : Struct21 Ω) {v : Place2 Ω}
    {b : AlgebraicNumbers2} {e : ℕ} (fn94 : C.Over v b e) {Q : AlgebraicNumbers2[X]} (hQ : Q.eval b ≠ 0) :
    v.1 (aeval C.t Q) = 1 := by
  have hsplit := modByMonic_add_div Q (X - Polynomial.C b)
  rw [modByMonic_X_sub_C_eq_C_eval] at hsplit
  rw [← hsplit, map_add, map_mul, map_sub, aeval_C, aeval_X, aeval_C]
  have h1 : v.1 (algebraMap AlgebraicNumbers2 Ω (Q.eval b)) = 1 := v.2.2 _ hQ
  rw [v.1.map_add_eq_of_lt_left, h1]
  rw [h1, v.1.map_mul, fn94.2]
  have hq : v.1 (aeval C.t (Q /ₘ (X - Polynomial.C b))) ≤ 1 := by
    rw [aeval_def]
    exact eval₂_le_one v.1 _ (one_algebraMap_algebraicNumbers2_le_one v) (one_le_one6 C fn94) _
  calc exp (-(e : ℤ)) * v.1 (aeval C.t (Q /ₘ (X - Polynomial.C b))) ≤
        exp (-(e : ℤ)) * 1 := by gcongr
    _ < 1 := by rw [mul_one, ← exp_zero, exp_lt_exp]; have := fn94.1; omega

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} (M : Struct30 K δ Λ) (i : K →+* AlgebraicNumbers2)
  {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers2 Ω] (C : Struct21 Ω) (y : Ω)

theorem Struct30.isIntegral_adjoin_algebraicNumbers2_value2 (f3 : FieldAlgebraAlgebraicNumbers2) (hPK : FieldAlgebraAlgebraicNumbers2StructPlace2) (hN : FieldNumberFieldStruct2)
    (hg : M.Pred5 i C y) {A : (𝓞 K)[X][X]} {L : ℝ} (hA : Sized A (2 * δ ^ 3) L) :
    IsIntegral (Algebra.adjoin AlgebraicNumbers2 {C.t})
      (C.fn8 (value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) C.t y (.C M.R)) δ (2 * δ ^ 4)
        (value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) C.t y A /
          value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) C.t y (.C M.Δ))) := by
  refine (f3 Ω C).2.2.2 _ fun v hvt => ?_
  obtain ⟨b, e, fn94⟩ := (f3 Ω C).1 v hvt
  have he : e ≤ δ := ((f3 Ω C).2.1 v b e fn94).trans (M.one_le_finrankAlgebraic_and i C y hg).2
  have hy : v.1 y ≤ 1 := C.one_le_one5 hvt (M.isIntegral_adjoin_algebraicNumbers2 i C y hg)
  set j : 𝓞 K →+* AlgebraicNumbers2 := i.comp (algebraMap (𝓞 K) K) with hj
  have h6 : M.Δ.map j ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f := j) (by
      rw [hj, RingHom.coe_comp]
      exact i.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K))).2 M.ne_zero
  set m := (M.Δ.map j).rootMultiplicity b with hm
  have h8 : v.1 (value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) C.t y (.C M.Δ)) = exp (-((e * m : ℕ) : ℤ)) := by
    rw [value2_algebraMap_algebraicNumbers2_comp_eq, ← hj]
    conv_lhs => rw [← pow_mul_divByMonic_rootMultiplicity_eq (M.Δ.map j) b]
    rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, v.1.map_mul, v.1.map_pow, fn94.2,
      one_aeval_eq_one C fn94 (eval_divByMonic_pow_rootMultiplicity_ne_zero b h6), mul_one,
      ← exp_nsmul]
    congr 1
    rw [nsmul_eq_mul, hm]
    push_cast
    ring
  by_cases hb : (M.Δ.map j).eval b = 0
  · have hm' : m ≤ 2 * δ ^ 3 := by
      classical
      rw [hm, ← count_roots]
      refine (Multiset.count_le_card _ _).trans ((card_roots' _).trans (natDegree_map_le.trans ?_))
      simpa using (M.sized.2.2.1.2 0).1
    have hem : e * m ≤ 2 * δ ^ 4 :=
      calc e * m ≤ δ * (2 * δ ^ 3) := Nat.mul_le_mul he hm'
        _ = 2 * δ ^ 4 := by ring
    rw [value2_algebraMap_algebraicNumbers2_comp_eq i C.t y M.R, ← hj]
    have h9 : (M.R.map j).eval b = 0 := by
      obtain ⟨n, hn⟩ := M.zeros
      have h := Polynomial.map_dvd i hn
      rw [Polynomial.map_pow, Polynomial.map_map, Polynomial.map_map, ← hj] at h
      have h0 := eval_eq_zero_of_dvd_of_eval_eq_zero h hb
      rw [eval_pow] at h0
      exact (pow_eq_zero_iff'.1 h0).1
    refine (hPK Ω C v b e δ (2 * δ ^ 4) (M.R.map j) _ fn94 he h9 ?_).1 ?_
    · have hs : (M.R.map j).Separable := by
        have := M.separable.map (f := i)
        rwa [Polynomial.map_map, ← hj] at this
      exact hs.eval₂_derivative_ne_zero (RingHom.id AlgebraicNumbers2) h9
    · rw [map_div₀, h8, div_eq_mul_inv, ← exp_neg, neg_neg]
      exact (mul_le_of_le_one_left' (one_value2_algebraMap_algebraicNumbers2 v i hvt hy A)).trans
        (exp_le_exp.2 (by exact_mod_cast hem))
  · obtain ⟨A', -, hA'⟩ := hN K δ Λ L M i Ω C y A hg hA
    dsimp only at hA'
    have hm0 : m = 0 := rootMultiplicity_eq_zero hb
    rw [hA', map_div₀, map_pow, h8, hm0]
    simpa using one_value2_algebraMap_algebraicNumbers2 v i hvt hy A'

end ExplicitBounds2.NSOneAlgebraMap
