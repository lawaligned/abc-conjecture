import Arithmetic.ExplicitBounds.NSOneAlgebraMap.AbsExistsOver

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} (M : Struct30 K δ Λ) (i : K →+* AlgebraicNumbers2)
  {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers2 Ω] (C : Struct21 Ω) (y : Ω)

def Struct30.abcNull (c : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers2) : Ω :=
  C.fn8 (value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) C.t y (.C M.R)) δ (2 * δ ^ 4)
    ((∑ p, c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) /
      value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) C.t y (.C M.Δ))

private theorem one_smul_le_one (v : Place2 Ω) (a : AlgebraicNumbers2) (x : Ω) : v.1 (a • x) ≤ v.1 x := by
  rw [Algebra.smul_def, map_mul]
  by_cases ha : a = 0
  · simp [ha]
  · rw [v.2.2 a ha, one_mul]

private theorem one_aeval_le_one5 (v : Place2 Ω) {x : Ω} (hx : v.1 x ≤ 1) (P : AlgebraicNumbers2[X]) :
    v.1 (aeval x P) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun k _ => (one_smul_le_one v _ _).trans ?_
  rw [map_pow]
  exact pow_le_one' hx k

private theorem one_le_one6 {v : Place2 Ω} {b : AlgebraicNumbers2} {e : ℕ} (fn94 : C.Over v b e) :
    v.1 C.t ≤ 1 := by
  have h : C.t = (C.t - algebraMap AlgebraicNumbers2 Ω b) + algebraMap AlgebraicNumbers2 Ω b := by ring
  rw [h]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [fn94.2, exp_le_one_iff]
    omega
  · have := one_smul_le_one v b (1 : Ω)
    rwa [← Algebra.algebraMap_eq_smul_one, map_one] at this

private theorem one_aeval_eq_exp {v : Place2 Ω} {b : AlgebraicNumbers2} {e : ℕ} (fn94 : C.Over v b e)
    {P : AlgebraicNumbers2[X]} (hP : P ≠ 0) :
    ∃ m ≤ P.natDegree, v.1 (aeval C.t P) = exp (-(e * m : ℕ) : ℤ) := by
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP b
  set m := P.rootMultiplicity b with hm
  have hQb : Q.eval b ≠ 0 := fun h => hQ (dvd_iff_isRoot.mpr h)
  obtain ⟨S, hS⟩ := X_sub_C_dvd_sub_C_eval (p := Q) (a := b)
  have hS' : aeval C.t Q = algebraMap AlgebraicNumbers2 Ω (Q.eval b) +
      (C.t - algebraMap AlgebraicNumbers2 Ω b) * aeval C.t S := by
    have := congrArg (aeval C.t) hS
    simp only [map_sub, map_mul, aeval_C, aeval_X] at this
    linear_combination this
  have hlt : v.1 ((C.t - algebraMap AlgebraicNumbers2 Ω b) * aeval C.t S) < v.1 (algebraMap AlgebraicNumbers2 Ω (Q.eval b)) := by
    rw [v.2.2 _ hQb, map_mul, fn94.2]
    calc exp (-e : ℤ) * v.1 (aeval C.t S) ≤ exp (-e : ℤ) * 1 :=
          mul_le_mul_right (one_aeval_le_one5 v (one_le_one6 C fn94) S) _
      _ < 1 := by
          rw [mul_one, exp_lt_one_iff]
          have := fn94.1
          omega
  have h8 : v.1 (aeval C.t Q) = 1 := by
    rw [hS', Valuation.map_add_eq_of_lt_left _ hlt, v.2.2 _ hQb]
  refine ⟨m, ?_, ?_⟩
  · have hd := natDegree_le_of_dvd ⟨Q, hPQ⟩ hP
    simpa using hd
  · rw [hPQ, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_pow, fn94.2, h8, mul_one,
        ← exp_nsmul]
    congr 1
    push_cast
    ring

omit [NumberField K] in
private theorem value2_algebraMap_algebraicNumbers2_comp (P : (𝓞 K)[X]) (t z : Ω) :
    value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) t z (Polynomial.C P) =
        aeval t (P.map (i.comp (algebraMap (𝓞 K) K))) := by
  simp [value2, aeval_def, eval₂_map, RingHom.comp_assoc]

private theorem map_comp_algebraMap_eval {b : AlgebraicNumbers2} (hb : value2 i b 0 (Polynomial.C M.Δ) = 0) :
    (M.R.map (i.comp (algebraMap (𝓞 K) K))).eval b = 0 := by
  obtain ⟨n, hn⟩ := M.zeros
  have h := Polynomial.map_dvd i hn
  rw [Polynomial.map_pow, Polynomial.map_map, Polynomial.map_map] at h
  have hΔ : (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).eval b = 0 := by
    simpa [value2, eval_map] using hb
  obtain ⟨q, hq⟩ := h
  have := congrArg (eval b) hq
  rw [eval_pow, eval_mul, hΔ, zero_mul] at this
  rcases Nat.eq_zero_or_pos n with rfl | h8
  · simp at this
  · exact (pow_eq_zero_iff h8.ne').mp this

private theorem derivative_map_comp_algebraMap {b : AlgebraicNumbers2} (hb : value2 i b 0 (Polynomial.C M.Δ) = 0) :
    (derivative (M.R.map (i.comp (algebraMap (𝓞 K) K)))).eval b ≠ 0 := by
  have hs := M.separable.map (f := i)
  rw [Polynomial.map_map] at hs
  exact hs.eval₂_derivative_ne_zero (RingHom.id _) (map_comp_algebraMap_eval M i hb)

private theorem abcNull_add_eq_abcNull (c c' : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers2) :
    M.abcNull i C y (c + c') = M.abcNull i C y c + M.abcNull i C y c' := by
  simp only [Struct30.abcNull, Pi.add_apply, add_smul, Finset.sum_add_distrib, add_div]
  exact C.add_eq_add8 _ _ _ _ _

private theorem abcNull_smul_eq_smul (a : AlgebraicNumbers2) (c : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers2) :
    M.abcNull i C y (a • c) = a • M.abcNull i C y c := by
  simp only [Struct30.abcNull, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_div_assoc]
  exact C.smul_eq_smul15 _ _ _ _ _

private theorem one_abcNull_le_one (f3 : FieldAlgebraAlgebraicNumbers2) (hPK : FieldAlgebraAlgebraicNumbers2StructPlace2) (hU : FieldNumberFieldStruct4)
    (hg : M.Pred5 i C y) {v : Place2 Ω} {b : AlgebraicNumbers2} {e : ℕ} (fn94 : C.Over v b e) (he : 2 ≤ e)
    (c : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers2) : v.1 (M.abcNull i C y c) ≤ 1 := by
  obtain ⟨hb, -⟩ := hU K δ Λ M i Ω C y v b e hg fn94 he
  have ht := one_le_one6 C fn94
  have hy := C.one_le_one5 ht (M.isIntegral_adjoin_algebraicNumbers2 i C y hg)
  have h6 : e ≤ δ := ((f3 Ω C).2.1 v b e fn94).trans (M.one_le_finrankAlgebraic_and i C y hg).2
  unfold Struct30.abcNull
  rw [value2_algebraMap_algebraicNumbers2_comp i M.R, value2_algebraMap_algebraicNumbers2_comp i M.Δ]
  refine (hPK Ω C v b e δ (2 * δ ^ 4) _ _ fn94 h6 (map_comp_algebraMap_eval M i hb)
      (derivative_map_comp_algebraMap M i hb)).1 ?_
  have hinj : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
    i.injective.comp (FaithfulSMul.algebraMap_injective _ _)
  have h8 : M.Δ.map (i.comp (algebraMap (𝓞 K) K)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).mpr M.ne_zero
  obtain ⟨m, hm, h9⟩ := one_aeval_eq_exp C fn94 h8
  have h10 : M.Δ.natDegree ≤ 2 * δ ^ 3 := by
    have := (M.sized.2.2.1.2 0).1
    rwa [coeff_C_zero] at this
  have hem : e * m ≤ 2 * δ ^ 4 := by
    calc e * m ≤ δ * (2 * δ ^ 3) := Nat.mul_le_mul h6 (hm.trans (natDegree_map_le.trans h10))
      _ = 2 * δ ^ 4 := by ring
  have hS : v.1 (∑ p : Fin (2 * δ ^ 3 + 1) × Fin δ,
      c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) ≤ 1 := by
    refine Valuation.map_sum_le _ fun p _ => (one_smul_le_one v _ _).trans ?_
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one' ht _) (pow_le_one' hy _)
  rw [map_div₀, h9, div_eq_mul_inv, ← exp_neg, neg_neg]
  calc _ ≤ 1 * exp ((e * m : ℕ) : ℤ) := mul_le_mul_left hS _
    _ ≤ exp ((2 * δ ^ 4 : ℕ) : ℤ) := by
      rw [one_mul, exp_le_exp]
      exact_mod_cast hem

theorem Struct30.ne_top_and_not_mem (f3 : FieldAlgebraAlgebraicNumbers2) (f4 : FieldAlgebraAlgebraicNumbers2_2) (hPK : FieldAlgebraAlgebraicNumbers2StructPlace2)
    (hU : FieldNumberFieldStruct4) (hg : M.Pred5 i C y) {v : Place2 Ω} {b : AlgebraicNumbers2} {e : ℕ} (fn94 : C.Over v b e)
    (he : 2 ≤ e) :
    ∃ W : Submodule AlgebraicNumbers2 (Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers2), W ≠ ⊤ ∧
      ∀ c ∉ W, v.1 (C.d (M.abcNull i C y c)) = exp (e - 1 : ℤ) := by
  obtain ⟨hb, c₀, hc₀⟩ := hU K δ Λ M i Ω C y v b e hg fn94 he
  have h6 : e ≤ δ := ((f3 Ω C).2.1 v b e fn94).trans (M.one_le_finrankAlgebraic_and i C y hg).2
  let W : Submodule AlgebraicNumbers2 (Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers2) :=
    { carrier := {c | v.1 (C.d (M.abcNull i C y c)) < exp (e - 1 : ℤ)}
      add_mem' := fun {c c'} hc hc' => by
        show v.1 (C.d (M.abcNull i C y (c + c'))) < _
        rw [abcNull_add_eq_abcNull, map_add]
        exact Valuation.map_add_lt _ hc hc'
      zero_mem' := by
        have h0 := abcNull_smul_eq_smul M i C y 0 0
        simp only [zero_smul] at h0
        show v.1 (C.d (M.abcNull i C y 0)) < _
        rw [h0, map_zero, map_zero]
        exact exp_pos
      smul_mem' := fun a c hc => by
        show v.1 (C.d (M.abcNull i C y (a • c))) < _
        rw [abcNull_smul_eq_smul, Derivation.map_smul]
        exact (one_smul_le_one v a _).trans_lt hc }
  have hk₀ : v.1 (M.abcNull i C y c₀) = exp (-1 : ℤ) := by
    unfold Struct30.abcNull
    rw [value2_algebraMap_algebraicNumbers2_comp i M.R]
    refine ((hPK Ω C v b e δ (2 * δ ^ 4) _ _ fn94 h6 (map_comp_algebraMap_eval M i hb)
      (derivative_map_comp_algebraMap M i hb)).2 ?_).trans hc₀
    rw [hc₀, exp_le_one_iff]
    norm_num
  have h8 : c₀ ∉ W := by
    intro h
    have h' : v.1 (C.d (M.abcNull i C y c₀)) < exp (e - 1 : ℤ) := h
    rw [C.one_eq_exp_sub f4 fn94 hk₀] at h'
    exact lt_irrefl _ h'
  refine ⟨W, fun h => h8 (h ▸ Submodule.mem_top), fun c hc => ?_⟩
  exact le_antisymm (C.one_le_exp_sub2 f4 fn94
      (one_abcNull_le_one M i C y f3 hPK hU hg fn94 he c))
    (not_lt.mp fun h => hc h)

end ExplicitBounds2.NSOneAlgebraMap
