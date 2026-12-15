import Arithmetic.ExplicitBounds.CurveHeights.Value

noncomputable section
namespace ExplicitBounds2.CurveHeights2.NSAevalOneEval
open Arithmetic2
open D Polynomial

variable {F : Type} [Field F]

section Helpers
variable [NumberField F]
open NumberField Height

private lemma zero_le37 (x : F) : 0 ≤ AbcStatement2.ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma mul_le_add6 (x y : F) : AbcStatement2.ht (x * y) ≤ AbcStatement2.ht x + AbcStatement2.ht y := by
  unfold AbcStatement2.ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) (Nat.cast_nonneg _)

private lemma inv_eq5 (x : F) : AbcStatement2.ht x⁻¹ = AbcStatement2.ht x := by
  unfold AbcStatement2.ht
  rw [logHeight₁_inv]

private lemma pow_eq_mul4 (x : F) (n : ℕ) : AbcStatement2.ht (x ^ n) = n * AbcStatement2.ht x := by
  unfold AbcStatement2.ht
  rw [logHeight₁_pow, mul_div_assoc]

private lemma sum_mem_le_log_card_add_sum {α : Type*} (s : Finset α) (x : α → F) :
    AbcStatement2.ht (∑ a ∈ s, x a) ≤ Real.log s.card + ∑ a ∈ s, AbcStatement2.ht (x a) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have pdeg : ((totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h := logHeight₁_sum_le s x
  rw [pdeg] at h
  unfold AbcStatement2.ht
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

private lemma log_le3 (n : ℕ) : Real.log n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by exact_mod_cast hn)
    linarith

private lemma le129 (n : ℕ) : AbcStatement2.ht (n : F) ≤ Real.log n := by
  have h := sum_mem_le_log_card_add_sum (Finset.range n) (fun _ => (1 : F))
  have h1 : AbcStatement2.ht (1 : F) = 0 := by simp [AbcStatement2.ht]
  simpa [h1] using h

private lemma le279 (m j : ℕ) : AbcStatement2.ht ((m.choose j : ℕ) : F) ≤ m := by
  refine (le129 _).trans ?_
  rcases Nat.eq_zero_or_pos (m.choose j) with h | h
  · rw [h]; simp
  · have h2 : ((m.choose j : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.choose_le_two_pow m j
    have h3 := Real.log_le_log (by exact_mod_cast h) h2
    rw [Real.log_pow] at h3
    have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have h5 : (m : ℝ) * Real.log 2 ≤ m * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith

end Helpers

private lemma zero_add_one_add_eq {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N)
    {m : Fin 3 →₀ ℕ}
    (hm : m ∈ G.support) : m 0 + m 1 + m 2 = N := by
  have h := hH (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun i => by simp)] at h
  simpa [Fin.sum_univ_three] using h

private lemma card_le_pow {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N) :
    G.support.card ≤ (N + 1) ^ 2 := by
  classical
  have : G.support.card ≤ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun m => (m 0, m 2)) (by
      intro m hm
      have := zero_add_one_add_eq hH hm
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
      omega) (by
      intro m hm m' hm' h
      have h1 := zero_add_one_add_eq hH hm
      have h2 := zero_add_one_add_eq hH hm'
      simp only [Prod.mk.injEq] at h
      ext i
      fin_cases i
      exacts [h.1, show m 1 = m' 1 by omega, h.2])
  simpa [Finset.card_product, sq] using this

private lemma add_pow_eq_sum {R : Type*} [CommSemiring R] (x y : R) {n N : ℕ} (hn : n ≤ N) :
    (x + y) ^ n = ∑ j ∈ Finset.range (N + 1), x ^ j * y ^ (n - j) * (n.choose j : R) := by
  rw [add_pow]
  refine Finset.sum_subset (fun j hj => ?_) (fun j _ hj => ?_)
  · simp only [Finset.mem_range] at hj ⊢
    omega
  · simp only [Finset.mem_range, not_lt] at hj
    simp [Nat.choose_eq_zero_of_lt (show n < j by omega)]

private lemma monomial_single_zero_add (j k : ℕ) (a : F) :
    MvPolynomial.monomial (Finsupp.single 0 j + Finsupp.single 1 k) a =
      MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ j * MvPolynomial.X 1 ^ k := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, mul_one]

private lemma eq_sum_mem_support {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N) (u v : F) :
    fn282 u v G = ∑ t ∈ G.support ×ˢ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)),
      Polynomial.monomial (N - t.2.1 - t.2.2)
        (MvPolynomial.monomial (Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2)
          (G.coeff t.1 * (((t.1 0).choose t.2.1 :
              F) * u ^ (t.1 0 - t.2.1) * ((t.1 2).choose t.2.2 : F) *
            v ^ (t.1 2 - t.2.2)))) := by
  classical
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd := zero_add_one_add_eq hH hm
  rw [fn282, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
  rw [add_pow_eq_sum _ _ (show m 0 ≤ N by omega), add_pow_eq_sum _ _ (show m 2 ≤ N by omega),
    Finset.sum_product]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hj : j ≤ m 0
  · by_cases hk : k ≤ m 2
    · have he : N - j - k = (m 0 - j) + m 1 + (m 2 - k) := by omega
      rw [he, monomial_single_zero_add, ← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, map_mul, map_pow,
          map_natCast,
        pow_add, mul_pow]
      ring
    · simp [Nat.choose_eq_zero_of_lt (show m 2 < k by omega)]
  · simp [Nat.choose_eq_zero_of_lt (show m 0 < j by omega)]

private lemma sumMem_mul_sum_mem [NumberField F] {ι : Type*} (T : Finset ι) (e : ι → ℕ) (f : ι → Fin 2 →₀ ℕ)
    (a : ι → F) (c : F) (P : Finset (ℕ × (Fin 2 →₀ ℕ))) (h6 : ∀ t ∈ T, (e t, f t) ∈ P) :
    sumMemSupport6 (Polynomial.C (MvPolynomial.C c) *
             ∑ t ∈ T, Polynomial.monomial (e t) (MvPolynomial.monomial (f t) (a t))) ≤
      P.card * AbcStatement2.ht c + ∑ t ∈ T, AbcStatement2.ht (a t) + T.card := by
  classical
  set H := Polynomial.C (MvPolynomial.C c) *
    ∑ t ∈ T, Polynomial.monomial (e t) (MvPolynomial.monomial (f t) (a t)) with hH
  have hcoeff : ∀ p : ℕ × (Fin 2 →₀ ℕ), (H.coeff p.1).coeff p.2 = c * ∑ t ∈ T with (e t, f t) = p,
      a t := by
    intro p
    rw [hH, Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
      MvPolynomial.coeff_sum, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Polynomial.coeff_monomial]
    by_cases h1 : e t = p.1 <;> by_cases h2 : f t = p.2 <;>
      simp [h1, h2, MvPolynomial.coeff_monomial, Prod.ext_iff]
  have hp : ∀ p : ℕ × (Fin 2 →₀ ℕ), AbcStatement2.ht ((H.coeff p.1).coeff p.2) ≤
      AbcStatement2.ht c + ∑ t ∈ T with (e t, f t) = p, (AbcStatement2.ht (a t) + 1) := by
    intro p
    rw [hcoeff]
    refine (mul_le_add6 _ _).trans ?_
    have h := sum_mem_le_log_card_add_sum (T.filter fun t => (e t, f t) = p) a
    have hl := log_le3 (T.filter fun t => (e t, f t) = p).card
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hsub : ∀ x ∈ H.support.sigma (fun i => (H.coeff i).support), (x.1, x.2) ∈ P := by
    intro x hx
    rw [Finset.mem_sigma, Polynomial.mem_support_iff, MvPolynomial.mem_support_iff] at hx
    have h' : (H.coeff (x.1, x.2).1).coeff (x.1, x.2).2 ≠ 0 := hx.2
    rw [hcoeff] at h'
    obtain ⟨t, ht, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h')
    rw [Finset.mem_filter] at ht
    rw [← ht.2]
    exact h6 t ht.1
  have x2 := Finset.sum_fiberwise_of_maps_to (g := fun t => (e t, f t)) h6
      (fun t => AbcStatement2.ht (a t) + 1)
  calc sumMemSupport6 H = ∑ x ∈ H.support.sigma (fun i => (H.coeff i).support),
        AbcStatement2.ht ((H.coeff x.1).coeff x.2) := by
        simp only [D.sumMemSupport6, D.hP3]
        rw [Finset.sum_sigma]
    _ = ∑ p ∈ (H.support.sigma fun i => (H.coeff i).support).image (fun x => (x.1, x.2)),
          AbcStatement2.ht ((H.coeff p.1).coeff p.2) := by
        rw [Finset.sum_image]
        intro x _ y _ hxy
        simp only [Prod.mk.injEq] at hxy
        exact Sigma.ext hxy.1 (heq_of_eq hxy.2)
    _ ≤ ∑ p ∈ P, AbcStatement2.ht ((H.coeff p.1).coeff p.2) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => zero_le37 _)
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        exact hsub x hx
    _ ≤ ∑ p ∈ P, (AbcStatement2.ht c + ∑ t ∈ T with (e t, f t) = p, (AbcStatement2.ht (a t) + 1)) :=
        Finset.sum_le_sum fun p _ => hp p
    _ = P.card * AbcStatement2.ht c + ∑ t ∈ T, (AbcStatement2.ht (a t) + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, x2]
    _ = P.card * AbcStatement2.ht c + ∑ t ∈ T, AbcStatement2.ht (a t) + T.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        ring

theorem sumMem_one_le_mul [NumberField F] {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N)
    {u v : ℕ}
    (hu : u ≤ N) (fn94 : v ≤ N) : sumMemSupport6 (one3 G u v) ≤ 6 * (N + 1) ^ 6 * (1 + hP3 G) := by
  classical
  set c : F := MvPolynomial.eval ![(u : F), 1, (v : F)] G with hc
  obtain ⟨T, hT⟩ : ∃ T : Finset ((Fin 3 →₀ ℕ) × ℕ × ℕ),
      T = G.support ×ˢ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)) := ⟨_, rfl⟩
  obtain ⟨P, h8⟩ : ∃ P : Finset (ℕ × (Fin 2 →₀ ℕ)), P =
      (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).image
      (fun q => (N - q.1 - q.2, Finsupp.single 0 q.1 + Finsupp.single 1 q.2)) := ⟨_, rfl⟩
  have h6 : ∀ t ∈ T, (N - t.2.1 - t.2.2, Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2) ∈ P := by
    intro t ht
    rw [hT] at ht
    rw [h8]
    exact Finset.mem_image.mpr ⟨t.2, (Finset.mem_product.mp ht).2, rfl⟩
  have key := sumMem_mul_sum_mem T (fun t => N - t.2.1 - t.2.2)
      (fun t => Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2)
    (fun t => G.coeff t.1 * (((t.1 0).choose t.2.1 : F) * (u : F) ^ (t.1 0 - t.2.1) *
      ((t.1 2).choose t.2.2 : F) * (v : F) ^ (t.1 2 - t.2.2))) c⁻¹ P h6
  rw [one3, eq_sum_mem_support hH, ← hT]
  refine key.trans ?_
  rw [inv_eq5]
  have hS : (G.support.card : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by exact_mod_cast card_le_pow hH
  have hPc : (P.card : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by
    have : P.card ≤ (N + 1) ^ 2 := by
      rw [h8]
      exact Finset.card_image_le.trans (by simp [Finset.card_product, sq])
    exact_mod_cast this
  have h9 : (T.card : ℝ) = G.support.card * ((N : ℝ) + 1) ^ 2 := by
    rw [hT, Finset.card_product, Finset.card_product, Finset.card_range]
    push_cast
    ring
  have hu' : AbcStatement2.ht (u : F) ≤ N :=
    (le129 u).trans ((log_le3 u).trans (by exact_mod_cast hu))
  have hv' : AbcStatement2.ht (v : F) ≤ N :=
    (le129 v).trans ((log_le3 v).trans (by exact_mod_cast fn94))
  have hP0 : 0 ≤ hP3 G := Finset.sum_nonneg fun m _ => zero_le37 _
  have h10 : hP3 G = ∑ m ∈ G.support, AbcStatement2.ht (G.coeff m) := rfl
  have h11 : c = ∑ m ∈ G.support, G.coeff m * ((u : F) ^ m 0 * (v : F) ^ m 2) := by
    rw [hc, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_three]
    simp
  have hc_le : AbcStatement2.ht c ≤ G.support.card + hP3 G + G.support.card * ((N : ℝ) * N) := by
    rw [h11]
    refine (sum_mem_le_log_card_add_sum _ _).trans ?_
    have h1 := log_le3 G.support.card
    have h2 : ∑ m ∈ G.support, AbcStatement2.ht (G.coeff m * ((u : F) ^ m 0 * (v : F) ^ m 2)) ≤
        ∑ m ∈ G.support, (AbcStatement2.ht (G.coeff m) + (N : ℝ) * N) := by
      refine Finset.sum_le_sum fun m hm => (mul_le_add6 _ _).trans ?_
      have hd := zero_add_one_add_eq hH hm
      have e1 := mul_le_add6 ((u : F) ^ m 0) ((v : F) ^ m 2)
      rw [pow_eq_mul4, pow_eq_mul4] at e1
      have p1 : ((m 0 : ℕ) : ℝ) * AbcStatement2.ht (u : F) ≤ (m 0 : ℝ) * N :=
        mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg _)
      have p2 : ((m 2 : ℕ) : ℝ) * AbcStatement2.ht (v : F) ≤ (m 2 : ℝ) * N :=
        mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg _)
      have h14 : ((m 0 : ℝ) + m 2) * N ≤ (N : ℝ) * N :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m 0 + m 2 ≤ N))
            (Nat.cast_nonneg _)
      nlinarith
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
    linarith
  have hc0 := zero_le37 c
  have hat : ∀ t ∈ T, AbcStatement2.ht (G.coeff t.1 * (((t.1 0).choose t.2.1 : F) * (u :
      F) ^ (t.1 0 - t.2.1) *
      ((t.1 2).choose t.2.2 : F) * (v : F) ^ (t.1 2 - t.2.2))) ≤
          AbcStatement2.ht (G.coeff t.1) + ((N : ℝ) + N * N) := by
    intro t ht
    rw [hT] at ht
    have hm : t.1 ∈ G.support := (Finset.mem_product.mp ht).1
    have hd := zero_add_one_add_eq hH hm
    have e1 := mul_le_add6 (G.coeff t.1) (((t.1 0).choose t.2.1 : F) * (u : F) ^ (t.1 0 - t.2.1) *
      ((t.1 2).choose t.2.2 : F) * (v : F) ^ (t.1 2 - t.2.2))
    have e2 := mul_le_add6 (((t.1 0).choose t.2.1 : F) * (u : F) ^ (t.1 0 - t.2.1) *
      ((t.1 2).choose t.2.2 : F)) ((v : F) ^ (t.1 2 - t.2.2))
    have x2 := mul_le_add6 (((t.1 0).choose t.2.1 : F) * (u : F) ^ (t.1 0 - t.2.1))
        ((t.1 2).choose t.2.2 : F)
    have h15 := mul_le_add6 ((t.1 0).choose t.2.1 : F) ((u : F) ^ (t.1 0 - t.2.1))
    have c1 : AbcStatement2.ht ((t.1 0).choose t.2.1 : F) ≤ t.1 0 := le279 _ _
    have c2 : AbcStatement2.ht ((t.1 2).choose t.2.2 : F) ≤ t.1 2 := le279 _ _
    rw [pow_eq_mul4] at e2 h15
    have p1 : ((t.1 0 - t.2.1 : ℕ) : ℝ) * AbcStatement2.ht (u : F) ≤ (t.1 0 : ℝ) * N :=
      mul_le_mul (by exact_mod_cast Nat.sub_le _ _) hu' (zero_le37 _) (Nat.cast_nonneg _)
    have p2 : ((t.1 2 - t.2.2 : ℕ) : ℝ) * AbcStatement2.ht (v : F) ≤ (t.1 2 : ℝ) * N :=
      mul_le_mul (by exact_mod_cast Nat.sub_le _ _) hv' (zero_le37 _) (Nat.cast_nonneg _)
    have h14 : ((t.1 0 : ℝ) + t.1 2) * N ≤ (N : ℝ) * N :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t.1 0 + t.1 2 ≤ N))
          (Nat.cast_nonneg _)
    have h16 : (t.1 0 : ℝ) + t.1 2 ≤ N := by exact_mod_cast (by omega : t.1 0 + t.1 2 ≤ N)
    nlinarith
  have hsum := Finset.sum_le_sum hat
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have h17 : ∑ t ∈ T, AbcStatement2.ht (G.coeff t.1) = ((N : ℝ) + 1) ^ 2 * hP3 G := by
    rw [hT, Finset.sum_product, h10, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have A : (P.card : ℝ) * AbcStatement2.ht c ≤ ((N : ℝ) + 1) ^ 2 *
      (G.support.card + hP3 G + G.support.card * ((N : ℝ) * N)) :=
    mul_le_mul hPc hc_le hc0 (by positivity)
  have hx1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have B : (G.support.card : ℝ) * (((N : ℝ) + 1) ^ 2 * (2 + N + 2 * (N * N))) ≤
      ((N : ℝ) + 1) ^ 2 * (((N : ℝ) + 1) ^ 2 * (2 * ((N : ℝ) + 1) ^ 2)) := by
    refine mul_le_mul hS (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
        (by positivity)
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have C : ((N : ℝ) + 1) ^ 2 * hP3 G ≤ ((N : ℝ) + 1) ^ 6 * hP3 G :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx1 (by norm_num)) hP0
  rw [h9] at hsum ⊢
  rw [h17] at hsum
  nlinarith [A, B, C, hsum, hP0]

end ExplicitBounds2.CurveHeights2.NSAevalOneEval
