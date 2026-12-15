import Mathlib

noncomputable section

namespace ExplicitBounds2

open Polynomial

section
variable {R : Type} [CommRing R]

def aevalOne : MvPolynomial (Fin 2) R →+* R[X] :=
  MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X]

private theorem weight_one_eq_zero (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

theorem add_eq5 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) : m 0 + m 1 = n :=
  weight_one_eq_zero m ▸ hP (MvPolynomial.mem_support_iff.1 hm)

private theorem coeff_eq_zero6 {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) {m : Fin 2 →₀ ℕ} (hm : m 0 + m 1 ≠ n) : P.coeff m = 0 :=
  MvPolynomial.notMem_support_iff.1 fun h ↦ hm (add_eq5 hP h)

private theorem eq161 {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) {m m' : Fin 2 →₀ ℕ} (hm : m 0 + m 1 = n) (hm' : m' ∈ P.support)
    (i : Fin 2) (h : m' i = m i) : m' = m := by
  have := add_eq5 hP hm'
  ext j
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

end

section

theorem card_le_add_one2 {K : Type} [Field K] {c : MvPolynomial (Fin 2) K}
    {n : ℕ} (hc : c.IsHomogeneous n) : c.support.card ≤ n + 1 := by
  simpa using Finset.card_le_card_of_injOn (fun m ↦ m 1) (t := Finset.range (n + 1))
    (fun m hm ↦ by have := add_eq5 hc hm; simp; omega)
    fun m hm m' hm' h ↦ eq161 hc (add_eq5 hc hm') hm 1 h

end

section
variable {R : Type} [CommRing R]

theorem aevalOne_coeff_eq (P : MvPolynomial (Fin 2) R) (k : ℕ) :
    (aevalOne P).coeff k = ∑ m ∈ P.support, if k = m 1 then P.coeff m else 0 := by
  simp [aevalOne, MvPolynomial.eval₂_eq', Fin.prod_univ_two]

theorem aevalOne_coeff_one_eq {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = n) :
    (aevalOne P).coeff (m 1) = P.coeff m := by
  rw [aevalOne_coeff_eq, Finset.sum_eq_single m
    (fun b hb x2 ↦ ite_eq_right fun h ↦ x2 (eq161 hP hm hb 1 h.symm))
    (fun h ↦ by simpa using h), ite_eq_left rfl]

theorem aevalOne_coeff_eq_coeff {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (k : ℕ) : ∃ m, (aevalOne P).coeff k = P.coeff m := by
  refine ⟨Finsupp.single 0 (n - k) + Finsupp.single 1 k, ?_⟩
  by_cases hk : k ≤ n
  · have h := aevalOne_coeff_one_eq hP (Finsupp.single 0 (n - k) +
      Finsupp.single 1 k) (by simp [-Finsupp.single_tsub]; omega)
    rwa [show (Finsupp.single 0 (n - k) + Finsupp.single 1 k : Fin 2 →₀ ℕ) 1 = k by simp] at h
  · rw [aevalOne_coeff_eq, coeff_eq_zero6 hP (by simp [-Finsupp.single_tsub]; omega)]
    refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun h ↦ ?_
    have := add_eq5 hP hb
    omega

theorem eq268 {P Q : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (hQ : Q.IsHomogeneous n) (h : aevalOne P = aevalOne Q) : P = Q := by
  ext m
  by_cases hm : m 0 + m 1 = n
  · rw [← aevalOne_coeff_one_eq hP m hm,
      ← aevalOne_coeff_one_eq hQ m hm, h]
  · rw [coeff_eq_zero6 hP hm, coeff_eq_zero6 hQ hm]

theorem eval_zero_one_eq_aevalOne_coeff {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) :
    MvPolynomial.eval ![0, 1] P = (aevalOne P).coeff n := by
  rw [MvPolynomial.eval_eq', aevalOne_coeff_eq]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have := add_eq5 hP hm
  by_cases h0 : m 0 = 0 <;> simp [Fin.prod_univ_two, h0] <;> omega

theorem aevalOne_natDegree_le_totalDegree (P : MvPolynomial (Fin 2) R) :
    (aevalOne P).natDegree ≤ P.totalDegree := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
  rw [aevalOne_coeff_eq]
  refine Finset.sum_eq_zero fun m hm ↦ ite_eq_right fun h ↦ ?_
  have := MvPolynomial.le_totalDegree hm
  simp [Finsupp.sum_fintype, Fin.sum_univ_two] at this
  omega

theorem aevalOne_map_eq_aevalOne_map {S : Type} [CommRing S] (f : R →+* S) (P : MvPolynomial (Fin 2) R) :
    (aevalOne P).map f = aevalOne (MvPolynomial.map f P) := by
  refine RingHom.congr_fun (f := (mapRingHom f).comp aevalOne)
    (g := aevalOne.comp (MvPolynomial.map f)) (MvPolynomial.ringHom_ext
    (fun r ↦ by simp [aevalOne]) fun i ↦ by fin_cases i <;> simp [aevalOne]) P

end

section
variable {K : Type} [Field K]

theorem totalDegree_le_aevalOne_natDegree {Δ h : MvPolynomial (Fin 2) K} {n : ℕ}
    (hΔ : Δ.IsHomogeneous n) (h9 : MvPolynomial.eval ![0, 1] Δ ≠ 0) (hh : h ∣ Δ) :
    h.totalDegree ≤ (aevalOne h).natDegree := by
  obtain ⟨q, rfl⟩ := hh
  rw [eval_zero_one_eq_aevalOne_coeff hΔ] at h9
  have h6 : h * q ≠ 0 := by rintro h0; simp [h0] at h9
  have h8 : (aevalOne (h * q)).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero ((aevalOne_natDegree_le_totalDegree _).trans hΔ.totalDegree_le)
      h9
  have h10 := hΔ.totalDegree h6
  have hne' : aevalOne (h * q) ≠ 0 := by rintro h0; simp [h0] at h9
  rw [MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul h6)
    (right_ne_zero_of_mul h6)] at h10
  rw [map_mul] at h8 hne'
  rw [natDegree_mul (left_ne_zero_of_mul hne') (right_ne_zero_of_mul hne')] at h8
  have := aevalOne_natDegree_le_totalDegree h
  have := aevalOne_natDegree_le_totalDegree q
  omega

def sumMem (k : ℕ) (g : K[X]) : MvPolynomial (Fin 2) K :=
  ∑ i ∈ Finset.range (k + 1), MvPolynomial.C (g.coeff i) * MvPolynomial.X 0 ^ (k - i) *
    MvPolynomial.X 1 ^ i

theorem sumMem_isHomogeneous (k : ℕ) (g : K[X]) : (sumMem k g).IsHomogeneous k := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi ↦ ?_
  have : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  convert ((MvPolynomial.isHomogeneous_C (Fin 2) (g.coeff i)).mul
    (MvPolynomial.isHomogeneous_X_pow 0 (k - i))).mul (MvPolynomial.isHomogeneous_X_pow 1 i) using 1
  omega

theorem aevalOne_sumMem_eq {k : ℕ} {g : K[X]} (hg : g.natDegree ≤ k) :
    aevalOne (sumMem k g) = g := by
  rw [sumMem, map_sum]
  conv_rhs => rw [g.as_sum_range' (k + 1) (Nat.lt_succ_of_le hg)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [aevalOne, C_mul_X_pow_eq_monomial]

theorem sumMem_natDegree_dvd {P : MvPolynomial (Fin 2) K} {n : ℕ} (hP : P.IsHomogeneous n) {g : K[X]}
    (hg : g ∣ aevalOne P) : sumMem g.natDegree g ∣ P := by
  obtain ⟨r, hr⟩ := hg
  by_cases h0 : aevalOne P = 0
  · rw [eq268 hP (MvPolynomial.isHomogeneous_zero _ _ n) (by simp [h0])]
    exact dvd_zero _
  have h8 : g.natDegree + r.natDegree ≤ n := by
    rw [← natDegree_mul (by rintro rfl; simp_all) (by rintro rfl; simp_all), ← hr]
    exact (aevalOne_natDegree_le_totalDegree P).trans hP.totalDegree_le
  refine ⟨MvPolynomial.X 0 ^ (n - g.natDegree - r.natDegree) * sumMem r.natDegree r,
    eq268 hP ?_ ?_⟩
  · convert (sumMem_isHomogeneous _ g).mul ((MvPolynomial.isHomogeneous_X_pow 0 _).mul
      (sumMem_isHomogeneous _ r)) using 1
    omega
  · rw [map_mul, map_mul, map_pow, aevalOne_sumMem_eq le_rfl, aevalOne_sumMem_eq le_rfl,
      hr]
    simp [aevalOne]

theorem gcd_aevalOne_natDegree_add [DecidableEq K] {Δ Φ : MvPolynomial (Fin 2) K} {D e c μ : ℕ}
    (hΔ : Δ.IsHomogeneous D) (hΦ : Φ.IsHomogeneous e)
    (hR : ∀ h : MvPolynomial (Fin 2) K, h ∣ Δ → h ∣ Φ → h.totalDegree + c < μ)
    (h6 : aevalOne Δ ≠ 0) :
    (gcd (aevalOne Φ) (aevalOne Δ)).natDegree + c < μ := by
  set g := gcd (aevalOne Φ) (aevalOne Δ)
  have hg0 : g ≠ 0 := fun h ↦ h6 ((gcd_eq_zero_iff _ _).1 h).2
  have hne' : sumMem g.natDegree g ≠ 0 := fun h ↦ hg0 <| by
    rw [← aevalOne_sumMem_eq (le_refl g.natDegree), h, map_zero]
  have := hR _ (sumMem_natDegree_dvd hΔ (gcd_dvd_right _ _)) (sumMem_natDegree_dvd hΦ (gcd_dvd_left _ _))
  rwa [(sumMem_isHomogeneous g.natDegree g).totalDegree hne'] at this

end

section

theorem isHomogeneous {R S ι : Type} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : Function.Injective f) {φ : MvPolynomial ι R} {n : ℕ}
    (h : (MvPolynomial.map f φ).IsHomogeneous n) : φ.IsHomogeneous n :=
  h.of_map hf

end

section

theorem eval_mul_eq_pow_mul_eval {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (μ x z : R) :
    MvPolynomial.eval ![μ * x, μ * z] p = μ ^ n * MvPolynomial.eval ![x, z] p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [← add_eq5 hp he]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, pow_add]
  ring

theorem pderiv_isHomogeneous_sub_one {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (i : Fin 2) : (MvPolynomial.pderiv i p).IsHomogeneous (n - 1) :=
  hp.pderiv

end

section
variable {R : Type} [CommRing R]

private theorem aeval_one_fin_imp_eq_aevalOne (p : MvPolynomial (Fin 2) R) :
    MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p = aevalOne p :=
  rfl

theorem aeval_one_fin_imp_coeff_eq_sum (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e ↦ e 1 = k), p.coeff e := by
  simp_rw [aeval_one_fin_imp_eq_aevalOne, aevalOne_coeff_eq, Finset.sum_filter, eq_comm]

theorem aeval_one_fin_imp (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e ↦ e 0 = k), p.coeff e := by
  simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two, Finset.sum_filter,
    eq_comm]

theorem eq237 {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) {e e' : Fin 2 →₀ ℕ} (he : e ∈ p.support) (h9 : e' ∈ p.support)
    (i : Fin 2) (h : e i = e' i) : e = e' :=
  eq161 hp (add_eq5 hp h9) he i h

theorem sum_mem_filter_eq_coeff_eq_coeff {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    {e : Fin 2 →₀ ℕ} (he : e ∈ p.support) (i : Fin 2) :
    ∑ e' ∈ p.support.filter (fun e' ↦ e' i = e i), p.coeff e' = p.coeff e :=
  Finset.sum_eq_single_of_mem e (Finset.mem_filter.2 ⟨he, rfl⟩) fun _ hb hbe ↦
    absurd (eq237 hp (Finset.mem_filter.1 hb).1 he i
      (Finset.mem_filter.1 hb).2) hbe

theorem aeval_one_fin_imp_coeff_eq_zero {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = 0 ∨
      ∃ e, (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = p.coeff e :=
  Or.inr (aevalOne_coeff_eq_coeff hp k)

theorem aeval_one_fin_imp_coeff_eq_coeff {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff n = p.coeff (Finsupp.single 1 n) := by
  have h := aevalOne_coeff_one_eq hp (Finsupp.single 1 n) (by simp)
  rwa [Finsupp.single_eq_same] at h

theorem aeval_one_fin_imp_ne_zero {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    (h0 : p ≠ 0) : MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p ≠ 0 := by
  obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.1 h0
  intro hq
  have h := congrArg (coeff · (e 0)) hq
  simp only [coeff_zero, aeval_one_fin_imp,
    sum_mem_filter_eq_coeff_eq_coeff hp (MvPolynomial.mem_support_iff.2 he) 0] at h
  exact he h

theorem aeval_one_fin_imp_natDegree_le {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
  rw [aeval_one_fin_imp]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [Finset.mem_filter] at he
  have := add_eq5 hp he.1
  omega

end

section

theorem aeval_one_fin_imp_eval_eq_eval {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) (x : K) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → K[X]) p).eval x = MvPolynomial.eval ![x, 1] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

theorem aeval_one_fin_imp_eq_eval_one {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (p : MvPolynomial (Fin 2) R) (x : S) :
    Polynomial.aeval x (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p) =
      MvPolynomial.eval ![1, x] (MvPolynomial.map (algebraMap R S) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

end

end ExplicitBounds2
