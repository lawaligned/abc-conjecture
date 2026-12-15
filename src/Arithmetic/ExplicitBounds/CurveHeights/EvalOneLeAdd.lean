import Arithmetic.ExplicitBounds.CurveHeights.Value

noncomputable section
namespace ExplicitBounds2.CurveHeights2.NSAevalOneEval
open Arithmetic2
open D Polynomial

variable {F : Type} [Field F]

section Sec111
open Height AdmissibleAbsValues

private lemma eq_sub_sum_mem_range_div_pow {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N) (b : ℕ → K) {s : K}
    (hs : s ≠ 0)
    (h : s ^ N + ∑ l ∈ Finset.range N, b l * s ^ l = 0) :
    s = -∑ l ∈ Finset.range N, b l / s ^ (N - 1 - l) := by
  have hp : s ^ (N - 1) ≠ 0 := pow_ne_zero _ hs
  have key : (s + ∑ l ∈ Finset.range N, b l / s ^ (N - 1 - l)) * s ^ (N - 1) = 0 := by
    rw [add_mul, Finset.sum_mul, ← h]
    congr 1
    · rw [← pow_succ']
      congr 1
      omega
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hl' : l < N := Finset.mem_range.mp hl
      have hsplit : s ^ (N - 1) = s ^ (N - 1 - l) * s ^ l := by
        rw [← pow_add]
        congr 1
        omega
      rw [hsplit, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hs)]
  have h0 := (mul_eq_zero.mp key).resolve_right hp
  linear_combination h0

private lemma max_one_le_mul_prod_mem_range {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {N : ℕ} (hN : 1 ≤ N)
    (b : ℕ → K)
    {s : K} (h : s ^ N + ∑ l ∈ Finset.range N, b l * s ^ l = 0) {c : ℝ} (hc : 1 ≤ c)
    (hsum : ∀ x : ℕ → K,
      max (v (∑ l ∈ Finset.range N, x l)) 1 ≤ c * ∏ l ∈ Finset.range N, max (v (x l)) 1) :
    max (v s) 1 ≤ c * ∏ l ∈ Finset.range N, max (v (b l)) 1 := by
  have h1 : 1 ≤ ∏ l ∈ Finset.range N, max (v (b l)) 1 :=
      Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  rcases le_or_gt (v s) 1 with hs1 | hs1
  · rw [max_eq_right hs1]
    nlinarith
  have hs : s ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hs1
    linarith
  have fn94 : v s = v (∑ l ∈ Finset.range N, b l / s ^ (N - 1 - l)) := by
    conv_lhs => rw [eq_sub_sum_mem_range_div_pow hN b hs h]
    exact map_neg_eq_map v _
  rw [fn94]
  refine (hsum _).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun _ _ => zero_le_one.trans (le_max_right _ _)) fun l _ => ?_) (zero_le_one.trans hc))
  refine max_le_max ?_ le_rfl
  rw [map_div₀, map_pow]
  exact div_le_self (v.nonneg _) (one_le_pow₀ hs1.le)

open Finset Multiset in
private lemma mulHeight₁_le_pow_totalWeight_mul_prod_mem {K : Type*} [Field K] [AdmissibleAbsValues K] {N : ℕ} (hN : 1 ≤ N)
    (b : ℕ → K)
    {s : K} (h : s ^ N + ∑ l ∈ Finset.range N, b l * s ^ l = 0) :
    mulHeight₁ s ≤ (N : ℝ) ^ totalWeight K * ∏ l ∈ Finset.range N, mulHeight₁ (b l) := by
  have h6 : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hc : (1 : ℝ) ≤ N := by exact_mod_cast hN
  simp only [mulHeight₁_eq, totalWeight]
  rw [prod_mul_distrib, ← prod_replicate, ← map_const, ← finprod_prod_comm _ _ (by fun_prop),
    ← prod_map_prod, ← mul_assoc, ← prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact prod_map_nonneg fun _ h ↦ by positivity
  · exact prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun v _ ↦
      max_one_le_mul_prod_mem_range v hN b h hc fun x => by
        have := Finset.max_abv_sum_one_le v h6 x
        rwa [Finset.card_range] at this
  · exact finprod_le_finprod₀ (by fun_prop) (fun _ ↦ by grind) (by fun_prop) <| fun v ↦ by
      have := max_one_le_mul_prod_mem_range v.val hN b h le_rfl fun x => by
        rw [one_mul]
        exact Finset.max_abv_sum_one_le_of_isNonarchimedean (isNonarchimedean _ v.prop) _ x
      rwa [one_mul] at this

end Sec111

section Helpers
variable [NumberField F]
open NumberField Height

private lemma zero_le34 (x : F) : 0 ≤ AbcStatement2.ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma mul_le_add4 (x y : F) : AbcStatement2.ht (x * y) ≤ AbcStatement2.ht x + AbcStatement2.ht y := by
  unfold AbcStatement2.ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) (Nat.cast_nonneg _)

private lemma pow_eq_mul3 (x : F) (n : ℕ) : AbcStatement2.ht (x ^ n) = n * AbcStatement2.ht x := by
  unfold AbcStatement2.ht
  rw [logHeight₁_pow, mul_div_assoc]

private lemma sum_mem_le_log {α : Type*} (s : Finset α) (x : α → F) :
    AbcStatement2.ht (∑ a ∈ s, x a) ≤ Real.log s.card + ∑ a ∈ s, AbcStatement2.ht (x a) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have pdeg : ((totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h := logHeight₁_sum_le s x
  rw [pdeg] at h
  unfold AbcStatement2.ht
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

private lemma log_le6 (n : ℕ) : Real.log n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by exact_mod_cast hn)
    linarith

private lemma le_log_add_sum {N : ℕ} (hN : 1 ≤ N) (b : ℕ → F) {s : F}
    (h : s ^ N + ∑ l ∈ Finset.range N, b l * s ^ l = 0) :
    AbcStatement2.ht s ≤ Real.log N + ∑ l ∈ Finset.range N, AbcStatement2.ht (b l) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have pdeg : ((totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have hm := mulHeight₁_le_pow_totalWeight_mul_prod_mem hN b h
  have h8 : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ) ^ totalWeight F := pow_pos h8 _
  have h9 : 0 < ∏ l ∈ Finset.range N, mulHeight₁ (b l) :=
      Finset.prod_pos fun l _ => mulHeight₁_pos _
  have hl : logHeight₁ s ≤ (totalWeight F : ℝ) * Real.log N + ∑ l ∈ Finset.range N,
      logHeight₁ (b l) := by
    simp only [logHeight₁_eq_log_mulHeight₁]
    rw [← Real.log_pow, ← Real.log_prod (fun l _ => (mulHeight₁_pos _).ne'),
      ← Real.log_mul hpos.ne' h9.ne']
    exact Real.log_le_log (mulHeight₁_pos _) hm
  rw [pdeg] at hl
  unfold AbcStatement2.ht
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith [mul_comm (Real.log N) (Module.finrank ℚ F : ℝ)]

private lemma zero_le67 (P : mvPolynomialFinSection F) : 0 ≤ hP3 P :=
  Finset.sum_nonneg fun _ _ => zero_le34 _

private lemma eval_one_le_add {n N : ℕ} {P : mvPolynomialFinSection F} (hom : P.IsHomogeneous n) (hn : n ≤ N) (t : F) :
    AbcStatement2.ht (MvPolynomial.eval ![1, t] P) ≤
        ((N : ℝ) + 1) + hP3 P + ((N : ℝ) + 1) * N * AbcStatement2.ht t := by
  classical
  have hsum : ∀ m ∈ P.support, m 0 + m 1 = n := fun m hm => by
    have := hom.degree_eq_sum_deg_support hm
    rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum, Fin.sum_univ_two] at this
    exact this.symm
  have hcard : P.support.card ≤ N + 1 := by
    calc P.support.card ≤ (Finset.range (N + 1)).card :=
          Finset.card_le_card_of_injOn (fun m => m 1)
            (fun m hm => Finset.mem_coe.2 (Finset.mem_range.2
                (by have := hsum m hm; dsimp only; omega)))
            (fun m hm m' hm' he => by
              have h1 := hsum m hm
              have h2 := hsum m' hm'
              have h8 : m 1 = m' 1 := he
              exact Finsupp.ext (Fin.forall_fin_two.2 ⟨by omega, h8⟩))
      _ = N + 1 := Finset.card_range _
  have he : MvPolynomial.eval ![1, t] P = ∑ m ∈ P.support, P.coeff m * t ^ m 1 := by
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Fin.prod_univ_two]
  have x2 := zero_le34 t
  have arg18 : ∀ m ∈ P.support,
      AbcStatement2.ht (P.coeff m * t ^ m 1) ≤ AbcStatement2.ht (P.coeff m) + N * AbcStatement2.ht t := fun m hm => by
    refine (mul_le_add4 _ _).trans ?_
    rw [pow_eq_mul3]
    have hm1 : m 1 ≤ N := by
      have := hsum m hm
      omega
    have : (m 1 : ℝ) ≤ N := by exact_mod_cast hm1
    nlinarith
  rw [he]
  refine (sum_mem_le_log P.support _).trans ?_
  have hc : (P.support.card : ℝ) ≤ N + 1 := by exact_mod_cast hcard
  have h9 : 0 ≤ (N : ℝ) * AbcStatement2.ht t := mul_nonneg (Nat.cast_nonneg _) x2
  calc Real.log P.support.card + ∑ m ∈ P.support, AbcStatement2.ht (P.coeff m * t ^ m 1)
      ≤ P.support.card + ∑ m ∈ P.support, (AbcStatement2.ht (P.coeff m) + N * AbcStatement2.ht t) :=
        add_le_add (log_le6 _) (Finset.sum_le_sum arg18)
    _ = P.support.card + hP3 P + P.support.card * (N * AbcStatement2.ht t) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        simp only [hP3]
        ring
    _ ≤ ((N : ℝ) + 1) + hP3 P + ((N : ℝ) + 1) * N * AbcStatement2.ht t := by
        nlinarith

end Helpers

theorem le_add_one_mul_add [NumberField F] {N : ℕ} {G : (mvPolynomialFinSection F)[X]} (hF : Covec 1 N G) {s t : F}
    (h : value2 G 1 s t = 0) :
    AbcStatement2.ht s ≤ sumMemSupport6 G + (N + 1) ^ 3 * AbcStatement2.ht t + (N + 1) ^ 2 := by
  classical
  have hc : G.coeff N = 1 := by
    have := hF.monic.coeff_natDegree
    rwa [hF.deg] at this
  have h8 : s ^ N + ∑ l ∈ Finset.range N, MvPolynomial.eval ![1, t] (G.coeff l) * s ^ l = 0 := by
    have h' := h
    simp only [value2] at h'
    rw [Polynomial.eval₂_eq_sum_range, hF.deg, Finset.sum_range_succ, hc, map_one, one_mul] at h'
    rw [add_comm]
    exact h'
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp at h8
    · exact h0
  have h1 := le_log_add_sum hN (fun l => MvPolynomial.eval ![1, t] (G.coeff l)) h8
  have h9 : ∀ l ∈ Finset.range N, AbcStatement2.ht (MvPolynomial.eval ![1, t] (G.coeff l)) ≤
      ((N : ℝ) + 1) + hP3 (G.coeff l) + ((N : ℝ) + 1) * N * AbcStatement2.ht t := fun l hl =>
    eval_one_le_add (hF.hom l (Finset.mem_range.1 hl).le) (by omega) t
  have h10 := Finset.sum_le_sum h9
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_range,
    nsmul_eq_mul, nsmul_eq_mul] at h10
  have h11 : ∑ l ∈ Finset.range N, hP3 (G.coeff l) ≤ sumMemSupport6 G := by
    have h14 : ∑ l ∈ (Finset.range N).filter (· ∈ G.support), hP3 (G.coeff l) =
        ∑ l ∈ Finset.range N, hP3 (G.coeff l) :=
      Finset.sum_filter_of_ne fun l _ h6 => by
        by_contra hl
        rw [Polynomial.notMem_support_iff.1 hl] at h6
        exact h6 (by simp [hP3])
    rw [← h14]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => (Finset.mem_filter.1 hl).2)
      fun l _ _ => zero_le67 _
  have x3 := log_le6 N
  have x2 := zero_le34 t
  have h15 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h16 : (N : ℝ) * (((N : ℝ) + 1) * N * AbcStatement2.ht t) ≤ ((N : ℝ) + 1) ^ 3 * AbcStatement2.ht t := by
    have hk : (N : ℝ) * (((N : ℝ) + 1) * N) ≤ ((N : ℝ) + 1) ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right hk x2
    linarith
  have hconst : Real.log N + (N : ℝ) * ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
  linarith

end ExplicitBounds2.CurveHeights2.NSAevalOneEval
