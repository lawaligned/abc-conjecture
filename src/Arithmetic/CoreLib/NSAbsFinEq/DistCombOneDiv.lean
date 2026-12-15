module

public import Arithmetic.CoreLib.NSAbsFinEq.MetricSpaceZeroMulAction

@[expose] public section

open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq.NSDistCombOne

theorem dist_one_div_ge {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E'] [Module ℝ≥0 E']
    [MetricSpace B] [Convexity B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = Convexity.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = Convexity.mid (f' a) (f' b)) {e : ℝ} (j : ℕ) (w : ℕ → E)
    (w' : ℕ → E') (h : ∀ l < 2 ^ j, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w l))
      (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w' l)) ≤ e := by
  induction j generalizing w w' with
  | zero => simpa using h 0 Nat.one_pos
  | succ j ih =>
    have low := ih w w' fun l hl => h l (by omega)
    have high := ih (fun l => w (2 ^ j + l)) (fun l => w' (2 ^ j + l)) fun l hl => h _ (by omega)
    rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by omega, Finset.sum_range_add, Finset.sum_range_add, pow_succ', mul_smul,
      mul_smul, smul_add ((1 / 2 : ℝ≥0) ^ j), smul_add ((1 / 2 : ℝ≥0) ^ j), hf, hf']
    refine (Convexity.dist_geodPt_le_one_sub_mul_dist _ _ _ _ (by norm_num)).trans ?_
    linarith

theorem dist_one_div_ge_zero_pow_smul {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E'] [Module ℝ≥0 E']
    [MetricSpace B] [Convexity B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = Convexity.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = Convexity.mid (f' a) (f' b)) {e : ℝ} (j : ℕ) (w : Fin (2 ^ j) → E)
    (w' : Fin (2 ^ j) → E') (h : ∀ l, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l, w l)) (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l, w' l)) ≤ e := by
  have main := dist_one_div_ge hf hf' j (fun l => if hl : l < 2 ^ j then w ⟨l, hl⟩ else 0)
    (fun l => if hl : l < 2 ^ j then w' ⟨l, hl⟩ else 0) fun l hl => by simpa only [dite_eq_left hl] using h ⟨l, hl⟩
  simpa only [Finset.sum_range, Fin.is_lt, dite_eq_left, Fin.eta] using main

variable {X : Type*} [MetricSpaceZeroMulAction X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : CombImpGe X ι Γ)

theorem nrm_comb_sum_pow {κ : Type*} [Fintype κ] (b : κ → ι → ℝ≥0)
    (neImpImp : Pairwise fun k l => inner_ (c.comb (b k)) (c.comb (b l)) = 0) :
    nrm (c.comb (∑ k, b k)) ^ 2 = ∑ k, nrm (c.comb (b k)) ^ 2 := by
  have lin : ∀ a, inner_ (c.comb (∑ k, b k)) (c.comb a) = ∑ k, inner_ (c.comb (b k)) (c.comb a) := fun a => by
    simpa using c.inner__comb_sum_smul 1 b a
  rw [MetricSpaceZeroMulAction.nrm_pow_eq, lin]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MetricSpaceZeroMulAction.inner__eq_inner_, lin, MetricSpaceZeroMulAction.nrm_pow_eq]
  exact Finset.sum_eq_single k (fun l _ hl => neImpImp hl) fun hk => absurd (Finset.mem_univ k) hk

theorem dist_comb_one_div (j : ℕ) (a : ι → ℝ≥0) (b : Fin (2 ^ j) → ι → ℝ≥0) {N : ℝ}
    (hN : ∀ l, nrm (c.comb (b l)) ≤ N) (neImpImp : Pairwise fun k l => inner_ (c.comb (b k)) (c.comb (b l)) = 0) :
    dist (c.comb a) (c.comb ((1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l))) ≤ √((1 / 2) ^ j * N ^ 2) := by
  have one : (1 / 2 : ℝ≥0) ^ j * ((2 ^ j : ℕ) : ℝ≥0) = 1 := by
    rw [Nat.cast_pow, ← mul_pow]
    norm_num
  have split : (1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l) = a + (1 / 2 : ℝ≥0) ^ j • ∑ l, b l := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ≥0, ← mul_smul, one, one_smul]
  have sum : nrm (c.comb (∑ l, b l)) ^ 2 ≤ 2 ^ j * N ^ 2 := by
    rw [nrm_comb_sum_pow c b neImpImp]
    refine (Finset.sum_le_sum fun l _ => pow_le_pow_left₀ dist_nonneg (hN l) 2).trans_eq ?_
    simp
  rw [split, c.add_eq_add, c.smulEq2]
  refine (MetricSpaceZeroMulAction.dist_le_nrm _ _).trans (Real.le_sqrt_of_sq_le ?_)
  rw [MetricSpaceZeroMulAction.nrm_smul_eq_mul_nrm, mul_pow]
  refine (mul_le_mul_of_nonneg_left sum (sq_nonneg _)).trans_eq ?_
  push_cast
  rw [one_div, inv_pow]
  field_simp

end CoreLib.NSAbsFinEq.NSDistCombOne
