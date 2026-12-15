module

public import Arithmetic.CoreLib.ConvexityImports

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSOneAndImp
open MetricCone Convexity

section Space
variable {X : Type} [MetricSpace X] [Convexity X]

theorem proj_closure_mem {D L : Set X} (hC : IsClosedConvex (closure D)) (hL : IsClosed L) (u : X)
    (h : ∀ y ∈ D, ∃ y' ∈ D, y' ∈ L ∧ dist u y' ≤ dist u y) : proj (closure D) u ∈ L := by
  obtain ⟨hp, angle⟩ := proj_mem_and_mem_dist_proj_pow hC u
  set p := proj (closure D) u
  obtain ⟨y, hy, lim⟩ := mem_closure_iff_seq_limit.1 hp
  choose y' hD hL' imp2 using fun n => h (y n) (hy n)
  have small : Tendsto (fun n => √(dist u (y n) ^ 2 - dist u p ^ 2)) atTop (𝓝 0) := by
    have := (((tendsto_const_nhds (x := u)).dist lim).pow 2).sub_const (dist u p ^ 2) |>.sqrt
    simpa using this
  refine hL.mem_of_tendsto (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) ?_ small))
    (.of_forall hL')
  intro n
  refine Real.le_sqrt_of_sq_le ?_
  have h₁ := angle _ (subset_closure (hD n))
  have h₂ := pow_le_pow_left₀ dist_nonneg (imp2 n) 2
  rw [dist_comm (y' n)]
  linarith
end Space

variable {X : Type} [MetricSpace X] [MetricCone X] [Convexity X]

theorem dist_proj_pow_eq {K : Set X} (h : IsClosedConvex K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    dist z (proj K z) ^ 2 = nrm z ^ 2 - nrm (proj K z) ^ 2 := by
  rw [dist_pow_eq_pow_add, (inner__proj_eq_nrm_proj_pow_and h hs z).1]; ring

theorem foldr_zero_mem {K : Set X} (h0 : (0 : X) ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) {l : List X}
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact h0
  | cons a l ih => exact hb _ (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))

theorem foldr_zero_eq_foldr {K : Set X} (h : ZeroMemSmulGeZero K) {l l' : List X} (e : l.Perm l') (hl : ∀ x ∈ l, x ∈ K) :
    l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  induction e with
  | nil => rfl
  | cons a _ ih => simp only [List.foldr_cons, ih fun x hx => hl x (by simp [hx])]
  | swap a b l =>
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have hr := foldr_zero_mem h.zero h.box fun x (hx : x ∈ l) => hl x (by simp [hx])
    simp only [List.foldr_cons]
    rw [← h.eq520 hb ha hr, ← h.eq520 ha hb hr, eq70 a b]
  | trans e₁ _ ih₁ ih₂ => exact (ih₁ hl).trans (ih₂ fun x hx => hl x (e₁.mem_iff.2 hx))

def Pred24 (x : ℕ → X) (p : X) : Prop := ∀ N i, ∃ K : Set X, IsClosedConvex K ∧ (∀ (a : ℝ≥0), ∀ y ∈ K, a • y ∈ K) ∧
  (∀ j ≤ N, j ≠ i → x j ∈ K) ∧ proj K (x i) = p

variable {x : ℕ → X} {p : X} {r : ℝ}

theorem Pred24.dist_le4 (h : Pred24 x p) (hr : ∀ i, nrm (x i) ≤ r) (i : ℕ) : dist (x i) p ≤ r := by
  obtain ⟨K, hK, hs, -, e⟩ := h 0 i
  obtain ⟨y, hy⟩ := hK.ne
  exact e ▸ (dist_proj_le_dist hK (x i) (by simpa using hs 0 y hy)).trans (hr i)

theorem Pred24.average (h : Pred24 x p) (hr : ∀ i, nrm (x i) ≤ r) (n : ℕ) :
    dist (absZeroEq7 x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  refine dist_absZero_pow_le n (fun i _ => h.dist_le4 hr i) fun i _ => ?_
  obtain ⟨K, hK, -, hx, e⟩ := h i (i + 1)
  have := (proj_mem_and_mem_dist_proj_pow hK (x (i + 1))).2 _ (absZero_mem hK.convex i fun j hj => hx j hj (by omega))
  rw [e] at this
  rw [dist_comm _ p, dist_comm p (x _), dist_comm _ (x _)]
  linarith

variable [Nonempty X]

private theorem add_le_add11 (N : ℕ) : (∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ)) ∧
    ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 :=
  ⟨fun _ _ => by positivity, by simp; field_simp⟩

private theorem Pred24.inner__structureEq_range_add (h : Pred24 x p) (hr : ∀ i, nrm (x i) ≤ r) (N : ℕ) {i : ℕ} (hi : i ≤ N) :
    inner_ (x i) (structureEqMemDecidableEq (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) ≤
      inner_ p (structureEqMemDecidableEq (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) + 2 * r ^ 2 / (N + 1) := by
  obtain ⟨w₀, w₁⟩ := add_le_add11 N
  obtain ⟨K, hK, hs, hx, e⟩ := h N i
  have hp : p ∈ K := e ▸ proj_mem hK _
  set β := structureEqMemDecidableEq (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  set β' := structureEqMemDecidableEq (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (Function.update x i p)
  have mem : β' ∈ K := structureEq_mem _ _ _ w₀ w₁ hK fun j hj => by
    by_cases hji : j = i
    · simpa [hji] using hp
    · simpa [hji] using hx j (by simpa [Nat.lt_succ_iff] using hj) hji
  have imp2 : dist β β' ≤ r / (N + 1) := by
    refine (dist_structureEq_le_sum_mem_mul_dist _ _ _ w₀ w₁ _).trans ?_
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (by simp; omega), Function.update_self, mul_comm,
      mul_one_div]
    gcongr
    exact h.dist_le4 hr i
  have h6 : nrm p ≤ r := by
    have h₁ := dist_proj_pow_eq hK hs (x i)
    rw [e] at h₁
    exact (le_of_sq_le_sq (by nlinarith [sq_nonneg (dist (x i) p)]) (zero_le_nrm _)).trans (hr i)
  have r₀ : 0 ≤ r := (zero_le_nrm _).trans h6
  have h₁ := (inner__proj_eq_nrm_proj_pow_and hK hs (x i)).2 _ mem
  have h₂ := (inner__sub_inner__le_nrm_mul_dist (x i) β β').trans (mul_le_mul (hr i) imp2 dist_nonneg r₀)
  have h₃ := (inner__sub_inner__le_nrm_mul_dist p β' β).trans (mul_le_mul h6 (dist_comm β β' ▸ imp2) dist_nonneg r₀)
  rw [e] at h₁
  have : 2 * r ^ 2 / (N + 1) = r * (r / (N + 1)) + r * (r / (N + 1)) := by ring
  linarith

theorem Pred24.dist_structureEq_range_add (h : Pred24 x p) (hr : ∀ i, nrm (x i) ≤ r) (N : ℕ) :
    dist (structureEqMemDecidableEq (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) p ^ 2 ≤ 2 * r ^ 2 / (N + 1) := by
  obtain ⟨w₀, w₁⟩ := add_le_add11 N
  obtain ⟨low, self⟩ := sum_mem_mul_inner__le_inner__structureEq _ _ x w₀ w₁
  have const : ∀ c : ℝ, ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * c = c := fun c => by
    rw [← Finset.sum_mul, w₁, one_mul]
  set β := structureEqMemDecidableEq (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  have h₁ : nrm β ^ 2 ≤ inner_ p β + 2 * r ^ 2 / (N + 1) := by
    rw [← self, ← const (inner_ p β + _)]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (h.inner__structureEq_range_add hr N (by simpa [Nat.lt_succ_iff] using hi)) (w₀ i hi)
  have h₂ : nrm p ^ 2 ≤ inner_ β p := by
    refine le_trans (le_of_eq ?_) (low p)
    rw [← const (nrm p ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨K, hK, hs, -, e⟩ := h N i
    rw [← e, (inner__proj_eq_nrm_proj_pow_and hK hs (x i)).1]
  rw [dist_pow_eq_pow_add, inner__eq_inner_ p β] at *
  linarith

theorem Pred24.tendsto_eq_gt_structureEq (h : Pred24 x p) (hr : ∀ i, nrm (x i) ≤ r) :
    Tendsto (fun N : ℕ => structureEqMemDecidableEq (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) atTop (𝓝 p) := by
  have small : Tendsto (fun N : ℕ => √(2 * r ^ 2 / (N + 1))) atTop (𝓝 0) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * r ^ 2)).sqrt
    simpa [div_eq_mul_inv] using this
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun N => Real.le_sqrt_of_sq_le (h.dist_structureEq_range_add hr N)) small)

end CoreLib.ModP.NSOneAndImp
