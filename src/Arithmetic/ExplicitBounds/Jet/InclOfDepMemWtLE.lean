import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff
import Arithmetic.CoreLib.JetTheory.InclOfDepMemWtEq
import Arithmetic.CoreLib.JetTheory.TheoremVarTDep

noncomputable section

namespace ExplicitBounds2.Jet

open CoreLib.JetTheory.Jet MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

omit [Fact p.Prime] in
theorem wdeg_eq_sum_mem_support_mul_one (ω : ι → ℝ) (a : Mon dep) :
    wdeg p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * varWt p v) := by
  simp only [wdeg, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

theorem mem_wtLE_dep3 {x y : ℝ} {Q : Alg K dep} (hQ : Q ∈ wtLE p dep K ω x) (h : x ≤ y) :
    Q ∈ wtLE p dep K ω y :=
  mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 hQ a ha).trans h

theorem wtLE2 {x y : ℝ} (h : x ≤ y) : wtLE p dep K ω x ≤ wtLE p dep K ω y :=
  fun _ hQ => mem_wtLE_dep3 hQ h

theorem one_alg_mem_wtLE_zero : (1 : Alg K dep) ∈ wtLE p dep K ω 0 := by
  simpa using pow_mem_wtLE_dep (Submodule.zero_mem (wtLE p dep K ω 0)) 0

theorem wtLE_mul_wtLE_le_wtLE2 (x y : ℝ) :
    wtLE p dep K ω x * wtLE p dep K ω y ≤ wtLE p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_wtLE_dep_add ha hb

theorem prod_mem_wtLE_dep_sum_mem {α : Type} (S : Finset α) (f : α → Alg K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ wtLE p dep K ω (c i)) : ∏ i ∈ S, f i ∈ wtLE p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_alg_mem_wtLE_zero
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_wtLE_dep_add (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mem_mul_wtLE_dep5 (M : Submodule K (Alg K dep)) {x y : ℝ} {P : Alg K dep}
    (hP : P ∈ M * wtLE p dep K ω x) (h : x ≤ y) : P ∈ M * wtLE p dep K ω y :=
  mul_le_mul' le_rfl (wtLE2 h) hP

theorem mem_mul_wtLE_dep_zero (M : Submodule K (Alg K dep)) {P : Alg K dep} (hP : P ∈ M) :
    P ∈ M * wtLE p dep K ω 0 :=
  mul_one P ▸ Submodule.mul_mem_mul hP one_alg_mem_wtLE_zero

theorem mul_mem_mul_wtLE_dep_add2 (M : Submodule K (Alg K dep)) {x y : ℝ} {P Q : Alg K dep}
    (hP : P ∈ M * wtLE p dep K ω x) (hQ : Q ∈ wtLE p dep K ω y) :
    P * Q ∈ M * wtLE p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * wtLE p dep K ω x * wtLE p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mul_le_mul' le_rfl (wtLE_mul_wtLE_le_wtLE2 x y) h1

theorem mul_mem_mul_wtLE_dep_add3 (M : Submodule K (Alg K dep)) {x y : ℝ} {P Q : Alg K dep}
    (hP : P ∈ wtLE p dep K ω x) (hQ : Q ∈ M * wtLE p dep K ω y) :
    P * Q ∈ M * wtLE p dep K ω (y + x) := by
  rw [mul_comm P Q]
  exact mul_mem_mul_wtLE_dep_add2 M hQ hP

theorem mul_mem_mul_wtLE_dep_add (A B : Submodule K (Alg K dep)) {x y : ℝ} {P Q : Alg K dep}
    (hP : P ∈ A * wtLE p dep K ω x) (hQ : Q ∈ B * wtLE p dep K ω y) :
    P * Q ∈ (A * B) * wtLE p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * wtLE p dep K ω x * (B * wtLE p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mul_le_mul' le_rfl (wtLE_mul_wtLE_le_wtLE2 x y) h1

theorem prod_mem_le_wtLE {α : Type} (M : Submodule K (Alg K dep))
    (A : α → Submodule K (Alg K dep)) (y : α → Alg K dep) {a b c e β : ℝ} (h6 : e + a ≤ β)
    (h8 : b ≤ β) (h9 : c ≤ β) (hA : ∀ i, A i ≤ wtLE p dep K ω e)
    (hy : ∀ i, y i ∈ A i * wtLE p dep K ω a ⊔ M * wtLE p dep K ω b)
    (hc : ∀ i, y i ∈ wtLE p dep K ω c) (S : Finset α) :
    (∏ i ∈ S, A i ≤ wtLE p dep K ω (S.card * e)) ∧
      ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * wtLE p dep K ω (S.card * a) ⊔
        M * wtLE p dep K ω (S.card * β) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ⟨Submodule.one_le.2 one_alg_mem_wtLE_zero,
      Submodule.mem_sup_left (mem_mul_wtLE_dep_zero 1 (Submodule.one_le.1 le_rfl))⟩
  | insert j S hj ih =>
    obtain ⟨x2, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨(mul_le_mul' (hA j) x2).trans ((wtLE_mul_wtLE_le_wtLE2 _ _).trans (wtLE2 ?_)), ?_⟩
    · push_cast
      linarith
    obtain ⟨x1, hx1, field104, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨oneLe2, hy1, y2, hy2, h10⟩ := Submodule.mem_sup.1 (hy j)
    have h11 : x1 ∈ wtLE p dep K ω (S.card * e + S.card * a) :=
      (mul_le_mul' x2 le_rfl).trans (wtLE_mul_wtLE_le_wtLE2 _ _) hx1
    have e1 : y j * (x1 + field104) = oneLe2 * x1 + y2 * x1 + y j * field104 := by rw [← h10]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
      (Submodule.mem_sup_right ?_)
    · exact mem_mul_wtLE_dep5 _ (mul_mem_mul_wtLE_dep_add _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_mul_wtLE_dep5 _ (mul_mem_mul_wtLE_dep_add2 M hy2 h11)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left h6 hn])
    · exact mem_mul_wtLE_dep5 _ (mul_mem_mul_wtLE_dep_add3 M (hc j) hx2) (by push_cast; nlinarith)

private theorem aeval_monomial_eq_smul (U : Fin 2 → Alg K dep) (s : Fin 2 →₀ ℕ) (c : K) :
    aeval U (monomial s c) = c • (U 0 ^ s 0 * U 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two,
    Algebra.smul_def]

private theorem zero_add_one_le2 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.totalDegree ≤ δ)
    {s : Fin 2 →₀ ℕ} (hs : s ∈ h.support) : s 0 + s 1 ≤ δ := by
  have := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two] at this
  omega

private theorem pow_sub_pow_mem_mul_wtLE_dep (M : Submodule K (Alg K dep)) {e : ℝ} (he : 0 ≤ e) {u u' : Alg K dep}
    (hu : u ∈ wtLE p dep K ω e) (hu' : u' ∈ wtLE p dep K ω e) (hd : u - u' ∈ M * wtLE p dep K ω 0)
    (n : ℕ) : u ^ n - u' ^ n ∈ M * wtLE p dep K ω (n * e) := by
  have hs : ∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i) ∈ wtLE p dep K ω (n * e) := by
    refine Submodule.sum_mem _ fun i hi => mem_wtLE_dep3 (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep hu i) (pow_mem_wtLE_dep hu' _)) ?_
    have h1 : ((i : ℕ) : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
      have := Finset.mem_range.1 hi
      exact_mod_cast (by omega : i + (n - 1 - i) ≤ n)
    nlinarith [mul_le_mul_of_nonneg_right h1 he]
  rw [← geom_sum₂_mul, mul_comm _ (u - u')]
  simpa using mul_mem_mul_wtLE_dep_add2 M hd hs

theorem aeval_mem_wtLE_dep_mul {e : ℝ} (he : 0 ≤ e) (U : Fin 2 → Alg K dep)
    (hU : ∀ i, U i ∈ wtLE p dep K ω e) (h : MvPolynomial (Fin 2) K) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) : aeval U h ∈ wtLE p dep K ω (δ * e) := by
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial_eq_smul]
  refine Submodule.smul_mem _ _ (mem_wtLE_dep3 (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep (hU 0) _) (pow_mem_wtLE_dep (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast zero_add_one_le2 hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem aeval_sub_aeval_mem_mul_wtLE_dep (M : Submodule K (Alg K dep)) {e : ℝ} (he : 0 ≤ e)
    (U U' : Fin 2 → Alg K dep) (hU : ∀ i, U i ∈ wtLE p dep K ω e) (hU' : ∀ i, U' i ∈ wtLE p dep K ω e)
    (hd : ∀ i, U i - U' i ∈ M * wtLE p dep K ω 0) (h : MvPolynomial (Fin 2) K) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) : aeval U h - aeval U' h ∈ M * wtLE p dep K ω (δ * e) := by
  rw [h.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial_eq_smul, aeval_monomial_eq_smul, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  rw [show U 0 ^ s 0 * U 1 ^ s 1 - U' 0 ^ s 0 * U' 1 ^ s 1 =
      (U 0 ^ s 0 - U' 0 ^ s 0) * U 1 ^ s 1 + U' 0 ^ s 0 * (U 1 ^ s 1 - U' 1 ^ s 1) by ring]
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast zero_add_one_le2 hh hs
  refine add_mem (mem_mul_wtLE_dep5 M (mul_mem_mul_wtLE_dep_add2 M
      (pow_sub_pow_mem_mul_wtLE_dep M he (hU 0) (hU' 0) (hd 0) _) (pow_mem_wtLE_dep (hU 1) _)) ?_)
    (mem_mul_wtLE_dep5 M (mul_mem_mul_wtLE_dep_add3 M (pow_mem_wtLE_dep (hU' 0) _)
      (pow_sub_pow_mem_mul_wtLE_dep M he (hU 1) (hU' 1) (hd 1) _)) ?_) <;>
    nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem mem_wtLE_dep_mul {σ : Type} (φ : MvPolynomial σ K →ₐ[K] Alg K dep) {M : ℝ}
    (hX : ∀ i, φ (X i) ∈ wtLE p dep K ω M) {f : MvPolynomial σ K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) : φ f ∈ wtLE p dep K ω (δ * M) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have h6 : ∑ i ∈ a.support, (a i : ℝ) = δ := by
    have h1 := hf (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Pi.one_apply, mul_one] at h1
    exact_mod_cast h1
  rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, ← h6, Finset.sum_mul]
  exact Submodule.smul_mem _ _
    (prod_mem_wtLE_dep_sum_mem _ _ _ fun i _ => by rw [map_pow]; exact pow_mem_wtLE_dep (hX i) _)

private theorem inclOf_eq_gt_add_one_mem_wtLE3 {l : ι} (hl : 1 ≤ dep l) : inclOf p dep K (X l) ∈ wtLE p dep K 1 1 := by
  rw [inclOf, aeval_X, NSEq13.genPt_dep_coeff_eq hl, X_pow_eq_monomial]
  refine mem_wtLE_dep_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), wdeg, Finsupp.weight_single,
    nsmul_eq_mul]
  obtain ⟨k, hk⟩ : ∃ k, dep l = k + 1 := ⟨dep l - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [varWt, NSEq13.theoremVarTDep, Pi.one_apply, one_mul, hk, Nat.add_sub_cancel, Nat.cast_pow,
    zero_add, pow_one]
  field_simp
  exact (pow_succ (p : ℝ) k).ge

theorem inclOf_dep_mem_wtLE (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) : inclOf p dep K f ∈ wtLE p dep K 1 δ := by
  simpa using mem_wtLE_dep_mul (inclOf p dep K) (fun l => inclOf_eq_gt_add_one_mem_wtLE3 (h0 l)) hf

end ExplicitBounds2.Jet

end
