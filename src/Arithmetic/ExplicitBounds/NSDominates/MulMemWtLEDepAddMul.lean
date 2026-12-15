import Arithmetic.ExplicitBounds.NSDominates.OptionFinAbbrevEqOption

noncomputable section

namespace ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize

open CoreLib CoreLib.JetTheory.Jet MvPolynomial Finset
open ExplicitBounds2.NSEq (AlgEqGt)

section Degree

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

omit [Fact p.Prime] in
private theorem mem_wtLE_dep {Q : Alg K dep} {γ γ' : ℝ} (hQ : Q ∈ wtLE p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ wtLE p dep K ω γ' := by
  rw [wtLE, MvPolynomial.mem_restrictSupport_iff] at hQ ⊢
  exact fun m hm => (show wdeg p ω m ≤ γ from hQ hm).trans h

omit [Fact p.Prime] in
theorem mem_wtLE_dep_mul3 {c m m' : ℕ} {Q : Alg K dep}
    (hQ : Q ∈ wtLE p dep K ω ((m * c : ℕ) : ℝ)) (h : m ≤ m') :
    Q ∈ wtLE p dep K ω ((m' * c : ℕ) : ℝ) :=
  mem_wtLE_dep hQ (by exact_mod_cast Nat.mul_le_mul_right c h)

theorem mul_mem_wtLE_dep_add_mul {c m m' : ℕ} {Q R : Alg K dep}
    (hQ : Q ∈ wtLE p dep K ω ((m * c : ℕ) : ℝ)) (hR : R ∈ wtLE p dep K ω ((m' * c : ℕ) : ℝ)) :
    Q * R ∈ wtLE p dep K ω (((m + m') * c : ℕ) : ℝ) :=
  mem_wtLE_dep (mul_mem_wtLE_dep_add hQ hR) (le_of_eq (by push_cast; ring))

theorem pow_mem_wtLE_dep_mul {c m : ℕ} {Q : Alg K dep} (hQ : Q ∈ wtLE p dep K ω ((m * c : ℕ) : ℝ))
    (N : ℕ) : Q ^ N ∈ wtLE p dep K ω ((N * m * c : ℕ) : ℝ) :=
  mem_wtLE_dep (pow_mem_wtLE_dep hQ N) (le_of_eq (by push_cast; ring))

theorem prod_mem_wtLE_dep {κ : Type} {c : ℕ} (s : Finset κ) (f : κ → Alg K dep) (m : κ → ℕ)
    (hf : ∀ i ∈ s, f i ∈ wtLE p dep K ω ((m i * c : ℕ) : ℝ)) :
    ∏ i ∈ s, f i ∈ wtLE p dep K ω (((∑ i ∈ s, m i) * c : ℕ) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_wtLE_dep (Submodule.zero_mem (wtLE p dep K ω 0)) 0
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact mul_mem_wtLE_dep_add_mul (hf i (mem_insert_self i s))
      (ih fun i' hi' => hf i' (mem_insert_of_mem hi'))

end Degree

theorem algEq_of_exists_fact (d a c : ℕ) (G : Fin d → ℕ) : ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K ι : Type)
    [Field K] (n : ℕ) (I : Submodule K (AlgEqGt K n ι)) (g : AlgEqGt K n ι)
    (h ℓ t w v : Fin d → AlgEqGt K n ι),
    g ∈ wtLE p _ K 1 c →
    (∀ i, h i ∈ wtLE p _ K 1 c ∧ ℓ i ∈ wtLE p _ K 1 c ∧ t i ∈ wtLE p _ K 1 c ∧ w i ∈ wtLE p _ K 1 c ∧
      v i ∈ wtLE p _ K 1 c ∧ ℓ i - (t i * h i + w i * v i) ∈ I) →
    let F : ℕ → AlgEqGt K n ι := fun j => g * ∏ i : Fin d,
      if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a
    ∀ j : Fin d, F (j + 1) ∈ wtLE p _ K 1 k ∧
      F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F j}) *
        wtLE p _ K 1 k := by
  set S := ∑ i : Fin d, (a + G i + d * G i)
  refine ⟨(1 + 4 * S) * c, ?_⟩
  intro p _ K ι _ n I g h ℓ t w v hg x2 F j
  have hc : ∀ y : AlgEqGt K n ι, y ∈ wtLE p (fun _ : ι => n) K 1 (c : ℝ) →
      y ∈ wtLE p (fun _ : ι => n) K 1 ((1 * c : ℕ) : ℝ) := fun y hy => by simpa using hy
  replace hg := hc _ hg
  choose hh hℓ ht hw fn94 hI using x2
  replace hh := fun i => hc _ (hh i)
  replace hℓ := fun i => hc _ (hℓ i)
  replace ht := fun i => hc _ (ht i)
  replace hw := fun i => hc _ (hw i)
  replace fn94 := fun i => hc _ (fn94 i)
  set B : ℕ → Fin d → AlgEqGt K n ι := fun j' i =>
    if (i : ℕ) < j' then ℓ i ^ (a + G i) * ∏ i' ∈ univ.erase i, w i' ^ G i else h i ^ a with hB
  have hF : ∀ j' : ℕ, F j' = g * ∏ i, B j' i := fun _ => rfl
  have h6 : ∀ i : Fin d, ∑ _i' ∈ univ.erase i, G i * 1 ≤ d * G i := fun i =>
    (sum_le_sum_of_subset (erase_subset _ _)).trans (by simp)
  have h8 : ∀ i : Fin d, ∏ i' ∈ univ.erase i, w i' ^ G i ∈
      wtLE p (fun _ : ι => n) K 1 (((∑ _i' ∈ univ.erase i, G i * 1) * c : ℕ) : ℝ) := fun i =>
    prod_mem_wtLE_dep _ _ _ fun i' _ => pow_mem_wtLE_dep_mul (hw i') (G i)
  have hfac : ∀ (j' : ℕ) (i : Fin d),
      B j' i ∈ wtLE p (fun _ : ι => n) K 1 (((a + G i + d * G i) * c : ℕ) : ℝ) := by
    intro j' i
    simp only [hB]
    split_ifs
    · exact mem_wtLE_dep_mul3 (mul_mem_wtLE_dep_add_mul (pow_mem_wtLE_dep_mul (hℓ i) (a + G i)) (h8 i))
        (by have := h6 i; omega)
    · exact mem_wtLE_dep_mul3 (pow_mem_wtLE_dep_mul (hh i) a) (by omega)
  have he : ∀ i : Fin d, a + G i + d * G i ≤ S := fun i =>
    single_le_sum (f := fun i => a + G i + d * G i) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have h9 : ∑ i ∈ univ.erase j, (a + G i + d * G i) ≤ S := sum_le_sum_of_subset (erase_subset _ _)
  refine ⟨mem_wtLE_dep_mul3 (mul_mem_wtLE_dep_add_mul hg (prod_mem_wtLE_dep univ _ _ fun i _ => hfac _ i))
    (by omega), ?_⟩
  set N := a + G j
  set W := ∏ i' ∈ univ.erase j, w i' ^ G j
  set R := g * ∏ i ∈ univ.erase j, B j i with hR
  set x := t j * h j + w j * v j with hx
  have h10 : ∀ i ∈ univ.erase j, B (j + 1) i = B j i := fun i hi => by
    have hij : (i : ℕ) ≠ j := Fin.val_ne_of_ne (ne_of_mem_erase hi)
    simp only [hB, show (i : ℕ) < j + 1 ↔ (i : ℕ) < j by omega]
  have h11 : F j = R * h j ^ a := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hR]; simp [hB]; ring
  have h14 : F ((j : ℕ) + 1) = R * (ℓ j ^ N * W) := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hR, prod_congr rfl h10]; simp [hB]; ring
  have h15 : (∏ i, w i) ^ G j = w j ^ G j * W := by
    rw [← prod_pow, mul_prod_erase univ (fun i => w i ^ G j) (mem_univ j)]
  have h16 : R ∈ wtLE p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) :=
    mem_wtLE_dep_mul3 (mul_mem_wtLE_dep_add_mul hg (prod_mem_wtLE_dep _ _ _ fun i _ => hfac j i)) (by omega)
  have h17 : W ∈ wtLE p (fun _ : ι => n) K 1 ((S * c : ℕ) : ℝ) :=
    mem_wtLE_dep_mul3 (h8 j) (by have := h6 j; have := he j; omega)
  have x3 := mul_mem_wtLE_dep_add_mul (ht j) (hh j)
  have hwv := mul_mem_wtLE_dep_add_mul (hw j) (fn94 j)
  have hxm : x ∈ wtLE p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) := Submodule.add_mem _ x3 hwv
  have h18 : N ≤ S := by have := he j; omega
  set T := Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F (j : ℕ)}
  have h19 : (∏ i, w i) ^ G j ∈ T :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have h20 : ℓ j - x ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_right (hI j))
  have h22 : R * h j ^ a ∈ T := h11 ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hsplit : F ((j : ℕ) + 1) =
      (ℓ j - x) * (R * W * ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i)) + R * W * x ^ N := by
    rw [h14]; linear_combination (-(R * W)) * geom_sum₂_mul (ℓ j) x N
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mul_mem_mul h20 ?_) ?_
  · have hsum : ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i) ∈
        wtLE p (fun _ : ι => n) K 1 ((2 * N * c : ℕ) : ℝ) :=
      Submodule.sum_mem _ fun i hi => mem_wtLE_dep_mul3
        (mul_mem_wtLE_dep_add_mul (pow_mem_wtLE_dep_mul (hℓ j) i) (pow_mem_wtLE_dep_mul hxm _))
        (by have := mem_range.1 hi; omega)
    exact mem_wtLE_dep_mul3 (mul_mem_wtLE_dep_add_mul (mul_mem_wtLE_dep_add_mul h16 h17) hsum) (by omega)
  rw [hx, add_pow, mul_sum (range (N + 1))]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
  rw [mul_comm _ ((N.choose m : ℕ) : AlgEqGt K n ι), ← mul_assoc, mul_comm (R * W), mul_assoc,
    ← nsmul_eq_mul]
  refine nsmul_mem ?_ _
  by_cases ham : a ≤ m
  · obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
    rw [show R * W * ((t j * h j) ^ (a + r) * (w j * v j) ^ (N - (a + r))) =
      R * h j ^ a * (W * t j ^ (a + r) * h j ^ r * (w j * v j) ^ (N - (a + r))) by ring]
    exact Submodule.mul_mem_mul h22 <| mem_wtLE_dep_mul3
      (mul_mem_wtLE_dep_add_mul (mul_mem_wtLE_dep_add_mul (mul_mem_wtLE_dep_add_mul h17 (pow_mem_wtLE_dep_mul (ht j) _))
        (pow_mem_wtLE_dep_mul (hh j) r)) (pow_mem_wtLE_dep_mul hwv _)) (by omega)
  · obtain ⟨s, hs⟩ : ∃ s, N - m = G j + s := ⟨a - m, by omega⟩
    rw [hs, show R * W * ((t j * h j) ^ m * (w j * v j) ^ (G j + s)) =
      w j ^ G j * W * (R * (t j * h j) ^ m * w j ^ s * v j ^ (G j + s)) by ring, ← h15]
    exact Submodule.mul_mem_mul h19 <| mem_wtLE_dep_mul3
      (mul_mem_wtLE_dep_add_mul (mul_mem_wtLE_dep_add_mul (mul_mem_wtLE_dep_add_mul h16 (pow_mem_wtLE_dep_mul x3 m))
        (pow_mem_wtLE_dep_mul (hw j) s)) (pow_mem_wtLE_dep_mul (fn94 j) _)) (by omega)

end ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize
