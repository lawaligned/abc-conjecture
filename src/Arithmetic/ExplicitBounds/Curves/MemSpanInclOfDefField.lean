import Arithmetic.ExplicitBounds.Curves.IsLtDefRenameEq
import Arithmetic.ExplicitBounds.WeightOneEqZeroAddOne

noncomputable section
namespace ExplicitBounds2.Curves
open MvPolynomial CoreLib.JetTheory.Jet

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem mem_wtLE_dep3 {ω : ι → ℝ} {x y : ℝ} {Q : Alg K dep} (h : Q ∈ wtLE p dep K ω x)
    (hxy : x ≤ y) : Q ∈ wtLE p dep K ω y :=
  mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 h a ha).trans hxy

private theorem alg_dep_mem_wtLE_dep (ω : ι → ℝ) (c : K) : (C c : Alg K dep) ∈ wtLE p dep K ω 0 := by
  classical
  refine mem_wtLE_dep_iff.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · simp [← h, wdeg]
  · exact absurd rfl ha

private theorem pow_alg_dep_mem (v : VarT dep) (e : ℕ) :
    (X v ^ e : Alg K dep) ∈ wtEq p dep K 1 (e * varWt p v) := by
  refine mem_wtEq_dep_iff.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), wdeg,
    Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul]

private theorem aeval_mem_wtLE_dep_mul {σ : Type} (f : σ → Alg K dep) {γ : ℝ}
    (hf : ∀ i, f i ∈ wtLE p dep K 1 γ) {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d) :
    aeval f F ∈ wtLE p dep K 1 (d * γ) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  have hd : (d : ℝ) = ∑ i ∈ s.support, (s i : ℝ) := by
    rw [← hF (mem_support_iff.1 hs)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [Finsupp.prod, hd, Finset.sum_mul]
  induction s.support using Finset.induction_on with
  | empty => simpa using alg_dep_mem_wtLE_dep (p := p) (dep := dep) 1 (1 : K)
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_wtLE_dep_add (pow_mem_wtLE_dep (hf i) _) ih

end degrees

section eq32
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem isLt_zero_alg_defField (l : Fin 5) :
    (X (isLtDefRenameEq l 0) : Alg K defFieldFact) ∈ wtLE p defFieldFact K 1 (1 / p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := pow_alg_dep_mem (p := p) (K := K) (isLtDefRenameEq l 0) 1
  refine mem_wtLE_dep_iff.2 fun a ha => (mem_wtEq_dep_iff.1 (by simpa using h) a ha).le.trans_eq ?_
  simp only [varWt, isLtDefRenameEq, defFieldFact, Fin.val_zero, zero_add, pow_one]
  field_simp

private theorem mul_one_div_eq (x : ℕ) : ((p * x : ℕ) : ℝ) * (1 / p) = x := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp

omit [Fact p.Prime] in
private theorem inclOf_defField_zero_eq_isLt_zero_pow :
    inclOf p defFieldFact K (X 0) = X (isLtDefRenameEq 0 0) ^ p := by
  simp [inclOf, genPt, isLtDefRenameEq, WittVector.coeff_mk]

private theorem coeff_zero_pow_mem (r : Fin 2 → WittVector p (Alg K defFieldFact)) {k : ℕ} (hk : 1 ≤ k)
    (q : Fin 2) :
    (r q).coeff 0 ^ p ∈ Arithmetic2.relSpan p K 2 k r ∧ (r q).coeff 1 ∈ Arithmetic2.relSpan p K 2 k r :=
        by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : ∀ (v : VarT (fun _ : Fin 2 => 2)) (e : ℕ), (e : ℝ) * varWt p v = 1 →
      (r v.1.1).coeff v.1.2 ^ e ∈ Arithmetic2.relSpan p K 2 k r := by
    intro v e he
    have h := pow_alg_dep_mem (p := p) (K := K) v e
    rw [he] at h
    rw [Arithmetic2.relSpan, Submodule.mem_map]
    refine ⟨X v ^ e, Submodule.mem_inf.2 ⟨mem_wtGE_dep_iff.2 fun a ha => (mem_wtEq_dep_iff.1 h a ha).ge,
      mem_wtLE_dep_iff.2 fun a ha => (mem_wtEq_dep_iff.1 h a ha).trans_le (by exact_mod_cast hk)⟩, ?_⟩
    simp [ev]
  refine ⟨key ⟨(q, 0), by norm_num⟩ p ?_, ?_⟩
  · simp only [varWt, zero_add, pow_one]
    field_simp
  · simpa using key ⟨(q, 1), by norm_num⟩ 1 (by simp [varWt, hp0])

private theorem isLt_zero_pow_mul {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ}
    (hΔ : Δ.IsHomogeneous δ) (h6 : eval ![0, 1] Δ ≠ 0) {i j : ℕ}
    (hij : i + j = p * (T * δ + n + 1)) :
    ∃ a b : Alg K defFieldFact, X (isLtDefRenameEq 0 0) ^ i * X (isLtDefRenameEq 2 0) ^ j =
      a * aeval ![X (isLtDefRenameEq 0 0), X (isLtDefRenameEq 2 0)] Δ ^ (p * T) +
        b * inclOf p defFieldFact K (X 0) ^ (n + 1) ∧
      a ∈ wtLE p defFieldFact K 1 ((n + 1 : ℕ) : ℝ) ∧ b ∈ wtLE p defFieldFact K 1 ((T * δ : ℕ) : ℝ) := by
  have h1 : 1 ≤ p * (n + 1) := Nat.mul_pos (Fact.out : p.Prime).pos n.succ_pos
  have hF : (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) K).IsHomogeneous (p * (T * δ + n + 1)) :=
    hij ▸ (isHomogeneous_X_pow 0 i).mul (isHomogeneous_X_pow 1 j)
  obtain ⟨A, B, hAB, hA, hB⟩ := ExplicitBounds2.eq_mul_pow_add (T := p * T)
    (n := p * (n + 1) - 1) hΔ h6 ((Nat.add_le_add_left (Nat.sub_le _ 1) _).trans_eq (by ring)) hF
  rw [Nat.sub_add_cancel h1] at hAB hB
  have eA : p * (T * δ + n + 1) - p * T * δ = p * (n + 1) := Nat.sub_eq_of_eq_add (by ring)
  have eB : p * (T * δ + n + 1) - p * (n + 1) = p * (T * δ) := Nat.sub_eq_of_eq_add (by ring)
  rw [eA] at hA
  rw [eB] at hB
  have hf : ∀ l, (![X (isLtDefRenameEq 0 0), X (isLtDefRenameEq 2 0)] : Fin 2 → Alg K defFieldFact) l ∈
      wtLE p defFieldFact K 1 (1 / p) := by
    intro l
    fin_cases l <;> exact isLt_zero_alg_defField _
  refine ⟨aeval ![X (isLtDefRenameEq 0 0), X (isLtDefRenameEq 2 0)] A,
    aeval ![X (isLtDefRenameEq 0 0), X (isLtDefRenameEq 2 0)] B, ?_, ?_, ?_⟩
  · have := congrArg (aeval ![X (isLtDefRenameEq 0 0), X (isLtDefRenameEq 2 0)] :
      MvPolynomial (Fin 2) K →ₐ[K] Alg K defFieldFact) hAB
    simp only [map_mul, map_pow, map_add, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one] at this
    rw [this, inclOf_defField_zero_eq_isLt_zero_pow, ← pow_mul]
  · exact mul_one_div_eq (p := p) (n + 1) ▸ aeval_mem_wtLE_dep_mul _ hf hA
  · exact mul_one_div_eq (p := p) (T * δ) ▸ aeval_mem_wtLE_dep_mul _ hf hB

private theorem isLt_zero_mul_isLt {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ}
    (hΔ : Δ.IsHomogeneous δ) (h6 : eval ![0, 1] Δ ≠ 0) :
    ∃ a b : Alg K defFieldFact, (X (isLtDefRenameEq 3 0) * X (isLtDefRenameEq 0 0) +
        X (isLtDefRenameEq 4 0) * X (isLtDefRenameEq 2 0)) ^ (p * (T * δ + n + 1)) =
      a * aeval ![X (isLtDefRenameEq 0 0), X (isLtDefRenameEq 2 0)] Δ ^ (p * T) +
        b * inclOf p defFieldFact K (X 0) ^ (n + 1) ∧
      a ∈ wtLE p defFieldFact K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ wtLE p defFieldFact K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ)) := by
  rw [add_pow]
  refine Finset.sum_induction _ (fun y => ∃ a b : Alg K defFieldFact,
      y = a * aeval ![X (isLtDefRenameEq 0 0), X (isLtDefRenameEq 2 0)] Δ ^ (p * T) +
        b * inclOf p defFieldFact K (X 0) ^ (n + 1) ∧
      a ∈ wtLE p defFieldFact K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ wtLE p defFieldFact K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ))) ?_ ?_ ?_
  · rintro _ _ ⟨a, b, rfl, ha, hb⟩ ⟨a', b', rfl, ha', hb'⟩
    exact ⟨a + a', b + b', by ring, add_mem ha ha', add_mem hb hb'⟩
  · exact ⟨0, 0, by ring, zero_mem _, zero_mem _⟩
  · intro i hi
    have hi' : i ≤ p * (T * δ + n + 1) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    obtain ⟨a, b, hab, ha, hb⟩ := isLt_zero_pow_mul (p := p) hΔ h6 (Nat.add_sub_of_le hi')
    have hch : (((p * (T * δ + n + 1)).choose i : ℕ) : Alg K defFieldFact) ∈ wtLE p defFieldFact K 1 0 := by
      rw [← map_natCast (C : K →+* Alg K defFieldFact)]
      exact alg_dep_mem_wtLE_dep 1 _
    have hc := mul_mem_wtLE_dep_add (mul_mem_wtLE_dep_add hch (pow_mem_wtLE_dep (isLt_zero_alg_defField (p := p) (K := K) 3) i))
      (pow_mem_wtLE_dep (isLt_zero_alg_defField (p := p) (K := K) 4) (p * (T * δ + n + 1) - i))
    rw [zero_add, ← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hi', mul_one_div_eq] at hc
    refine ⟨_ * a, _ * b, ?_, mul_mem_wtLE_dep_add hc ha, mul_mem_wtLE_dep_add hc hb⟩
    linear_combination ((((p * (T * δ + n + 1)).choose i : ℕ) : Alg K defFieldFact) *
      X (isLtDefRenameEq 3 0) ^ i * X (isLtDefRenameEq 4 0) ^ (p * (T * δ + n + 1) - i)) * hab

private theorem sum_mem_range_alg (m : K) (L : ℕ) :
    ∑ i ∈ Finset.range L, ((C m : Alg K defFieldFact) ^ p) ^ i *
      ((X (isLtDefRenameEq 3 0) * X (isLtDefRenameEq 0 0) +
        X (isLtDefRenameEq 4 0) * X (isLtDefRenameEq 2 0)) ^ p) ^ (L - 1 - i) ∈
      wtLE p defFieldFact K 1 (2 * (L : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hη : (X (isLtDefRenameEq 3 0) * X (isLtDefRenameEq 0 0) +
      X (isLtDefRenameEq 4 0) * X (isLtDefRenameEq 2 0) : Alg K defFieldFact) ∈
      wtLE p defFieldFact K 1 (1 / p + 1 / p) :=
    add_mem (mul_mem_wtLE_dep_add (isLt_zero_alg_defField 3) (isLt_zero_alg_defField 0))
      (mul_mem_wtLE_dep_add (isLt_zero_alg_defField 4) (isLt_zero_alg_defField 2))
  refine Submodule.sum_mem _ fun i hi => ?_
  have hm : ((C m : Alg K defFieldFact) ^ p) ^ i ∈ wtLE p defFieldFact K 1 0 := by
    rw [← map_pow, ← map_pow]
    exact alg_dep_mem_wtLE_dep 1 _
  refine mem_wtLE_dep3 (mul_mem_wtLE_dep_add hm (pow_mem_wtLE_dep (pow_mem_wtLE_dep hη p) (L - 1 - i))) ?_
  have : ((L - 1 - i : ℕ) : ℝ) ≤ L := Nat.cast_le.2 (by omega)
  have h2 : (p : ℝ) * (1 / p + 1 / p) = 2 := by field_simp; ring
  rw [h2]
  linarith

end eq32

theorem mem_span_inclOf_defField {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    {r : Fin 2 → WittVector p (Alg K defFieldFact)} {m : K} {Δ : MvPolynomial (Fin 2) K}
    {P A h8 h9 : Alg K defFieldFact} {δ T n c k : ℕ} (hm : m ≠ 0)
    (hr : (r 1).coeff 0 = MvPolynomial.C m - (MvPolynomial.X (isLtDefRenameEq 3 0) *
      MvPolynomial.X (isLtDefRenameEq 0 0) + MvPolynomial.X (isLtDefRenameEq 4 0) *
        MvPolynomial.X (isLtDefRenameEq 2 0)))
    (hΔ : Δ.IsHomogeneous δ) (h6 : MvPolynomial.eval ![0, 1] Δ ≠ 0)
    (hP : P ∈ wtLE p defFieldFact K 1 n) (hA : A ∈ wtLE p defFieldFact K 1 c)
    (h10 : h8 ∈ wtLE p defFieldFact K 1 c) (h11 : h9 ∈ wtLE p defFieldFact K 1 c)
    (heq : MvPolynomial.aeval ![MvPolynomial.X (isLtDefRenameEq 0 0),
        MvPolynomial.X (isLtDefRenameEq 2 0)] Δ ^ (p * T) * P =
      A * inclOf p defFieldFact K (MvPolynomial.X 0) ^ (n + 1) + h8 * (r 0).coeff 0 ^ p +
        h9 * (r 0).coeff 1)
    (hk : 1 ≤ k) (h14 : 2 * T * δ + 3 * n + 2 + c ≤ k) :
    P ∈ (Submodule.span K {inclOf p defFieldFact K (MvPolynomial.X 0) ^ (n + 1)} ⊔ Arithmetic2.relSpan p K 2
        k r) *
      wtLE p defFieldFact K 1 k := by
  obtain ⟨a, b, hη, ha, hb⟩ := isLt_zero_mul_isLt (p := p) (K := K) (T := T) (n := n) hΔ h6
  have hg := sum_mem_range_alg (p := p) m (T * δ + n + 1)
  set η : Alg K defFieldFact := X (isLtDefRenameEq 3 0) * X (isLtDefRenameEq 0 0) +
    X (isLtDefRenameEq 4 0) * X (isLtDefRenameEq 2 0)
  set g := ∑ i ∈ Finset.range (T * δ + n + 1), ((C m : Alg K defFieldFact) ^ p) ^ i *
    (η ^ p) ^ (T * δ + n + 1 - 1 - i)
  have h15 : (C m : Alg K defFieldFact) ^ (p * (T * δ + n + 1)) =
      η ^ (p * (T * δ + n + 1)) + (r 1).coeff 0 ^ p * g := by
    rw [pow_mul, pow_mul, hr, sub_pow_char]
    linear_combination -geom_sum₂_mul ((C m : Alg K defFieldFact) ^ p) (η ^ p) (T * δ + n + 1)
  have fn99 : (C m : Alg K defFieldFact) ^ (p * (T * δ + n + 1)) * P =
      inclOf p defFieldFact K (X 0) ^ (n + 1) * (a * A + b * P) + (r 0).coeff 0 ^ p * (a * h8) +
        (r 0).coeff 1 * (a * h9) + (r 1).coeff 0 ^ p * (g * P) := by
    linear_combination P * h15 + P * hη + a * heq
  have hk' : 2 * ((T * δ : ℕ) : ℝ) + 3 * n + 2 + c ≤ k := by
    rw [mul_assoc] at h14
    exact_mod_cast h14
  have : (0 : ℝ) ≤ ((T * δ : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast at ha hb hg hk' this
  obtain ⟨hw0, hw1⟩ := coeff_zero_pow_mem r hk 0
  have hmem : (C m : Alg K defFieldFact) ^ (p * (T * δ + n + 1)) * P ∈
      (Submodule.span K {inclOf p defFieldFact K (X 0) ^ (n + 1)} ⊔ Arithmetic2.relSpan p K 2 k r) *
        wtLE p defFieldFact K 1 k := by
    rw [fn99]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (add_mem (mem_wtLE_dep3 (mul_mem_wtLE_dep_add ha hA) ?_) (mem_wtLE_dep3 (mul_mem_wtLE_dep_add hb hP) ?_)) <;>
      linarith
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw0)
        (mem_wtLE_dep3 (mul_mem_wtLE_dep_add ha h10) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw1)
        (mem_wtLE_dep3 (mul_mem_wtLE_dep_add ha h11) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right (coeff_zero_pow_mem r hk 1).1)
        (mem_wtLE_dep3 (mul_mem_wtLE_dep_add hg hP) (by linarith))
  have hu : (m ^ (p * (T * δ + n + 1)))⁻¹ • ((C m : Alg K defFieldFact) ^ (p * (T * δ + n + 1)) * P) =
      P := by
    rw [← C_mul', ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hm), map_one,
      one_mul]
  exact hu ▸ Submodule.smul_mem _ _ hmem

end ExplicitBounds2.Curves
