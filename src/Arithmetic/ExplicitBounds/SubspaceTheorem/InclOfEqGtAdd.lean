import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrimeFintypeDecidableEqField

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSAbsZeroAdd
open Arithmetic2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {σ : Type} {dep : σ → ℕ} {K : Type} [Field K] {ω : σ → ℝ}

theorem mem_wtLE_dep3 {Q : Alg K dep} {a b : ℝ} (hQ : Q ∈ wtLE p dep K ω a) (h : a ≤ b) :
    Q ∈ wtLE p dep K ω b :=
  mem_wtLE_dep_iff.2 fun x hx => (mem_wtLE_dep_iff.1 hQ x hx).trans h

theorem one_alg_mem_wtLE : (1 : Alg K dep) ∈ wtLE p dep K ω 0 := by
  refine mem_wtLE_dep_iff.2 fun a ha => ?_
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), wdeg, map_zero]

theorem pow_mem_wtLE_mul2 {Q : Alg K dep} {a : ℝ} (hQ : Q ∈ wtLE p dep K ω a) (n : ℕ) :
    Q ^ n ∈ wtLE p dep K ω (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one_alg_mem_wtLE
  | succ n ih =>
    rw [pow_succ]
    exact mem_wtLE_dep3 (mul_mem_wtLE_dep_add ih hQ) (le_of_eq (by push_cast; ring))

theorem prod_mem_wtLE_dep_sum_mem {ι : Type} (s : Finset ι) (f : ι → Alg K dep) (a : ι → ℝ)
    (h : ∀ i ∈ s, f i ∈ wtLE p dep K ω (a i)) : ∏ i ∈ s, f i ∈ wtLE p dep K ω (∑ i ∈ s, a i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_alg_mem_wtLE
  · intro i s hi ih h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_wtLE_dep_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem aeval_mem_wtLE_dep_mul {τ : Type} (y : τ → Alg K dep) {w : ℝ} (hw : 0 ≤ w)
    (hy : ∀ v, y v ∈ wtLE p dep K ω w) (f : MvPolynomial τ K) :
    aeval y f ∈ wtLE p dep K ω (w * f.totalDegree) := by
  have e : aeval y f = ∑ a ∈ f.support, aeval y (monomial a (f.coeff a)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [e]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  have hmem : (a.prod fun i k => y i ^ k) ∈ wtLE p dep K ω (∑ i ∈ a.support, (a i : ℝ) * w) :=
    prod_mem_wtLE_dep_sum_mem _ _ _ fun i _ => pow_mem_wtLE_mul2 (hy i) (a i)
  refine Submodule.smul_mem _ _ (mem_wtLE_dep3 hmem ?_)
  have h1 := le_totalDegree ha
  rw [Finsupp.sum] at h1
  have h6 : (∑ i ∈ a.support, (a i : ℝ)) ≤ f.totalDegree := by exact_mod_cast h1
  have h2 : ∑ i ∈ a.support, (a i : ℝ) * w = w * ∑ i ∈ a.support, (a i : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h2]
  exact mul_le_mul_of_nonneg_left h6 hw

end degrees

section inclOf2
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} {K : Type} [Field K]
  {ω : σ → ℝ}

omit [Fintype σ] [DecidableEq σ] in
theorem inclOf_eq_gt_add_one_mem_wtLE3 (l : σ) :
    inclOf p (fun _ : σ => m + 1) K (X l) ∈ wtLE p (fun _ : σ => m + 1) K ω (ω l) := by
  have e : inclOf p (fun _ : σ => m + 1) K (X l) =
      monomial (Finsupp.single (⟨(l, 0), Nat.succ_pos m⟩ : VarT fun _ : σ => m + 1) (p ^ m)) 1 := by
    rw [inclOf, aeval_X, ← X_pow_eq_monomial]
    simp only [genPt, WittVector.coeff_mk]
    rw [dif_pos (Nat.succ_pos m)]
    rfl
  rw [e]
  refine mem_wtLE_dep_iff.2 fun b hb => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1))) = ω l := by
    rw [zero_add, pow_one, Nat.cast_pow, pow_succ]
    field_simp
  have hw := Finsupp.weight_single (fun v : VarT (fun _ : σ => m + 1) => ω v.1.1 * varWt p v)
    (⟨(l, 0), Nat.succ_pos m⟩ : VarT fun _ : σ => m + 1) (p ^ m)
  rw [nsmul_eq_mul] at hw
  exact (hw.trans key).le

omit [Fact p.Prime] [Fintype σ] [DecidableEq σ] in
theorem inclOf_eq_gt_add :
    inclOf p (fun _ : σ => m + 1) K = aeval fun l => inclOf p (fun _ : σ => m + 1) K (X l) :=
  algHom_ext fun l => by rw [aeval_X]

omit [Fact p.Prime] [Fintype σ] [DecidableEq σ] in
theorem inclOf_eq (c : K) : inclOf p (fun _ : σ => m + 1) K (C c) = algebraMap K _ c := by
  rw [← (inclOf p (fun _ : σ => m + 1) K).commutes c, MvPolynomial.algebraMap_eq]

omit [Fintype σ] [DecidableEq σ] in
theorem inclOf_eq_gt_mem_wtLE {w : ℝ} (hw : 0 ≤ w) (hω : ∀ l, ω l ≤ w) (f : MvPolynomial σ K) :
    inclOf p (fun _ : σ => m + 1) K f ∈ wtLE p (fun _ : σ => m + 1) K ω (w * f.totalDegree) := by
  rw [inclOf_eq_gt_add]
  exact aeval_mem_wtLE_dep_mul _ hw (fun v => mem_wtLE_dep3 (inclOf_eq_gt_add_one_mem_wtLE3 v) (hω v)) f

omit [Fintype σ] [DecidableEq σ] in
theorem inclOf_eq_gt_add_one_rename_mem {τ : Type} {w : ℝ} (hw : 0 ≤ w) (f : τ → σ) (hf : ∀ v, ω (f v) ≤ w)
    (P : MvPolynomial τ K) :
    inclOf p (fun _ : σ => m + 1) K (rename f P) ∈
      wtLE p (fun _ : σ => m + 1) K ω (w * P.totalDegree) := by
  rw [inclOf_eq_gt_add, aeval_rename]
  exact aeval_mem_wtLE_dep_mul _ hw (fun v => mem_wtLE_dep3 (inclOf_eq_gt_add_one_mem_wtLE3 (f v)) (hf v)) P

omit [Fintype σ] [DecidableEq σ] in
theorem inclOf_eq_gt_add2 (f : MvPolynomial σ K) {N : ℕ} (hf : f.totalDegree ≤ N) :
    inclOf p (fun _ : σ => m + 1) K f ∈ wtLE p (fun _ : σ => m + 1) K 1 (N : ℝ) := by
  refine mem_wtLE_dep3 (inclOf_eq_gt_mem_wtLE zero_le_one (fun _ => le_rfl) f) ?_
  rw [one_mul]
  exact_mod_cast hf

end inclOf2

section chain
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
  {rr : WittPt p κ (Alg K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → Alg K fun _ : ι => n}

theorem mul_le_mul6 {A : Type} [CommRing A] [Algebra K A] {M N P Q : Submodule K A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

omit [Fact p.Prime] in
theorem mem_null_add_one {j : ℕ} {x : Alg K fun _ : ι => n} (h1 : x ∈ wtLE p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ wtLE p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ relSpan p K n k rr ⊔ Arithmetic2.null p K n k rr τ γ U j) *
      wtLE p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic2.null p K n k rr τ γ U (j + 1) := by
  rw [Arithmetic2.null]
  exact Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem mem_null_add_one3 {d field13 : ℕ} (F : ℕ → Alg K fun _ : ι => n) (hd : 1 ≤ d) (hk : 2 * field13 ≤ k)
    (h0 : F 0 ∈
      (Arithmetic2.null p K n k rr τ γ U 1 ⊔ relSpan p K n k rr) * wtLE p (fun _ : ι => n) K 1 (field13 : ℝ))
    (hs : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ relSpan p K n k rr ⊔
      Submodule.span K {F j}) * wtLE p (fun _ : ι => n) K 1 (field13 : ℝ))
    (h6 : ∀ j, 1 ≤ j → j ≤ d →
      F j ∈ wtLE p (fun _ : ι => n) K 1 (k : ℝ) ∧ F j ∈ wtLE p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ Arithmetic2.null p K n k rr τ γ U (d + 1) := by
  have h8 : (field13 : ℝ) ≤ k := by exact_mod_cast (by omega : field13 ≤ k)
  have h2 : (field13 : ℝ) + field13 ≤ k := by exact_mod_cast (by omega : field13 + field13 ≤ k)
  have hD : wtLE p (fun _ : ι => n) K 1 (field13 : ℝ) ≤ wtLE p (fun _ : ι => n) K 1 (k : ℝ) :=
    fun _ hx => mem_wtLE_dep3 hx h8
  have h9 : wtLE p (fun _ : ι => n) K 1 (field13 : ℝ) * wtLE p (fun _ : ι => n) K 1 (field13 : ℝ) ≤
      wtLE p (fun _ : ι => n) K 1 (k : ℝ) :=
    Submodule.mul_le.2 fun _ hQ _ hR => mem_wtLE_dep3 (mul_mem_wtLE_dep_add hQ hR) h2
  have key : ∀ j, 1 ≤ j → j ≤ d → F j ∈ Arithmetic2.null p K n k rr τ γ U (j + 1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ x2
      obtain ⟨x3, x4⟩ := h6 (j + 1) (by omega) x2
      refine mem_null_add_one x3 x4 fun f => ?_
      have hA : Submodule.span K {U (j + 1) f} ≤
          Submodule.span K {U (j + 1) f} ⊔ relSpan p K n k rr ⊔ Arithmetic2.null p K n k rr τ γ U (j + 1) :=
        le_sup_left.trans le_sup_left
      have hB : relSpan p K n k rr ≤
          Submodule.span K {U (j + 1) f} ⊔ relSpan p K n k rr ⊔ Arithmetic2.null p K n k rr τ γ U (j + 1) :=
        le_sup_right.trans le_sup_left
      have hC : Arithmetic2.null p K n k rr τ γ U (j + 1) ≤
          Submodule.span K {U (j + 1) f} ⊔ relSpan p K n k rr ⊔ Arithmetic2.null p K n k rr τ γ U (j + 1) :=
        le_sup_right
      have hF : Submodule.span K {F j} * wtLE p (fun _ : ι => n) K 1 (field13 : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ relSpan p K n k rr ⊔ Arithmetic2.null p K n k rr τ γ U (j + 1)) *
            wtLE p (fun _ : ι => n) K 1 (k : ℝ) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hs0 : Submodule.span K {F 0} ≤
              (Arithmetic2.null p K n k rr τ γ U 1 ⊔ relSpan p K n k rr) *
                wtLE p (fun _ : ι => n) K 1 (field13 : ℝ) :=
            (Submodule.span_singleton_le_iff_mem _ _).2 h0
          calc Submodule.span K {F 0} * wtLE p (fun _ : ι => n) K 1 (field13 : ℝ)
              ≤ (Arithmetic2.null p K n k rr τ γ U 1 ⊔ relSpan p K n k rr) *
                  wtLE p (fun _ : ι => n) K 1 (field13 : ℝ) * wtLE p (fun _ : ι => n) K 1 (field13 : ℝ) :=
                mul_le_mul6 hs0 le_rfl
            _ = (Arithmetic2.null p K n k rr τ γ U 1 ⊔ relSpan p K n k rr) *
                  (wtLE p (fun _ : ι => n) K 1 (field13 : ℝ) * wtLE p (fun _ : ι => n) K 1 (field13 : ℝ)) :=
                mul_assoc _ _ _
            _ ≤ _ := mul_le_mul6 (sup_le hC hB) h9
        · have hs1 : Submodule.span K {F j} ≤
              Submodule.span K {U (j + 1) f} ⊔ relSpan p K n k rr ⊔
                Arithmetic2.null p K n k rr τ γ U (j + 1) :=
            ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega))).trans hC
          exact mul_le_mul6 hs1 hD
      have x5 : (Submodule.span K {U (j + 1) f} ⊔ relSpan p K n k rr ⊔ Submodule.span K {F j}) *
          wtLE p (fun _ : ι => n) K 1 (field13 : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ relSpan p K n k rr ⊔ Arithmetic2.null p K n k rr τ γ U (j + 1)) *
            wtLE p (fun _ : ι => n) K 1 (k : ℝ) := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        exact sup_le (sup_le (mul_le_mul6 hA hD) (mul_le_mul6 hB hD)) hF
      exact x5 (hs j (by omega) f)
  exact key d hd le_rfl

end chain

end ExplicitBounds2.SubspaceTheorem2.NSAbsZeroAdd
