import Arithmetic.ExplicitBounds.NSEq.AbsOneNone

noncomputable section

namespace ExplicitBounds2.NSEq

open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem wtLE_dep_le_wtLE {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    wtLE p dep K ω γ ≤ wtLE p dep K ω γ' :=
  fun _ hQ => mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 hQ a ha).trans h

theorem one_alg_dep_mem_wtLE_dep {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : Alg K dep) ∈ wtLE p dep K ω γ := by
  refine wtLE_dep_le_wtLE h ?_
  simpa using pow_mem_wtLE_dep (p := p) (ω := ω) (γ := 0) (Q := (0 : Alg K dep)) (zero_mem _) 0

private theorem mem_mul2 {M M' N N' : Submodule K (Alg K dep)} (hM : M ≤ M') (hN : N ≤ N')
    {x : Alg K dep} (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx

private theorem wtLE_dep_mul_wtLE_dep_le_wtLE {ω : ι → ℝ} (γ γ' : ℝ) :
    wtLE p dep K ω γ * wtLE p dep K ω γ' ≤ wtLE p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => mul_mem_wtLE_dep_add hQ hR

theorem mul_mem_mul_wtLE {ω : ι → ℝ} {M : Submodule K (Alg K dep)} {s t : ℝ} {x y : Alg K dep}
    (hx : x ∈ M * wtLE p dep K ω s) (hy : y ∈ wtLE p dep K ω t) :
    x * y ∈ M * wtLE p dep K ω (s + t) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact mul_le_mul' le_rfl (wtLE_dep_mul_wtLE_dep_le_wtLE s t) h

theorem mem_mul_wtLE_dep3 {ω : ι → ℝ} {M M' : Submodule K (Alg K dep)} {s s' : ℝ} {x : Alg K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * wtLE p dep K ω s) : x ∈ M' * wtLE p dep K ω s' :=
  mul_le_mul' hM (wtLE_dep_le_wtLE hs) hx

theorem mem_mul_wtLE_dep {ω : ι → ℝ} {M : Submodule K (Alg K dep)} {s : ℝ} (hs : 0 ≤ s)
    {x : Alg K dep} (hx : x ∈ M) : x ∈ M * wtLE p dep K ω s := by
  simpa using Submodule.mul_mem_mul hx (one_alg_dep_mem_wtLE_dep (p := p) (ω := ω) hs)

omit [Fact p.Prime] in
theorem mem_span_one_alg {ω : ι → ℝ} (S S' : Submodule K (Alg K dep)) {s : ℝ} {x : Alg K dep}
    (hx : x ∈ wtLE p dep K ω s) :
    x ∈ (Submodule.span K {(1 : Alg K dep)} ⊔ S ⊔ S') * wtLE p dep K ω s := by
  have h1 : (1 : Alg K dep) ∈ Submodule.span K {(1 : Alg K dep)} ⊔ S ⊔ S' :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self 1))
  simpa using Submodule.mul_mem_mul h1 hx

private theorem mem_span_mul_wtLE {N M : Submodule K (Alg K dep)} (hNM : N ≤ M)
    {v a g Y : Alg K dep} {k q s b : ℝ} (fn94 : v - (1 + a * g) ∈ N * wtLE p dep K 1 k)
    (ha : a ∈ wtLE p dep K 1 1) (hY : Y ∈ wtLE p dep K 1 q) (h6 : g * Y ∈ M * wtLE p dep K 1 s)
    (hq : q ≤ b) (hs : s + 1 ≤ b) (h8 : k + q ≤ b) :
    Y ∈ (Submodule.span K {v} ⊔ M) * wtLE p dep K 1 b := by
  rw [show Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y by ring]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact mem_mul2 le_sup_left (wtLE_dep_le_wtLE hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact mem_mul_wtLE_dep3 le_sup_right hs (mul_mem_mul_wtLE h6 ha)
  · exact mem_mul_wtLE_dep3 (hNM.trans le_sup_right) h8 (mul_mem_mul_wtLE fn94 hY)

end

theorem mem_null_add_one2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : WittPt p κ (Alg K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → Alg K fun _ : ι => n}
    {j : ℕ} {x : Alg K fun _ : ι => n} (h1 : x ∈ wtLE p _ K 1 k) (h2 : x ∈ wtLE p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ Arithmetic2.relSpan p K n k r ⊔ Arithmetic2.null p K n k r τ γ U
        j) *
      wtLE p _ K 1 k) :
    x ∈ Arithmetic2.null p K n k r τ γ U (j + 1) := by
  rw [Arithmetic2.null]
  exact Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem relSpan_le_relSpan3 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ}
    (hk : k ≤ k') (r : WittPt p κ (Alg K
        fun _ : ι => n)) : Arithmetic2.relSpan p K n k r ≤ Arithmetic2.relSpan p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (wtLE_dep_le_wtLE (Nat.cast_le.2 hk)))

theorem factPrime95 : FactPrimeFieldWittPtImp := by
  intro p _ K _ ι κ φ n k k' r τ γ v a g h t w ℓ u 𝒳 hk _ fn94 ha hg ht hw _ hℓ x2 x3 x4 hX hgh x5
  have hk' : (2 * k + 2 : ℝ) ≤ k' := by exact_mod_cast hk
  have h8 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN := relSpan_le_relSpan3 (K := K) (ι := ι) (n := n) (show k ≤ k' by omega) r
  have h9 : ∀ Y, Y ∈ wtLE p _ K 1 k → Y ∈ wtLE p _ K τ (γ 0) →
      g * Y ∈ Arithmetic2.relSpan p K n k r * wtLE p _ K 1 k → Y ∈ Arithmetic2.null p K n k' r τ γ (absOneNone v
          u) 1 := by
    intro Y hY x6 h6
    refine mem_null_add_one2 (j := 0) (wtLE_dep_le_wtLE (by linarith) hY) x6 ?_
    rintro (_ | _)
    · refine mem_mul_wtLE_dep3 (sup_le (le_sup_left.trans le_sup_left)
        (hN.trans (le_sup_right.trans le_sup_left))) le_rfl ?_
      exact mem_span_mul_wtLE le_rfl fn94 ha hY h6 (by linarith) (by linarith)
        (by linarith)
    · exact mem_span_one_alg _ _ (wtLE_dep_le_wtLE (by linarith) hY)
  have h10 : 𝒳 ≤ Arithmetic2.null p K n k' r τ γ (absOneNone v u) 2 := by
    intro X x7
    refine mem_null_add_one2 (j := 1) (wtLE_dep_le_wtLE (by linarith) (x3 x7)) (x4 x7) ?_
    rintro (_ | f)
    · exact mem_span_one_alg _ _ (wtLE_dep_le_wtLE (by linarith) (x3 x7))
    obtain ⟨B, hB, hY, x6, h6⟩ := hX f X x7
    rw [show X = u f * B + (X - u f * B) by ring]
    refine add_mem ?_ (mem_mul_wtLE_dep3 le_sup_right le_rfl
      (mem_mul_wtLE_dep (by linarith) (h9 _ hY x6 h6)))
    exact mem_mul2 (le_sup_left.trans le_sup_left) (wtLE_dep_le_wtLE (by linarith))
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (u f)) hB)
  refine mem_null_add_one2 (j := 2) (wtLE_dep_le_wtLE (by linarith) hℓ) x2 ?_
  rintro (_ | _)
  · have h11 : g * ℓ ∈ (𝒳 ⊔ Arithmetic2.relSpan p K n k r ⊔ Submodule.span K {v}) * wtLE p _ K 1 (k +
      1) := by
      rw [show g * ℓ = (g * h) * t + v * (g * w) + (ℓ - (t * h + v * w)) * g by ring]
      refine add_mem (add_mem ?_ ?_) ?_
      · exact mem_mul_wtLE_dep3 le_sup_left le_rfl (mul_mem_mul_wtLE hgh ht)
      · exact mem_mul2 le_sup_right le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) (mul_mem_wtLE_dep_add hg hw))
      · exact mem_mul_wtLE_dep3 (le_sup_right.trans le_sup_left) (by linarith)
          (Submodule.mul_mem_mul x5 hg)
    refine mem_mul_wtLE_dep3 ?_ le_rfl (mem_span_mul_wtLE
      (le_sup_right.trans le_sup_left) fn94 ha hℓ h11 (by linarith) (by linarith) (by linarith))
    exact sup_le (le_sup_left.trans le_sup_left) (sup_le (sup_le (h10.trans le_sup_right)
      (hN.trans (le_sup_right.trans le_sup_left))) (le_sup_left.trans le_sup_left))
  · exact mem_span_one_alg _ _ (wtLE_dep_le_wtLE (by linarith) hℓ)

end ExplicitBounds2.NSEq
