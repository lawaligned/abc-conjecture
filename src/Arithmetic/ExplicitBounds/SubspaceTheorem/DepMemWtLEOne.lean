import Arithmetic.Criterion
import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2
open CoreLib.JetTheory.Jet MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section degrees
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

omit [Fact p.Prime] in
private theorem wdeg_one_eq_sum (a : Mon dep) :
    wdeg p 1 a = ∑ v ∈ a.support, (a v : ℝ) * varWt p v := by
  rw [wdeg, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul, Pi.one_apply, one_mul]

private theorem one_alg_mem_wtLE : (1 : Alg K dep) ∈ wtLE p dep K 1 0 := by
  simpa using pow_mem_wtLE_dep (Submodule.zero_mem (wtLE p dep K 1 0)) 0

private theorem one_alg_dep_mem_wtEq_dep_one : (1 : Alg K dep) ∈ wtEq p dep K 1 0 := by
  simpa using pow_mem_wtEq_dep_mul (Submodule.zero_mem (wtEq p dep K 1 0)) 0

private theorem prod_mem_pow_mem_wtLE_one {σ : Type} (s : Finset σ) (f : σ → Alg K dep) (e : σ → ℕ)
    (β : σ → ℝ) (h : ∀ v ∈ s, f v ∈ wtLE p dep K 1 (β v)) :
    ∏ v ∈ s, f v ^ e v ∈ wtLE p dep K 1 (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_alg_mem_wtLE
  | insert v s fn94 ih =>
    rw [Finset.prod_insert fn94, Finset.sum_insert fn94]
    exact mul_mem_wtLE_dep_add (pow_mem_wtLE_dep (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

private theorem prod_mem_pow_mem_wtEq_dep_one {σ : Type} (s : Finset σ) (f : σ → Alg K dep) (e : σ → ℕ)
    (β : σ → ℝ) (h : ∀ v ∈ s, f v ∈ wtEq p dep K 1 (β v)) :
    ∏ v ∈ s, f v ^ e v ∈ wtEq p dep K 1 (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_alg_dep_mem_wtEq_dep_one
  | insert v s fn94 ih =>
    rw [Finset.prod_insert fn94, Finset.sum_insert fn94]
    exact mul_mem_wtEq_dep (pow_mem_wtEq_dep_mul (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

private theorem wtLE2 {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : Alg K dep} (hQ : Q ∈ wtLE p dep K 1 γ) :
    Q ∈ wtLE p dep K 1 γ' :=
  mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 hQ a ha).trans hγ

private theorem mem_wtLE_dep5 {γ : ℝ} {Q : Alg K dep} (hQ : Q ∈ wtEq p dep K 1 γ) :
    Q ∈ wtLE p dep K 1 γ :=
  mem_wtLE_dep_iff.2 fun a ha => (mem_wtEq_dep_iff.1 hQ a ha).le

private theorem monomial_one_alg_dep_mem_wtEq_dep (I : Mon dep) :
    (monomial I 1 : Alg K dep) ∈ wtEq p dep K 1 (wdeg p 1 I) :=
  mem_wtEq_dep_iff.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

private theorem eq_zero27 {γ : ℝ} (hγ : γ < 0) {Q : Alg K dep}
    (hQ : Q ∈ wtEq p dep K 1 γ) : Q = 0 := by
  refine support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
  have h0 := zero_le36 (p := p) (ω := 1) (fun _ => zero_le_one) a
  rw [mem_wtEq_dep_iff.1 hQ a ha] at h0
  exact absurd h0 (not_le.2 hγ)
end degrees

section values
variable {K : Type} [Field K] {ι ι' : Type} (dep : ι → ℕ) (arg9 : ι' → ℕ)

theorem dep_mem_wtLE_one (z : WittPt p ι (Alg K arg9)) {c : ℝ} (hc : 0 ≤ c)
    (hz : ∀ l, ∀ j < dep l,
      (z l).coeff j ∈ wtLE p arg9 K 1 (c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : Alg K dep} {γ : ℝ} (hQ : Q ∈ wtLE p dep K 1 γ) : ev K dep z Q ∈ wtLE p arg9 K 1 (c * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (wtLE2 ?_ (prod_mem_pow_mem_wtLE_one a.support _ a (fun v => c * varWt p v)
    fun v _ => hz v.1.1 v.1.2 v.2))
  calc ∑ v ∈ a.support, (a v : ℝ) * (c * varWt p v) = c * wdeg p 1 a := by
        rw [wdeg_one_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ c * γ := mul_le_mul_of_nonneg_left (mem_wtLE_dep_iff.1 hQ a ha) hc

theorem dep_mem_wtEq_one (z : WittPt p ι (Alg K arg9)) {c : ℝ}
    (hz : ∀ l, ∀ j < dep l,
      (z l).coeff j ∈ wtEq p arg9 K 1 (c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : Alg K dep} {γ : ℝ} (hQ : Q ∈ wtEq p dep K 1 γ) : ev K dep z Q ∈ wtEq p arg9 K 1 (c * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have h := prod_mem_pow_mem_wtEq_dep_one a.support _ a (fun v => c * varWt p v) fun v _ => hz v.1.1 v.1.2 v.2
  have e : ∑ v ∈ a.support, (a v : ℝ) * (c * varWt p v) = c * γ := by
    rw [← mem_wtEq_dep_iff.1 hQ a ha, wdeg_one_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e] at h
  exact h
end values

section taylor
variable {K : Type} [Field K] {ι κ : Type} {N n k : ℕ}

theorem add_sub_sum_mem (Q : Alg K fun _ : Fin N => n) {γ c : ℝ} (hQ : Q ∈ wtEq p _ K 1 γ)
    (hγ : γ ≤ k) (hc : 0 ≤ c) (h6 ε : WittPt p (Fin N) (Alg K fun _ : ι => n))
    (r : WittPt p κ (Alg K fun _ : ι => n)) (E : WittPt p (Fin N) (Alg K fun _ : κ => n))
    (h8 : ∀ j, ∀ l < n, (h6 j).coeff l ∈ wtLE p _ K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ n)))
    (hE : ∀ j, ∀ l < n, (E j).coeff l ∈ wtEq p _ K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ n))
    (hε : ∀ j,
      WittVector.truncate n (ε j) = WittVector.truncate n (WittPt.map (ev K _ r).toRingHom E j)) :
    ev K _ (h6 + ε) Q - ∑ I ∈ (field42 p _ K Q).support with wdeg p 1 I < 1,
        ev K _ h6 (D p K I Q) * ev K _ ε (monomial I 1) ∈
      relSpan p K n k r * wtLE p _ K 1 (c * γ) := by
  classical
  rw [CoreLib.JetTheory.Jet.mul_mul h6 ε Q subset_rfl,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => wdeg p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  rw [Finset.mem_filter, not_lt] at hI
  have hD := mem_wtEq_dep_sub I hQ
  by_cases h9 : wdeg p 1 I ≤ γ
  · have h10 : ev K _ ε (monomial I 1) = ev K _ r (ev K _ E (monomial I 1)) := by
      rw [CoreLib.JetTheory.Jet.eq152 (K := K) (dep := fun _ : Fin N => n) hε,
        AlgHom.toRingHom_eq_coe, eq_map_ringHom]
    have h11 : ev K _ E (monomial I 1) ∈ wtEq p (fun _ : κ => n) K 1 (wdeg p 1 I) := by
      have h := dep_mem_wtEq_one (fun _ : Fin N => n) (fun _ : κ => n) E (c := 1)
        (fun j l hl => by rw [one_mul]; exact hE j l hl) (monomial_one_alg_dep_mem_wtEq_dep I)
      rwa [one_mul] at h
    rw [mul_comm (ev K (fun _ : Fin N => n) h6 (D p K I Q))]
    refine Submodule.mul_mem_mul ?_ ?_
    · rw [h10]
      refine Submodule.mem_map_of_mem (f := (ev K (fun _ : κ => n) r).toLinearMap) ⟨?_, ?_⟩
      · exact mem_wtGE_dep_iff.2 fun a ha => (mem_wtEq_dep_iff.1 h11 a ha).symm ▸ hI.2
      · exact mem_wtLE_dep_iff.2 fun a ha => (mem_wtEq_dep_iff.1 h11 a ha).trans_le (h9.trans hγ)
    · refine wtLE2 ?_ (dep_mem_wtLE_one (fun _ : Fin N => n) (fun _ : ι => n) h6 hc h8
        (mem_wtLE_dep5 hD))
      exact mul_le_mul_of_nonneg_left
        (sub_le_self _ (zero_le36 (ω := 1) (fun _ => zero_le_one) I)) hc
  · rw [eq_zero27 (sub_neg.2 (not_le.1 h9)) hD, map_zero, zero_mul]
    exact Submodule.zero_mem _
end taylor

end ExplicitBounds2.SubspaceTheorem2

end
