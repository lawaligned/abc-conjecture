module
public import Arithmetic.CoreLib.JetTheory.SpanAbsExistsMonDep

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.AuxPoly
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fintype ι] [DecidableEq ι] in
theorem spanAbs_le_spanAbs3 {c c' : ℝ} (h : c ≤ c') (Q : Alg K dep) : spanAbsExistsMonDep p c Q ≤ spanAbsExistsMonDep p c' Q :=
  Ideal.span_mono fun _ ⟨I, hI, hx⟩ => ⟨I, hI.trans h, hx⟩

omit [Fintype ι] [DecidableEq ι] in
theorem mem34 {c : ℝ} {I : Mon dep} (h : wdeg p 1 I ≤ c) (Q : Alg K dep) : D p K I Q ∈ spanAbsExistsMonDep p c Q :=
  Ideal.subset_span ⟨I, h, rfl⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem wdeg_zero_mon_dep_eq_zero (ω : ι → ℝ) : wdeg p ω (0 : Mon dep) = 0 := map_zero _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem wdeg_single_eq_mul_one_mul_varWt (v : VarT dep) (k : ℕ) : wdeg p 1 (Finsupp.single v k) = k * varWt p v :=
  (Finsupp.weight_single _ v k).trans (by rw [nsmul_eq_mul, Pi.one_apply, one_mul])

omit [Fintype ι] [DecidableEq ι] in
theorem mem_spanAbs2 {c : ℝ} (h : 0 ≤ c) (Q : Alg K dep) : Q ∈ spanAbsExistsMonDep p c Q := by
  have h0 : D p K (0 : Mon dep) Q ∈ spanAbsExistsMonDep p c Q := mem34 (by rw [wdeg_zero_mon_dep_eq_zero]; exact h) Q
  rwa [zero_eq8] at h0

omit [Fintype ι] [DecidableEq ι] in
theorem zero_le_wdeg_one2 (a : Mon dep) : 0 ≤ wdeg p 1 a := zero_le36 (fun _ => zero_le_one) a

theorem wdeg_one_eq_wdeg {I J L : Mon dep} (h : pdeg p L = pdeg p I + pdeg p J) : wdeg p 1 L = wdeg p 1 I + wdeg p 1 J := by
  rw [wdeg_eq_sum_pdeg_div, wdeg_eq_sum_pdeg_div, wdeg_eq_sum_pdeg_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h, Pi.add_apply, Nat.cast_add]
  ring

theorem mem_spanAbs_wdeg_one (I J : Mon dep) (Q : Alg K dep) : D p K I (D p K J Q) ∈ spanAbsExistsMonDep p (wdeg p 1 J + wdeg p 1 I) Q := by
  rw [← Module.End.mul_apply, mul_eq_sum_mem_monAbs_eq_pdeg, LinearMap.sum_apply]
  refine Ideal.sum_mem _ fun L hL => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hL
  rw [LinearMap.smul_apply, smul_eq_C_mul]
  exact Ideal.mul_mem_left _ _ (mem34 (by rw [wdeg_one_eq_wdeg hL, add_comm]) Q)

theorem mem_spanAbs_add_wdeg {c : ℝ} {Q R : Alg K dep} (h : R ∈ spanAbsExistsMonDep p c Q) (I : Mon dep) :
    D p K I R ∈ spanAbsExistsMonDep p (c + wdeg p 1 I) Q := by
  induction h using Submodule.span_induction generalizing I with
  | mem x hx =>
    obtain ⟨J, tendstoAtTop, rfl⟩ := hx
    exact spanAbs_le_spanAbs3 (by linarith) Q (mem_spanAbs_wdeg_one I J Q)
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ (hx I) (hy I)
  | smul A x _ hx =>
    rw [smul_eq_mul, mul_eq_sum_mem2]
    refine Ideal.sum_mem _ fun q hq => Ideal.mul_mem_left _ _ (spanAbs_le_spanAbs3 ?_ Q (hx q.2))
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, wdeg_add_eq_wdeg_add_wdeg]
    linarith [zero_le_wdeg_one2 (p := p) q.1]

theorem pow_mem_spanAbs_mul_wdeg_one (I : Mon dep) (k : ℕ) (Q : Alg K dep) : (D p K I ^ k) Q ∈ spanAbsExistsMonDep p (k * wdeg p 1 I) Q := by
  induction k with
  | zero => simpa using mem_spanAbs2 le_rfl Q
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul]
    exact mem_spanAbs_add_wdeg ih I

theorem pow_mem_wtEq_dep (I : Mon dep) (k : ℕ) {Q : Alg K dep} {γ : ℝ} (h : Q ∈ wtEq p dep K 1 γ) :
    (D p K I ^ k) Q ∈ wtEq p dep K 1 (γ - k * wdeg p 1 I) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact mem_wtEq_dep_sub I ih

omit [Fintype ι] [DecidableEq ι] in
theorem zero_le23 {Q : Alg K dep} {γ : ℝ} (hQ : Q ≠ 0) (h : Q ∈ wtEq p dep K 1 γ) : 0 ≤ γ := by
  obtain ⟨a, ha⟩ := support_nonempty.2 hQ
  rw [← mem_wtEq_dep_iff.1 h a ha]
  exact zero_le_wdeg_one2 a

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem monomial_dep_mem_wtEq_dep (ω : ι → ℝ) (a : Mon dep) (c : K) : monomial a c ∈ wtEq p dep K ω (wdeg p ω a) := by
  classical
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  rfl

section field17
open Classical in
variable (p dep K) in
def comp (δ : ℝ) : Alg K dep →ₗ[K] Alg K dep :=
  weightedHomogeneousComponent (fun v : VarT dep => (1 : ι → ℝ) v.1.1 * varWt p v) δ

omit [Fintype ι] [DecidableEq ι] in
theorem isWeightedHomogeneous {Q : Alg K dep} {γ : ℝ} (h : Q ∈ wtEq p dep K 1 γ) :
    IsWeightedHomogeneous (fun v : VarT dep => (1 : ι → ℝ) v.1.1 * varWt p v) Q γ :=
  fun a ha => mem_wtEq_dep_iff.1 h a (mem_support_iff.2 ha)

omit [Fintype ι] [DecidableEq ι] in
theorem comp_dep_eq {Q : Alg K dep} {γ : ℝ} (h : Q ∈ wtEq p dep K 1 γ) : comp p dep K γ Q = Q :=
  (isWeightedHomogeneous h).weightedHomogeneousComponent_same

omit [Fintype ι] [DecidableEq ι] in
theorem comp_dep_eq_zero {Q : Alg K dep} {γ δ : ℝ} (h : Q ∈ wtEq p dep K 1 γ) (hδ : δ ≠ γ) : comp p dep K δ Q = 0 :=
  (isWeightedHomogeneous h).weightedHomogeneousComponent_ne δ hδ

theorem comp_dep_mul_mem {c γ δ : ℝ} {Q R : Alg K dep} (hQ : Q ∈ wtEq p dep K 1 γ) (h : R ∈ spanAbsExistsMonDep p c Q) (B : Alg K dep) :
    comp p dep K δ (R * B) ∈
      Submodule.span K {x | ∃ I : Mon dep, wdeg p 1 I ≤ c ∧ ∃ A ∈ wtLE p dep K 1 δ, x = D p K I Q * A} := by
  induction h using Submodule.span_induction generalizing B with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    induction B using MvPolynomial.induction_on' with
    | add B B' hB hB' => rw [mul_add, map_add]; exact Submodule.add_mem _ hB hB'
    | monomial a b =>
      by_cases h0 : D p K I Q = 0
      · rw [h0, zero_mul, map_zero]; exact Submodule.zero_mem _
      have hD := mem_wtEq_dep_sub I hQ
      have hx := mul_mem_wtEq_dep hD (monomial_dep_mem_wtEq_dep 1 a b)
      by_cases hδ : δ = γ - wdeg p 1 I + wdeg p 1 a
      · rw [← hδ] at hx
        rw [comp_dep_eq hx]
        refine Submodule.subset_span ⟨I, hI, _, mem_wtLE_dep_iff.2 fun a' ha' => ?_, rfl⟩
        linarith [mem_wtEq_dep_iff.1 (monomial_dep_mem_wtEq_dep (p := p) 1 a b) a' ha', zero_le23 h0 hD]
      · rw [comp_dep_eq_zero hx hδ]; exact Submodule.zero_mem _
  | zero => rw [zero_mul, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul, map_add]; exact Submodule.add_mem _ (hx B) (hy B)
  | smul A x _ hx =>
    rw [smul_eq_mul, mul_comm A, mul_assoc]
    exact hx _
end field17

end CoreLib.JetTheory.Jet.AuxPoly
