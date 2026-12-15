import Arithmetic.ExplicitBounds.NSMulDefLe.WeightVarTEqGtEq

open scoped BigOperators
noncomputable section
namespace ExplicitBounds2.NSMulDefLe
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section
variable {ι φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k : ℕ} {hn : 0 < n}
  {τ : ι → ℝ}

omit [Fact p.Prime] in
private theorem weightVar_eq_single_inrInl (m : ℕ) :
    weightVarTEqGtEq (φ := φ) (s := s) p n k τ (Finsupp.single (inrInlZeroDef n hn) m) = m := by
  rw [weightVarTEqGtEq, Finsupp.weight_single]
  simp [inrInlZeroDef, inrInlDef, absInlEqGtMulDef]

omit [Fact p.Prime] in
private theorem weightVar_add_eq_weightVar (a b : Mon (fun _ : UnitFinAbbrev ι φ s => n)) :
    weightVarTEqGtEq p n k τ (a + b) = weightVarTEqGtEq p n k τ a + weightVarTEqGtEq p n k τ b :=
  map_add _ a b

omit [Fact p.Prime] in
private theorem sumMem_eq_sum_mem_monomial_add_single (N : ℕ) (F : Alg K (fun _ : UnitFinAbbrev ι φ s => n))
    {S : Finset (Mon (fun _ : UnitFinAbbrev ι φ s => n))} (hS : F.support ⊆ S) :
    sumMemSupportMonomialAdd p K n k hn τ N F = ∑ a ∈ S,
      monomial (a + Finsupp.single (inrInlZeroDef n hn) (N - weightVarTEqGtEq p n k τ a)) (F.coeff a) :=
  Finset.sum_subset hS fun a _ ha => by rw [notMem_support_iff.mp ha, monomial_zero]

omit [Fact p.Prime] in
theorem sumMem_add_eq_sumMem_add_sumMem (N : ℕ) (F G : Alg K (fun _ : UnitFinAbbrev ι φ s => n)) :
    sumMemSupportMonomialAdd p K n k hn τ N (F + G) =
      sumMemSupportMonomialAdd p K n k hn τ N F + sumMemSupportMonomialAdd p K n k hn τ N G := by
  classical
  have hS : (F + G).support ⊆ F.support ∪ G.support := fun a ha => by
    contrapose! ha
    simp_all [Finset.mem_union, not_or]
  rw [sumMem_eq_sum_mem_monomial_add_single N _ hS,
    sumMem_eq_sum_mem_monomial_add_single N F Finset.subset_union_left,
    sumMem_eq_sum_mem_monomial_add_single N G Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => map_add _ _ _

omit [Fact p.Prime] in
theorem sumMem_smul_eq_smul (N : ℕ) (c : K) (F : Alg K (fun _ : UnitFinAbbrev ι φ s => n)) :
    sumMemSupportMonomialAdd p K n k hn τ N (c • F) = c • sumMemSupportMonomialAdd p K n k hn τ N F := by
  rw [sumMem_eq_sum_mem_monomial_add_single N _ support_smul, sumMemSupportMonomialAdd, Finset.smul_sum]
  simp only [coeff_smul, smul_monomial]

private def eqSumMemMap_add' (N : ℕ) :
    Alg K (fun _ : UnitFinAbbrev ι φ s => n) →ₗ[K] Alg K (fun _ : UnitFinAbbrev ι φ s => n) where
  toFun := sumMemSupportMonomialAdd p K n k hn τ N
  map_add' := sumMem_add_eq_sumMem_add_sumMem N
  map_smul' := sumMem_smul_eq_smul N

omit [Fact p.Prime] in
private theorem sumMem_sum_mem_eq_sum_mem_sumMem {α : Type*} (N : ℕ) (S : Finset α)
    (f : α → Alg K (fun _ : UnitFinAbbrev ι φ s => n)) :
    sumMemSupportMonomialAdd p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, sumMemSupportMonomialAdd p K n k hn τ N (f i) :=
  map_sum (eqSumMemMap_add' (p := p) (k := k) (hn := hn) (τ := τ) N) f S

omit [Fact p.Prime] in
private theorem sumMem_monomial_eq_monomial_add_single_inrInl (N : ℕ) (b : Mon (fun _ : UnitFinAbbrev ι φ s => n)) (c : K) :
    sumMemSupportMonomialAdd p K n k hn τ N (monomial b c) =
      monomial (b + Finsupp.single (inrInlZeroDef n hn) (N - weightVarTEqGtEq p n k τ b)) c := by
  classical
  rw [sumMem_eq_sum_mem_monomial_add_single N _ support_monomial_subset, Finset.sum_singleton]
  simp

omit [Fact p.Prime] in
private theorem sumMem_mem_restrictSupport (N : ℕ) (F : Alg K (fun _ : UnitFinAbbrev ι φ s => n))
    {S : Set (Mon (fun _ : UnitFinAbbrev ι φ s => n))}
    (h : ∀ a ∈ F.support,
      a + Finsupp.single (inrInlZeroDef n hn) (N - weightVarTEqGtEq p n k τ a) ∈ S) :
    sumMemSupportMonomialAdd p K n k hn τ N F ∈ restrictSupport K S :=
  Submodule.sum_mem _ fun a ha => (mem_restrictSupport_iff K).mpr fun x hx => by
    rw [Finset.mem_singleton.mp (support_monomial_subset (Finset.mem_coe.mp hx))]
    exact h a ha

omit [Fact p.Prime] in
private theorem weightVar_le {N : ℕ}
    {F : Alg K (fun _ : UnitFinAbbrev ι φ s => n)} (hF : F ∈ abs2 p K n k τ N)
    {a : Mon (fun _ : UnitFinAbbrev ι φ s => n)} (ha : a ∈ F.support) :
    weightVarTEqGtEq p n k τ a ≤ N :=
  (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)

omit [Fact p.Prime] in
theorem sumMem_add_mul_eq {N N' : ℕ} {F G : Alg K (fun _ : UnitFinAbbrev ι φ s => n)}
    (hF : F ∈ abs2 p K n k τ N) (hG : G ∈ abs2 p K n k τ N') :
    sumMemSupportMonomialAdd p K n k hn τ (N + N') (F * G) =
      sumMemSupportMonomialAdd p K n k hn τ N F * sumMemSupportMonomialAdd p K n k hn τ N' G := by
  have hFG : F * G =
      ∑ a ∈ F.support, ∑ b ∈ G.support, monomial (a + b) (F.coeff a * G.coeff b) := by
    conv_lhs => rw [F.as_sum, G.as_sum]
    simp only [Finset.sum_mul_sum, monomial_mul_monomial]
  rw [hFG, sumMem_eq_sum_mem_monomial_add_single N F subset_rfl,
    sumMem_eq_sum_mem_monomial_add_single N' G subset_rfl, Finset.sum_mul_sum, sumMem_sum_mem_eq_sum_mem_sumMem]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [sumMem_sum_mem_eq_sum_mem_sumMem]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [sumMem_monomial_eq_monomial_add_single_inrInl]
  have := weightVar_le hF ha
  have := weightVar_le hG hb
  rw [monomial_mul_monomial, weightVar_add_eq_weightVar,
    show N + N' - (weightVarTEqGtEq p n k τ a + weightVarTEqGtEq p n k τ b) =
      (N - weightVarTEqGtEq p n k τ a) + (N' - weightVarTEqGtEq p n k τ b) by omega,
    Finsupp.single_add, add_add_add_comm]

omit [Fact p.Prime] in
theorem sumMem_eq_one_eq (N : ℕ) :
    sumMemSupportMonomialAdd (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (inrInlZeroDef n hn) ^ N := by
  rw [← C_1, C_apply, sumMem_monomial_eq_monomial_add_single_inrInl, X_pow_eq_monomial]
  simp [weightVarTEqGtEq]

omit [Fact p.Prime] in
theorem sumMem_mem_restrictSupport2 {N : ℕ} {F : Alg K (fun _ : UnitFinAbbrev ι φ s => n)}
    (hF : F ∈ abs2 p K n k τ N) :
    sumMemSupportMonomialAdd p K n k hn τ N F ∈ restrictSupportAbsWeightVar p K n k τ N := by
  refine sumMem_mem_restrictSupport N F fun a ha => ?_
  have := weightVar_le hF ha
  simp only [Set.mem_ofPred_eq, weightVar_add_eq_weightVar, weightVar_eq_single_inrInl]
  omega

private theorem wdeg_add_single_inrInl (ω : UnitFinAbbrev ι φ s → ℝ)
    (a : Mon (fun _ : UnitFinAbbrev ι φ s => n)) (m : ℕ) :
    wdeg p ω (a + Finsupp.single (inrInlZeroDef n hn) m) =
      wdeg p ω a + m * (ω inrInlDef / (p : ℝ) ^ (n - 1)) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have h6 : varWt p (inrInlZeroDef (ι := ι) (φ := φ) (s := s) n hn) = 1 / (p : ℝ) ^ (n - 1) := by
    simp only [varWt, inrInlZeroDef, zero_add, pow_one, hpn]
    field_simp
  rw [wdeg, wdeg, map_add, Finsupp.weight_single, nsmul_eq_mul, h6, mul_one_div]
  rfl

theorem sumMem_mem_wtLE_one {N : ℕ} {F : Alg K (fun _ : UnitFinAbbrev ι φ s => n)} {d : ℝ}
    (hF : F ∈ wtLE p _ K 1 d) :
    sumMemSupportMonomialAdd p K n k hn τ N F ∈ wtLE p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) := by
  refine sumMem_mem_restrictSupport N F fun a ha => ?_
  have h1 : wdeg p 1 a ≤ d := (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)
  have h2 : ((N - weightVarTEqGtEq p n k τ a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  simp only [Set.mem_ofPred_eq, wdeg_add_single_inrInl, Pi.one_apply, mul_one_div]
  gcongr

theorem sumMem_mem_wtLE_absInr {N : ℕ} {F : Alg K (fun _ : UnitFinAbbrev ι φ s => n)}
    {d : ℝ}
    (hF : F ∈ wtLE p _ K (absInrEqGtOne (ι := ι) (φ := φ) (s := s)) d) :
    sumMemSupportMonomialAdd p K n k hn τ N F ∈ wtLE p _ K absInrEqGtOne d := by
  refine sumMem_mem_restrictSupport N F fun a ha => ?_
  rw [Set.mem_ofPred_eq, wdeg_add_single_inrInl]
  simpa [absInrEqGtOne, inrInlDef] using
    (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)

omit [Fact p.Prime] in
private theorem eq_absInl (l : UnitFinAbbrev ι φ s) :
    fn96 n k τ l = absInlEqGtMulDef n k τ l := by
  rcases l with l | _ | _ <;> simp [fn96, absInlEqGtMulDef]

private theorem wdeg_eq_weightVar_div (a : Mon (fun _ : UnitFinAbbrev ι φ s => n)) :
    wdeg p (fn96 n k τ) a = (weightVarTEqGtEq p n k τ a : ℝ) / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [wdeg, weightVarTEqGtEq, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.zero_lt_of_lt hj)]
  simp only [varWt, eq_absInl, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, hpn, pow_succ]
  field_simp
  push_cast
  ring

theorem mem_wtLE_iff_mem (E : ℕ) (F : Alg K (fun _ : UnitFinAbbrev ι φ s => n)) :
    F ∈ wtLE p _ K (fn96 n k τ) E ↔ F ∈ abs2 p K n k τ (p ^ (n - 1) * E) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have h6 : {a : Mon (fun _ : UnitFinAbbrev ι φ s => n) | wdeg p (fn96 n k τ) a ≤ E} =
      {a | weightVarTEqGtEq p n k τ a ≤ p ^ (n - 1) * E} := by
    ext a
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, wdeg_eq_weightVar_div, div_le_iff₀ hp, mul_comm]
    exact_mod_cast Iff.rfl
  rw [wtLE, abs2, h6]

omit [Fact p.Prime] in
private theorem aevalOne_monomial_add_single (e : Mon (fun _ : UnitFinAbbrev ι φ s => n))
    (he : e (inrInlZeroDef n hn) = 0) (m : ℕ) (c : K) :
    aevalOne K n hn (monomial (e + Finsupp.single (inrInlZeroDef n hn) m) c) = monomial e c := by
  have h1 : aevalOne K n hn (X (inrInlZeroDef (ι := ι) (φ := φ) (s := s) n hn)) = 1 := by
    simp [aevalOne]
  rw [monomial_add_single, map_mul, map_pow, h1, one_pow, mul_one, aevalOne, aeval_monomial,
    monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v fn94 => ?_
  have : v ≠ inrInlZeroDef n hn := by rintro rfl; exact Finsupp.mem_support_iff.mp fn94 he
  simp [this]

omit [Fact p.Prime] in
theorem sumMem_aevalOne_eq {N : ℕ} {G : Alg K (fun _ : UnitFinAbbrev ι φ s => n)}
    (hG : G ∈ restrictSupportAbsWeightVar p K n k τ N) :
    sumMemSupportMonomialAdd p K n k hn τ N (aevalOne K n hn G) = G := by
  classical
  conv_rhs => rw [G.as_sum]
  conv_lhs => rw [G.as_sum, map_sum, sumMem_sum_mem_eq_sum_mem_sumMem]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hw : weightVarTEqGtEq p n k τ b = N :=
    (mem_restrictSupport_iff K).mp hG (Finset.mem_coe.mpr hb)
  have hsplit := Finsupp.erase_add_single (inrInlZeroDef n hn) b
  rw [← hsplit, weightVar_add_eq_weightVar, weightVar_eq_single_inrInl] at hw
  conv_lhs => rw [← hsplit]
  rw [aevalOne_monomial_add_single _ Finsupp.erase_same, sumMem_monomial_eq_monomial_add_single_inrInl,
    show N - weightVarTEqGtEq p n k τ (b.erase (inrInlZeroDef n hn)) = b (inrInlZeroDef n hn) by omega,
    hsplit]

end

end ExplicitBounds2.NSMulDefLe
