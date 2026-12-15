module
public import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.NSEq30
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {arg9 : κ → ℕ} {K : Type} [CommRing K]

def oneVariableImp (φ : κ → ι) (h : ∀ k, arg9 k = dep (φ k)) (v : VarT arg9) : VarT dep :=
  ⟨(φ v.1.1, v.1.2), h v.1.1 ▸ v.2⟩

variable {φ : κ → ι} (h : ∀ k, arg9 k = dep (φ k))

omit [Fact p.Prime] in
theorem eq_gt_genPt_eq : ev K arg9 (fun k => genPt p dep K (φ k)) = rename (oneVariableImp φ h) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  have fn94 : v.1.2 < dep (φ v.1.1) := h v.1.1 ▸ v.2
  rw [eq_one_coeff_one, rename_X, genPt, WittVector.coeff_mk, dite_eq_left fn94]
  rfl

theorem map_rename_oneVariable_alg (k : κ) :
    WittVector.map (rename (oneVariableImp φ h) : Alg K arg9 →ₐ[K] Alg K dep).toRingHom (genPt p arg9 K k) = genPt p dep K (φ k) := by
  ext1 j
  rw [WittVector.map_coeff, genPt, genPt, WittVector.coeff_mk, WittVector.coeff_mk]
  by_cases hj : j < arg9 k
  · rw [dite_eq_left hj, dite_eq_left (h k ▸ hj)]
    exact rename_X _ _
  · rw [dite_eq_right hj, dite_eq_right (h k ▸ hj), map_zero]

omit [Fact p.Prime] in
theorem wdeg_mapDomain_oneVariable_eq (ω : ι → ℝ) (a : Mon arg9) :
    wdeg p ω (Finsupp.mapDomain (oneVariableImp φ h) a) = wdeg p (fun k => ω (φ k)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [wdeg]
  | add a b ha hb => rw [Finsupp.mapDomain_add, wdeg, wdeg, map_add, map_add]; exact congrArg₂ _ ha hb
  | single v c =>
    rw [Finsupp.mapDomain_single, wdeg, wdeg, Finsupp.weight_single, Finsupp.weight_single]
    simp only [oneVariableImp, varWt, h]

omit [Fact p.Prime] in
theorem rename_oneVariable_mem_wtLE {ω : ι → ℝ} {γ : ℝ} {Q : Alg K arg9} (hQ : Q ∈ wtLE p arg9 K (fun k => ω (φ k)) γ) :
    rename (oneVariableImp φ h) Q ∈ wtLE p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show wdeg p ω _ ≤ γ
  rw [wdeg_mapDomain_oneVariable_eq]
  exact hQ (mem_support_iff.2 hb)

variable {ω : ι → ℝ} {γ γ' : ℝ} {Q : Alg K dep}

omit [Fact p.Prime] in
theorem wdeg_single_eq_mul_one_mul_varWt (v : VarT dep) (k : ℕ) : wdeg p ω (Finsupp.single v k) = k * (ω v.1.1 * varWt p v) := by
  rw [wdeg, Finsupp.weight_single, nsmul_eq_mul]

theorem pow_alg_dep_mem_wtEq_dep_mul (v : VarT dep) (k : ℕ) : (X v ^ k : Alg K dep) ∈ wtEq p dep K ω (k * (ω v.1.1 * varWt p v)) := by
  classical
  rw [mem_wtEq_dep_iff, X_pow_eq_monomial]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), wdeg_single_eq_mul_one_mul_varWt]

theorem mem_wtLE_dep5 (hQ : Q ∈ wtEq p dep K ω γ) : Q ∈ wtLE p dep K ω γ :=
  mem_wtLE_dep_iff.2 fun a ha => (mem_wtEq_dep_iff.1 hQ a ha).le

theorem mem_wtGE_dep2 (hQ : Q ∈ wtEq p dep K ω γ) : Q ∈ wtGE p dep K ω γ :=
  mem_wtGE_dep_iff.2 fun a ha => (mem_wtEq_dep_iff.1 hQ a ha).ge

theorem mem_wtGT_dep (hQ : Q ∈ wtGE p dep K ω γ) (hγ : γ' < γ) : Q ∈ wtGT p dep K ω γ' :=
  mem_wtGT_dep_iff.2 fun a ha => hγ.trans_le (mem_wtGE_dep_iff.1 hQ a ha)

theorem mem_wtLT_dep (hQ : Q ∈ wtLE p dep K ω γ) (hγ : γ < γ') : Q ∈ wtLT p dep K ω γ' :=
  mem_wtLT_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 hQ a ha).trans_lt hγ

theorem mul_mem_wtGT_dep2 (hω : ∀ l, 0 ≤ ω l) (hQ : Q ∈ wtGT p dep K ω γ) (R : Alg K dep) : Q * R ∈ wtGT p dep K ω γ := by
  simpa using mul_mem_wtGT_dep hQ (mem_wtGE_dep_iff.2 fun a _ => zero_le36 hω a : R ∈ wtGE p dep K ω 0)

theorem mem_wtLT_dep_sub {v : VarT dep} {k : ℕ} (hQ : X v ^ k * Q ∈ wtLT p dep K ω γ) :
    Q ∈ wtLT p dep K ω (γ - k * (ω v.1.1 * varWt p v)) := by
  refine mem_wtLT_dep_iff.2 fun a ha => ?_
  have hm : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 ha
  have := mem_wtLT_dep_iff.1 hQ _ hm
  rw [wdeg_add_eq_wdeg_add_wdeg, wdeg_single_eq_mul_one_mul_varWt] at this
  linarith

theorem pow_dvd {σ : Type} {A : MvPolynomial σ K} {v : σ} {k : ℕ} (hA : ∀ a ∈ A.support, k ≤ a v) :
    X v ^ k ∣ A := by
  rw [A.as_sum, X_pow_eq_monomial]
  refine Finset.dvd_sum fun a ha => monomial_dvd_monomial.2 ⟨Or.inr ?_, one_dvd _⟩
  exact Finsupp.single_le_iff.2 (hA a ha)

theorem zero_le_indWt [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ indWt T l := by
  unfold indWt; split_ifs <;> norm_num

theorem indWt_univ_finset_eq_one [Fintype ι] [DecidableEq ι] : indWt (Finset.univ : Finset ι) = 1 := by
  funext l; simp [indWt]

variable [DecidableEq ι] {n : ℕ} {T : Finset ι}

omit [Fact p.Prime] in
theorem monotone17 : Monotone (eq59 p dep K n T).F := NSAux32.monotone_eqCarrier4 _

omit [Fact p.Prime] in
theorem algebraMap_alg_dep_mem (c : K) : algebraMap K (Alg K dep) c ∈ (eq59 p dep K n T).F 0 := NSAux32.mem_eqCarrier_zero3 _ c

theorem monotone_eqEq_dep (y : WittPt p ι K) : Monotone (eqEqCarrierVarT dep K n T y).F :=
  fun _ _ hx _ hQ => NSAux32.monotone_eqCarrier4 (R := K) (fun v : VarT dep => -(oneMemPow p n T v : ℤ)) hx hQ

theorem algebraMap_alg_dep_mem_eqEq_dep_zero (y : WittPt p ι K) (c : K) : algebraMap K (Alg K dep) c ∈ (eqEqCarrierVarT dep K n T y).F 0 := by
  show translate dep K y (algebraMap K (Alg K dep) c) ∈ (NSAux32.eqCarrierEqAbsMem K fun v : VarT dep => -(oneMemPow p n T v : ℤ)).F 0
  rw [AlgHom.commutes]
  exact NSAux32.mem_eqCarrier_zero3 _ c

theorem mem_wtLE_dep_indWt_mul_div_pow (hn : ∀ l, dep l ≤ n) {x : ℤ} (hQ : Q ∈ (eq59 p dep K n T).F x) :
    Q ∈ wtLE p dep K (indWt T) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine mem_wtLE_dep_iff.2 fun a ha => ?_
  have h1 := NSAux32.mem_eqCarrier_iff_mem_support_weight_le.1 hQ a ha
  rw [NSAux32.weight_eq_eq_weight] at h1
  have h2 : ((Finsupp.weight (oneMemPow p n T) a : ℕ) : ℝ) ≤ x := by exact_mod_cast h1
  rw [le_div_iff₀ (by positivity), ← weight_oneMem_mul_eq hn]
  gcongr

theorem translate_dep_mem_wtGE_dep_indWt_mul (hn : ∀ l, dep l ≤ n) {y : WittPt p ι K} {s : ℕ} (hQ : Q ∈ (eqEqCarrierVarT dep K n T y).F (-s)) :
    translate dep K y Q ∈ wtGE p dep K (indWt T) (s * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine mem_wtGE_dep_iff.2 fun a ha => ?_
  have h1 : s ≤ Finsupp.weight (oneMemPow p n T) a := NSAux32.mem_eqCarrier_eq_gt.1 hQ a ha
  have h2 : (s : ℝ) ≤ (Finsupp.weight (oneMemPow p n T) a : ℕ) := by exact_mod_cast h1
  rw [div_le_iff₀ (by positivity), ← weight_oneMem_mul_eq hn]
  gcongr

variable [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ}

theorem wdeg_one_eq_div (a : Mon fun _ : κ => m + 1) :
    wdeg p 1 a = (∑ l, pdeg p a l : ℕ) * p / (p : ℝ) ^ (m + 1) := by
  rw [wdeg_eq_sum_pdeg_div, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
  simp

theorem mem_wtLE_dep_mul2 (hn : ∀ l, dep l ≤ m + 1) {c : ℕ} {z : WittPt p κ (Alg K dep)}
    (hz : ∀ l, NSAux32.LeCoeffMemMulPow (eq59 p dep K (m + 1) Finset.univ) c m (z l)) {A : Alg K fun _ : κ => m + 1}
    (hA : A ∈ wtLE p _ K 1 γ) : ev K _ z A ∈ wtLE p dep K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := dep_mem (Q := A) (eq59 p dep K (m + 1) Finset.univ) monotone17 algebraMap_alg_dep_mem (z := z)
    (g := fun _ => (c : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊c * γ * (p : ℝ) ^ (m + 1) / p⌋) fun a ha => by
      have h2 := mem_wtLE_dep_iff.1 hA a ha
      rw [wdeg_one_eq_div, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp, ← Finset.mul_sum]
      push_cast at h2 ⊢
      rw [mul_assoc, mul_assoc]
      gcongr
  have h3 := mem_wtLE_dep_indWt_mul_div_pow hn h1
  rw [indWt_univ_finset_eq_one] at h3
  refine mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 h3 a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

omit [Fintype ι] in
theorem translate_dep_monomial_one (hn : ∀ l, dep l ≤ m + 1) {y : WittPt p ι K} {η : WittPt p κ (Alg K dep)}
    (hη : ∀ l, NSAux32.LeCoeffMemMulPow (eqEqCarrierVarT dep K (m + 1) T y) (-1) m (η l)) (I : Mon fun _ : κ => m + 1) :
    translate dep K y (ev K _ η (monomial I 1)) ∈ wtGE p dep K (indWt T) (wdeg p 1 I) := by
  classical
  rw [wdeg_one_eq_div]
  refine translate_dep_mem_wtGE_dep_indWt_mul hn (dep_mem _ (monotone_eqEq_dep y) (algebraMap_alg_dep_mem_eqEq_dep_zero y) (g := fun _ => -1)
    (fun l j hj => hη l j (Nat.lt_succ_iff.1 hj)) fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp

end CoreLib.JetTheory.Jet.NSEq30
