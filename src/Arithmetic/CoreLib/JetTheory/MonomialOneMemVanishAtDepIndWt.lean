module
public import Arithmetic.CoreLib.JetTheory.IInfFinImp

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.NSAevalSubZero
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω ω' : ι → ℝ} {γ γ' : ℝ} {Q R : Alg K dep}

theorem mem_wtLE_dep7 (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ wtLE p dep K ω' γ) : Q ∈ wtLE p dep K ω γ' :=
  mem_wtLE_dep_iff.2 fun a ha => ((wdeg_le_wdeg2 hω a).trans (mem_wtLE_dep_iff.1 h a ha)).trans hγ

theorem mem_wtLT_dep2 (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ wtLT p dep K ω' γ) : Q ∈ wtLT p dep K ω γ' :=
  mem_wtLT_dep_iff.2 fun a ha => ((wdeg_le_wdeg2 hω a).trans_lt (mem_wtLT_dep_iff.1 h a ha)).trans_le hγ

theorem mem_wtLE_dep6 (h : Q ∈ wtLT p dep K ω γ) : Q ∈ wtLE p dep K ω γ :=
  mem_wtLE_dep_iff.2 fun a ha => (mem_wtLT_dep_iff.1 h a ha).le

theorem mem_wtLE_dep5 (h : Q ∈ wtEq p dep K ω γ) : Q ∈ wtLE p dep K ω γ :=
  mem_wtLE_dep_iff.2 fun a ha => (mem_wtEq_dep_iff.1 h a ha).le

theorem mem_wtGE_dep2 (h : Q ∈ wtEq p dep K ω γ) : Q ∈ wtGE p dep K ω γ :=
  mem_wtGE_dep_iff.2 fun a ha => (mem_wtEq_dep_iff.1 h a ha).ge

theorem mem_wtGT_dep (hγ : γ' < γ) (h : Q ∈ wtGE p dep K ω γ) : Q ∈ wtGT p dep K ω γ' :=
  mem_wtGT_dep_iff.2 fun a ha => hγ.trans_le (mem_wtGE_dep_iff.1 h a ha)

theorem mem_wtGE_dep_zero (hω : ∀ l, 0 ≤ ω l) (Q : Alg K dep) : Q ∈ wtGE p dep K ω 0 :=
  mem_wtGE_dep_iff.2 fun a _ => zero_le36 hω a

theorem alg_dep_mem_wtEq_dep_one_mul (ω : ι → ℝ) (v : VarT dep) : (X v : Alg K dep) ∈ wtEq p dep K ω (ω v.1.1 * varWt p v) :=
  mem_wtEq_dep_iff.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    simp [this, wdeg, Finsupp.weight_apply]

omit [Fact p.Prime] in
theorem wdeg_eq_gt_eq_mul_wdeg_one (τ : ℝ) (a : Mon dep) : wdeg p (fun _ => τ) a = τ * wdeg p 1 a := by
  simp only [wdeg, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun v _ => by ring

variable [DecidableEq ι]

theorem zero_le_indWt (T : Finset ι) (l : ι) : 0 ≤ indWt T l := by
  unfold indWt; split_ifs <;> norm_num

theorem indWt_le_one_imp (T : Finset ι) (l : ι) : indWt T l ≤ (1 : ι → ℝ) l := by
  unfold indWt; split_ifs <;> norm_num

theorem indWt_univ_finset_eq_one [Fintype ι] : indWt (Finset.univ : Finset ι) = 1 := by
  funext l; simp [indWt]

omit [Fact p.Prime] in
private theorem weight_eq_eq_weight (n : ℕ) (T : Finset ι) (a : Mon dep) :
    Finsupp.weight (fun v => (oneMemPow p n T v : ℤ)) a = (Finsupp.weight (oneMemPow p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

omit [Fact p.Prime] in
private theorem weight_eq_gt_sub_eq_sub (n : ℕ) (T : Finset ι) (a : Mon dep) :
    Finsupp.weight (fun v => -(oneMemPow p n T v : ℤ)) a = -(Finsupp.weight (oneMemPow p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

theorem mem_wtLE_dep_indWt_mul_div_pow {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {k : ℤ} (h : Q ∈ (eq59 p dep K n T).F k) :
    Q ∈ wtLE p dep K (indWt T) (k * p / (p : ℝ) ^ n) := mem_wtLE_dep_iff.2 fun a ha => by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := NSAux32.mem_eqCarrier_iff_mem_support_weight_le.1 h a ha
  rw [weight_eq_eq_weight] at h1
  have h2 : ((Finsupp.weight (oneMemPow p n T) a : ℕ) : ℝ) ≤ k := by exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), ← weight_oneMem_mul_eq hn]
  exact mul_le_mul_of_nonneg_right h2 hp.le

theorem translate_dep_mem_wtGE_dep_indWt_mul {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {y : WittPt p ι K} {k : ℤ}
    (h : Q ∈ (eqEqCarrierVarT dep K n T y).F (-k)) :
    translate dep K y Q ∈ wtGE p dep K (indWt T) (k * p / (p : ℝ) ^ n) := mem_wtGE_dep_iff.2 fun a ha => by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := NSAux32.mem_eqCarrier_iff_mem_support_weight_le.1 h a ha
  rw [weight_eq_gt_sub_eq_sub, neg_le_neg_iff] at h1
  have h2 : (k : ℝ) ≤ ((Finsupp.weight (oneMemPow p n T) a : ℕ) : ℝ) := by exact_mod_cast h1
  rw [div_le_iff₀ (pow_pos hp n), ← weight_oneMem_mul_eq hn]
  exact mul_le_mul_of_nonneg_right h2 hp.le

section point
variable {d m : ℕ}

theorem monomial_mem_mul {S : Type} [CommRing S] [Algebra K S] {Φ : NSAux32.RFiltration S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : WittPt p (Fin d) S} {g : ℤ} (hz : ∀ l, NSAux32.LeCoeffMemMulPow Φ g m (z l))
    (I : Mon (constDep d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (pdeg p I l : ℤ)) :=
  dep_mem Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

private theorem mul_sum_pdeg_mul (g : ℤ) (I : Mon (constDep d (m + 1))) :
    ((g * ∑ l, (pdeg p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * wdeg p 1 I := by
  rw [wdeg_eq_sum_pdeg_div]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem monomial_mem_wtLE_dep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : WittPt p (Fin d) (Alg K dep)} {g : ℤ}
    (hz : ∀ l, NSAux32.LeCoeffMemMulPow (eq59 p dep K (m + 1) T) g m (z l)) (I : Mon (constDep d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ wtLE p dep K (indWt T) (g * wdeg p 1 I) := by
  rw [← mul_sum_pdeg_mul]
  exact mem_wtLE_dep_indWt_mul_div_pow hn (monomial_mem_mul (Φ := eq59 p dep K (m + 1) T) (NSAux32.monotone_eqCarrier4 _)
    (fun c => NSAux32.mem_eqCarrier_zero3 _ c) hz I c)

theorem mem_wtLE_dep_mul2 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : WittPt p (Fin d) (Alg K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, NSAux32.LeCoeffMemMulPow (eq59 p dep K (m + 1) T) g m (z l)) {A : Alg K (constDep d (m + 1))}
    (hA : A ∈ wtLE p _ K 1 γ) : ev K _ z A ∈ wtLE p dep K (indWt T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => mem_wtLE_dep7 (fun _ => le_rfl) ?_ (monomial_mem_wtLE_dep hn hz a _)
  exact mul_le_mul_of_nonneg_left (mem_wtLE_dep_iff.1 hA a ha) (by exact_mod_cast hg)

theorem monomial_one_mem_vanishAt_dep_indWt (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : WittPt p ι K} {z : WittPt p (Fin d) (Alg K dep)}
    (hz : ∀ l, NSAux32.LeCoeffMemMulPow (eqEqCarrierVarT dep K (m + 1) T y) (-1) m (z l)) {I : Mon (constDep d (m + 1))} (hI : γ < wdeg p 1 I) :
    ev K _ z (monomial I 1) ∈ vanishAt dep K y (indWt T) γ := by
  have h := monomial_mem_mul (K := K) (Φ := eqEqCarrierVarT dep K (m + 1) T y)
    (fun _ _ hxy _ hP => NSAux32.monotone_eqCarrier4 _ hxy hP)
    (fun c => by
      show translate dep K y (algebraMap K _ c) ∈ (NSAux32.eqCarrierEqAbsMem K _).F 0
      rw [AlgHom.commutes]
      exact NSAux32.mem_eqCarrier_zero3 _ c) hz I 1
  rw [neg_mul] at h
  have h' := translate_dep_mem_wtGE_dep_indWt_mul hn h
  rw [mul_sum_pdeg_mul, Int.cast_one, one_mul] at h'
  exact mem_wtGT_dep hI h'
end point

end CoreLib.JetTheory.Jet.NSAevalSubZero
