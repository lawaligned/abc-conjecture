module
public import Arithmetic.CoreLib.JetTheory.ZeroConstantCoeffEq
public import Arithmetic.CoreLib.JetTheory.PowNatDegreeLeNatDegree

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.NSPred8
open MvPolynomial

section theta
variable {σ K : Type} [DecidableEq σ] [CommRing K]

variable (K) in
abbrev Pred49 (y : σ) : Subalgebra K (MvPolynomial σ K) := supported K {u | u ≠ y}

omit [DecidableEq σ] in
theorem mvPolynomial_mem_pred {y u : σ} (h : u ≠ y) : (X u : MvPolynomial σ K) ∈ Pred49 K y :=
  Algebra.subset_adjoin ⟨u, h, rfl⟩

variable (K) in
def θ (y : σ) : MvPolynomial σ K →ₐ[K] Polynomial (Pred49 K y) :=
  aeval fun u => if h : u = y then Polynomial.X else Polynomial.C ⟨X u, mvPolynomial_mem_pred h⟩

variable (K) in
def ε (y : σ) : Polynomial (Pred49 K y) →ₐ[Pred49 K y] MvPolynomial σ K := Polynomial.aeval (X y)

variable {y : σ}

theorem eq227 : θ K y (X y) = Polynomial.X := by simp [θ]

theorem eq_mvPolynomial {u : σ} (h : u ≠ y) : θ K y (X u) = Polynomial.C ⟨X u, mvPolynomial_mem_pred h⟩ := by simp [θ, h]

theorem eq115 (a : Pred49 K y) : θ K y a = Polynomial.C a := by
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, hu, rfl⟩ := ha; exact eq_mvPolynomial hu
  | algebraMap c => rw [AlgHom.commutes]; rfl
  | add a b ha hb iha ihb => rw [map_add, iha, ihb, ← map_add]; rfl
  | mul a b ha hb iha ihb => rw [map_mul, iha, ihb, ← map_mul]; rfl

omit [DecidableEq σ] in
theorem eq186 : ε K y Polynomial.X = X y := Polynomial.aeval_X _

omit [DecidableEq σ] in
theorem eq156 (a : Pred49 K y) : ε K y (Polynomial.C a) = a := Polynomial.aeval_C _ _

theorem eq175 (Q : MvPolynomial σ K) : ε K y (θ K y Q) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact (congrArg (ε K y) (eq115 (algebraMap K (Pred49 K y) c))).trans (eq156 _)
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, map_mul, hP]
    by_cases h : u = y
    · rw [h, eq227, eq186]
    · rw [eq_mvPolynomial h, eq156]

theorem eq95 (f : Polynomial (Pred49 K y)) : θ K y (ε K y f) = f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, eq156, eq186, eq115, eq227]

theorem pderiv_eq_derivative (Q : MvPolynomial σ K) : θ K y (pderiv y Q) = Polynomial.derivative (θ K y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have : θ K y (C c) = Polynomial.C (algebraMap K (Pred49 K y) c) := eq115 (algebraMap K (Pred49 K y) c)
    rw [pderiv_C, map_zero, this, Polynomial.derivative_C]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P u hP =>
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, hP, Polynomial.derivative_mul]
    by_cases h : u = y
    · rw [h, eq227, pderiv_X_self, map_one, Polynomial.derivative_X]
    · rw [eq_mvPolynomial h, pderiv_X_of_ne h, map_zero, Polynomial.derivative_C]

theorem monomial_erase_mem_pred (a : σ →₀ ℕ) (c : K) : monomial (a.erase y) c ∈ Pred49 K y := by
  rw [monomial_eq]
  refine mul_mem (Subalgebra.algebraMap_mem _ c) (prod_mem fun u hu => pow_mem (mvPolynomial_mem_pred ?_) _)
  rw [Finsupp.support_erase] at hu
  exact (Finset.mem_erase.1 hu).1

theorem monomial_eq_monomial_erase (a : σ →₀ ℕ) (c : K) :
    θ K y (monomial a c) = Polynomial.monomial (a y) ⟨monomial (a.erase y) c, monomial_erase_mem_pred a c⟩ := by
  have : monomial a c = monomial (a.erase y) c * X y ^ a y := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
  rw [this, map_mul, map_pow, eq227, ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 1
  exact eq115 ⟨_, monomial_erase_mem_pred a c⟩
end theta

section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}

omit [Fact p.Prime] [DecidableEq ι] in
theorem wdeg_single_eq_mul_one_mul_varWt (v : VarT dep) (k : ℕ) : wdeg p ω (Finsupp.single v k) = k * (ω v.1.1 * varWt p v) := by
  rw [wdeg, Finsupp.weight_single, nsmul_eq_mul]

omit [DecidableEq ι] in
theorem monomial_dep_mem_wtEq_dep {a : Mon dep} {γ : ℝ} (h : wdeg p ω a = γ) (c : K) : monomial a c ∈ wtEq p dep K ω γ := by
  classical
  refine mem_wtEq_dep_iff.2 fun b hb => ?_
  rwa [Finset.mem_singleton.1 (support_monomial_subset hb)]

omit [DecidableEq ι] in
theorem prod_mem_wtEq_dep_sum_mem {κ : Type} (s : Finset κ) {f : κ → Alg K dep} {g : κ → ℝ}
    (h : ∀ i ∈ s, f i ∈ wtEq p dep K ω (g i)) : ∏ i ∈ s, f i ∈ wtEq p dep K ω (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact monomial_dep_mem_wtEq_dep (a := 0) (map_zero _) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_wtEq_dep (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [DecidableEq ι] in
theorem det_mem_wtEq_dep {n : ℕ} {M : Matrix (Fin n) (Fin n) (Alg K dep)} {r c : Fin n → ℝ}
    (h : ∀ i k, M i k ∈ wtEq p dep K ω (r i - c k)) : M.det ∈ wtEq p dep K ω (∑ i, (r i - c i)) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  have hs : ∑ i, (r i - c i) = ∑ i, (r (s i) - c i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp s r]
  rw [hs, Units.smul_def]
  exact zsmul_mem (prod_mem_wtEq_dep_sum_mem _ fun i _ => h (s i) i) _

theorem coeff_alg_dep_mem {y : VarT dep} {Q : Alg K dep} {γ : ℝ} (h : Q ∈ wtEq p dep K ω γ) (k : ℕ) :
    ((θ K y Q).coeff k : Alg K dep) ∈ wtEq p dep K ω (γ - k * (ω y.1.1 * varWt p y)) := by
  rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [monomial_eq_monomial_erase, Polynomial.coeff_monomial]
  split_ifs with hk
  · refine monomial_dep_mem_wtEq_dep ?_ _
    rw [← mem_wtEq_dep_iff.1 h a ha, ← hk, ← wdeg_single_eq_mul_one_mul_varWt, eq_sub_iff_add_eq, ← wdeg_add_eq_wdeg_add_wdeg, Finsupp.erase_add_single]
  · exact zero_mem _
end degree

end CoreLib.JetTheory.Jet.NSPred8
