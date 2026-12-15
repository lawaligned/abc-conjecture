module

public import Arithmetic.CoreLib.ModP.MapPtEmbDef

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib.ModP
namespace MvPolynomialFinDef
open ProjLine MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

theorem one_one_one_eq (m : Mon n) : ∑ i, m.1 i = n := (Finset.mem_piAntidiag.1 m.2).1

def mk (a : Fin 3 → ℕ) (h : ∑ i, a i = n) : Mon n := ⟨a, Finset.mem_piAntidiag.2 ⟨h, fun _ _ => Finset.mem_univ _⟩⟩

def fn141 (m : Mon n) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm m.1

@[simp] theorem eq_one10 (m : Mon n) (i : Fin 3) : fn141 m i = m.1 i := rfl

theorem injective9 : Function.Injective (fn141 : Mon n → _) := fun _ _ h =>
  Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)

theorem degree_eq (m : Mon n) : (fn141 m).degree = n := by
  rw [Finsupp.degree_eq_sum]; exact one_one_one_eq m

theorem one_zero_add_one (σ : Equiv.Perm (Fin 3)) (m : Mon n) : m.1 (σ 0) + m.1 (σ 1) + m.1 (σ 2) = n := by
  have := one_one_one_eq m
  rwa [← Equiv.sum_comp σ, Fin.sum_univ_three] at this

theorem eq_sum_mon_coeff {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) :
    f = ∑ m : Mon n, monomial (fn141 m) (f.coeff (fn141 m)) := by
  ext a
  rw [coeff_sum]
  by_cases ha : a.degree = n
  · let m : Mon n := mk a (by rw [← ha, Finsupp.degree_eq_sum])
    have hm : fn141 m = a := Finsupp.ext fun _ => rfl
    rw [Finset.sum_eq_single m (fun m' _ h => ?_) (by simp), hm, coeff_monomial, ite_eq_left rfl]
    rw [coeff_monomial, ite_eq_right fun e => h (injective9 (e.trans hm.symm))]
  · rw [hf.coeff_eq_zero ha]
    refine (Finset.sum_eq_zero fun m _ => ?_).symm
    rw [coeff_monomial, ite_eq_right fun e => ha (by rw [← e, degree_eq])]

def mulSum (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : MvPolynomial (Fin 3) K := ∑ i, C (g r i) * X i
def along (g : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) : MvPolynomial (Fin 3) K := ∏ r, mulSum g r ^ a r

theorem prodSum_eq_along_one (g : Matrix (Fin 3) (Fin 3) K) (m m' : Mon n) :
    prodSumMul g n m m' = (along g m'.1).coeff (fn141 m) := rfl

theorem mulSum_isHomogeneous_one (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : (mulSum g r).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X K i).C_mul _

theorem along_one_isHomogeneous (g : Matrix (Fin 3) (Fin 3) K) (m : Mon n) : (along g m.1).IsHomogeneous n := by
  have := IsHomogeneous.prod Finset.univ (fun r => mulSum g r ^ m.1 r) m.1 fun r _ => by
    simpa using (mulSum_isHomogeneous_one g r).pow (m.1 r)
  rwa [one_one_one_eq] at this

theorem mulSum_eq {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) : mulSum g r = X i := by
  rw [mulSum, Finset.sum_eq_single i (fun k _ hk => by simp [h, hk]) (by simp)]
  simp [h]

theorem prod_pow_one_mvPolynomial (m : Mon n) : (∏ r, X r ^ m.1 r : MvPolynomial (Fin 3) K) = monomial (fn141 m) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  rfl

theorem prodSum_one_matrix_fin_eq_one : prodSumMul (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  have : ∀ r, mulSum (1 : Matrix (Fin 3) (Fin 3) K) r = X r := fun r =>
    mulSum_eq (funext fun i => by simp [Matrix.one_apply, Pi.single_apply, eq_comm])
  simp [prodSum_eq_along_one, along, this, prod_pow_one_mvPolynomial, coeff_monomial, Matrix.one_apply, injective9.eq_iff, eq_comm]

theorem aeval_mulSum_eq_mulSum (g γ : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : aeval (mulSum γ) (mulSum g r) = mulSum (g * γ) r := by
  simp only [mulSum, map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    algebraMap_eq, mul_assoc]
  exact Finset.sum_comm

theorem prodSum_mul_eq_prodSum_mul_prodSum (g γ : Matrix (Fin 3) (Fin 3) K) : prodSumMul (g * γ) n = prodSumMul γ n * prodSumMul g n := by
  ext m m'
  have e : along (g * γ) m'.1 = aeval (mulSum γ) (along g m'.1) := by simp only [along, map_prod, map_pow, aeval_mulSum_eq_mulSum]
  rw [prodSum_eq_along_one, e, eq_sum_mon_coeff (along_one_isHomogeneous g m'), map_sum, coeff_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul, Finsupp.prod_fintype _ _ (by simp), mul_comm]
  rfl

def up (i : Fin 3) (m : Mon n) : Mon (n + 1) :=
  mk (m.1 + Pi.single i 1) (by simp [Finset.sum_add_distrib, one_one_one_eq])

theorem one_eq_one_add (i : Fin 3) (m : Mon n) (k : Fin 3) : (up i m).1 k = m.1 k + if k = i then 1 else 0 := by
  simp [up, mk, Pi.single_apply]

theorem injective4 (i : Fin 3) : Function.Injective (up i : Mon n → _) := fun _ _ h =>
  Subtype.ext (add_right_cancel (congrArg Subtype.val h))

theorem eq155 {i : Fin 3} {m : Mon (n + 1)} (h : m.1 i ≠ 0) : ∃ m', up i m' = m := by
  have hs := one_one_one_eq m
  rw [Fin.sum_univ_three] at hs
  refine ⟨mk (fun k => m.1 k - if k = i then 1 else 0) ?_, Subtype.ext (funext fun k => ?_)⟩
  · rw [Fin.sum_univ_three]
    fin_cases i <;> simp at h ⊢ <;> omega
  · rw [one_eq_one_add]
    by_cases hk : k = i
    · subst hk
      simp only [mk, ite_true]
      omega
    · simp [mk, hk]

theorem prodSum_add_one_eq {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) (m m' : Mon n) :
    prodSumMul g (n + 1) (up i m) (up r m') = prodSumMul g n m m' := by
  have e₁ : along g (up r m').1 = X i * along g m'.1 := by
    simp only [along, one_eq_one_add, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true, mulSum_eq h, mul_comm]
  have e₂ : fn141 (up i m) = Finsupp.single i 1 + fn141 m := Finsupp.ext fun k => by
    simp [one_eq_one_add, Finsupp.single_apply, eq_comm, add_comm]
  rw [prodSum_eq_along_one, prodSum_eq_along_one, e₁, e₂, coeff_X_mul]

variable {W : Type} [AddCommGroup W] [Module K W]

theorem actOn_prodSum_add_one {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) {y : Mon (n + 1) → W}
    (hy : ∀ m, m.1 r = 0 → y m = 0) : actOn W (prodSumMul g (n + 1)) y ∘ up i = actOn W (prodSumMul g n) (y ∘ up r) := by
  funext m
  rw [Function.comp_apply, actOn_eq_sum_smul, actOn_eq_sum_smul]
  refine (Fintype.sum_of_injective (up r) (injective4 r) _ _ (fun m' hm' => ?_) fun m' => ?_).symm
  · rw [hy m' (by_contra fun h => hm' (eq155 h)), smul_zero]
  · rw [prodSum_add_one_eq h]; rfl

def slice (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1)) : Mon n :=
  mk (fun i => ![(r : ℕ), d - r, n - d] (σ.symm i)) (by
    rw [← Equiv.sum_comp σ, Fin.sum_univ_three]
    have := r.2
    simp
    omega)

section
variable (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1))
theorem slice_one_zero_eq : (slice σ hd r).1 (σ 0) = r := by simp [slice, mk]
theorem slice_one_eq_sub2 : (slice σ hd r).1 (σ 1) = d - r := by simp [slice, mk]
theorem slice_one_eq_sub : (slice σ hd r).1 (σ 2) = n - d := by simp [slice, mk]
end

theorem eq149 (σ : Equiv.Perm (Fin 3)) {m m' : Mon n} (h₀ : m.1 (σ 0) = m'.1 (σ 0))
    (h₂ : m.1 (σ 2) = m'.1 (σ 2)) : m = m' := by
  have := one_zero_add_one σ m
  have := one_zero_add_one σ m'
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨k, rfl⟩ := σ.surjective i
  fin_cases k
  exacts [h₀, by simp only [Fin.mk_one]; omega, h₂]

theorem injective_slice (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) : Function.Injective (slice σ hd) :=
  fun r r' h => Fin.ext (by rw [← slice_one_zero_eq σ hd r, h, slice_one_zero_eq])

theorem eq296 (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) {m : Mon n} (h : m.1 (σ 2) = n - d) :
    ∃ r, slice σ hd r = m := by
  have := one_zero_add_one σ m
  exact ⟨⟨m.1 (σ 0), by omega⟩, eq149 σ (slice_one_zero_eq ..) (by rw [slice_one_eq_sub, h])⟩

open Polynomial in
def aevalEqGtOneSymm (K : Type) [Field K] (τ : Equiv.Perm (Fin 3)) : MvPolynomial (Fin 3) K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun i => ![Polynomial.C Polynomial.X, 1, Polynomial.X] (τ.symm i)

theorem aevalEq_coeff_one_coeff (τ : Equiv.Perm (Fin 3)) {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) (m : Mon n) :
    ((aevalEqGtOneSymm K τ f).coeff (m.1 (τ 2))).coeff (m.1 (τ 0)) = f.coeff (fn141 m) := by
  have e : ∀ (a : Mon n) (c : K), aevalEqGtOneSymm K τ (monomial (fn141 a) c) =
      Polynomial.monomial (a.1 (τ 2)) (Polynomial.monomial (a.1 (τ 0)) c) := fun a c => by
    rw [aevalEqGtOneSymm, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), ← Equiv.prod_comp τ, Fin.prod_univ_three]
    simp [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]
  conv_lhs => rw [eq_sum_mon_coeff hf]
  simp only [map_sum, e, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single m (fun a _ h => ?_) (by simp)]
  · simp
  · split_ifs with h₂
    · rw [Polynomial.coeff_monomial, ite_eq_right fun h₀ => h (eq149 τ h₀ h₂)]
    · rfl

def SubmatrixEqZero (g : Matrix (Fin 3) (Fin 3) K) (σ τ : Equiv.Perm (Fin 3)) (h : Matrix (Fin 2) (Fin 2) K) : Prop :=
  g.submatrix σ τ = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1]

variable {g : Matrix (Fin 3) (Fin 3) K} {σ τ : Equiv.Perm (Fin 3)} {h : Matrix (Fin 2) (Fin 2) K}

theorem SubmatrixEqZero.aevalEq_along_eq_monomial (hg : SubmatrixEqZero g σ τ h) (a : Fin 3 → ℕ) : aevalEqGtOneSymm K τ (along g a) =
    Polynomial.monomial (a (σ 2)) (linFactor h 0 ^ a (σ 0) * linFactor h 1 ^ a (σ 1)) := by
  have e : ∀ r, aevalEqGtOneSymm K τ (mulSum g (σ r)) = ![Polynomial.C (linFactor h 0), Polynomial.C (linFactor h 1), Polynomial.X] r := by
    intro r
    have hr : ∀ i, g (σ r) (τ i) = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1] r i := fun i =>
      congrFun (congrFun hg r) i
    rw [mulSum, ← Equiv.sum_comp τ, Fin.sum_univ_three, hr, hr, hr]
    fin_cases r <;> simp [aevalEqGtOneSymm, linFactor]
  rw [along, ← Equiv.prod_comp σ, Fin.prod_univ_three]
  simp [e, ← Polynomial.C_mul_X_pow_eq_monomial]

theorem SubmatrixEqZero.actOn_prodSum_comp_slice (hg : SubmatrixEqZero g σ τ h) {d : ℕ} (hd : d ≤ n) (y : Mon n → W) :
    actOn W (prodSumMul g n) y ∘ slice τ hd = actOn W (linFactorZeroPow h (d + 1)) (y ∘ slice σ hd) := by
  funext r
  have e : ∀ m', prodSumMul g n (slice τ hd r) m' =
      if m'.1 (σ 2) = n - d then (linFactor h 0 ^ m'.1 (σ 0) * linFactor h 1 ^ m'.1 (σ 1)).coeff r else 0 := fun m' => by
    rw [prodSum_eq_along_one, ← aevalEq_coeff_one_coeff τ (along_one_isHomogeneous g m'), hg.aevalEq_along_eq_monomial, slice_one_zero_eq, slice_one_eq_sub,
      Polynomial.coeff_monomial]
    split_ifs <;> rfl
  rw [Function.comp_apply, actOn_eq_sum_smul, actOn_eq_sum_smul]
  refine (Fintype.sum_of_injective (slice σ hd) (injective_slice σ hd) _ _ (fun m' hm' => ?_) fun r' => ?_).symm
  · rw [e, ite_eq_right fun h => hm' (eq296 σ hd h), zero_smul]
  · rw [e, ite_eq_left (slice_one_eq_sub ..), slice_one_zero_eq, slice_one_eq_sub2]
    rfl

end MvPolynomialFinDef
end CoreLib.ModP
