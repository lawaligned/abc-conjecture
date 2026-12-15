module

public import Arithmetic.CoreLib.ProjLine.IntegralIn
import Arithmetic.CoreLib.ProjLine.SumMulLinFactorZero
import Arithmetic.CoreLib.LatticeSystem.PullbackBotSubEqMapTop

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
theorem linFactor_map_eq_linFactor_map (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (linFactorZeroPow g e).map φ = linFactorZeroPow (g.map φ) e := NSBinaryMonomialsMul.linFactor_map_eq_linFactor_map φ g e
theorem binaryMonomials_map_eq_binaryMonomials (φ : A →+* B) (p : A × A) (e : ℕ) : (binaryMonomials p e).map φ = binaryMonomials (φ p.1, φ p.2) e := by
  ext u i
  simp [binaryMonomials]
theorem mulMatrix_map_eq_mulMatrix (φ : A →+* B) (q : A[X]) (e e' : ℕ) : (mulMatrix q e e').map φ = mulMatrix (q.map φ) e e' := by
  ext r i
  rw [Matrix.map_apply, mulMatrix, mulMatrix, ← coeff_map, Polynomial.map_mul, Polynomial.map_pow, map_X]
theorem eqAdd_map_eq_eqAdd (φ : A →+* B) (α β : A) (e : ℕ) : (eqAddOne α β e).map φ = eqAddOne (φ α) (φ β) e := by
  ext i j
  simp [eqAddOne, apply_ite φ]
theorem eqAdd_eq_mulMatrix_mul (α β : A) (e : ℕ) : eqAddOne α β e = mulMatrix (C α * X + C β) e (e + 1) := by
  ext i j
  rw [mulMatrix, add_mul, mul_assoc, ← pow_succ', coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, eqAddOne]
theorem linFactor_one_matrix_fin_eq_one (e : ℕ) : linFactorZeroPow (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := NSBinaryMonomialsMul.linFactor_one_matrix_fin_eq_one e
theorem linFactor_mul_eq_linFactor_mul_linFactor (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    linFactorZeroPow (g * γ) e = linFactorZeroPow γ e * linFactorZeroPow g e := NSBinaryMonomialsMul.linFactor_mul_eq_linFactor_mul_linFactor g γ e
theorem binaryMonomials_mul_linFactor_eq (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : binaryMonomials p e * linFactorZeroPow γ e =
    binaryMonomials (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := NSBinaryMonomialsMul.binaryMonomials_mul_linFactor_eq γ p e
end Ring
theorem linFactor_det_ne_zero {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) : (linFactorZeroPow g e).det ≠ 0 :=
  NSBinaryMonomialsMul.linFactor_det_ne_zero hg e
theorem ptMatrix_det_eq_one (s : OnePoint K) : (ptMatrix s).det = 1 := by
  cases s <;> simp [ptMatrix]
theorem ne_zero34 (s : OnePoint K) : pointOf s ≠ 0 := by
  cases s <;> simp [pointOf]
theorem subZero_ptMatrix_eq_pointOf (s : OnePoint K) : subZeroOne (ptMatrix s) = pointOf s ∨ subZeroOne (ptMatrix s) = -pointOf s := by
  cases s <;> simp [ptMatrix, subZeroOne, pointOf]
theorem ptMatrix_zero_mul_pointOf (v s : OnePoint K) :
    ptMatrix v 0 0 * (pointOf s).1 + ptMatrix v 0 1 * (pointOf s).2 = 0 ↔ v = s := by
  cases v <;> cases s <;> simp [ptMatrix, pointOf, add_neg_eq_zero, eq_comm]
theorem eq_and_eq_zero {p : K × K} (hp : p ≠ 0) : ∃ (s : OnePoint K) (c : K), c ≠ 0 ∧ p = c • pointOf s := by
  obtain ⟨a, b⟩ := p
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨OnePoint.infty, a, fun h => hp (by simp [h]), by simp [pointOf]⟩
  · exact ⟨(a / b : K), b, hb, by simp [pointOf, mul_div_cancel₀ a hb]⟩
theorem ne_zero_and_zero [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (pointOf s).1 + γ 0 1 * (pointOf s).2, γ 1 0 * (pointOf s).1 + γ 1 1 * (pointOf s).2) = c • pointOf (γ • s) := by
  have h6 : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by simpa [Matrix.det_fin_two] using γ.det_ne_zero
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    split_ifs with h
    · exact ⟨γ 0 0, fun h' => h6 (by simp [h, h']), by simp [pointOf, h]⟩
    · exact ⟨γ 1 0, h, by simp [pointOf, mul_div_cancel₀ _ h]⟩
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    split_ifs with h
    · refine ⟨γ 0 0 * a + γ 0 1, fun h' => h6 ?_, by simp [pointOf, h]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h'
    · exact ⟨γ 1 0 * a + γ 1 1, h, by simp [pointOf, mul_div_cancel₀ _ h]⟩
private theorem eq_zero100 {q : K[X]} (hq : q ≠ 0) {e m : ℕ} (hm : q.natDegree ≤ m) (x : Fin e → K)
    (hx : (mulMatrix q e (e + m)).mulVec x = 0) : x = 0 := by
  obtain ⟨f, hf, rfl⟩ := NSBinaryMonomialsMul.degree_lt_and_eq x
  rw [NSBinaryMonomialsMul.mulMatrix_mul_eq_mul q hf] at hx
  rw [(mul_eq_zero.1 (NSBinaryMonomialsMul.eq142 (f' := 0) (NSBinaryMonomialsMul.mul_degree_lt_add hm hf) (by simp) hx)).resolve_left hq]
  rfl
theorem pullback_eq_tov747052_mulMatrix {q : K[X]} (hq : q ≠ 0) (e m : ℕ) (hm : q.natDegree ≤ m) :
    LatticeSystem.Sub.pullback (M := M.toLatticeSystem) (mulMatrix q e (e + m)) ⊥ = ⊥ :=
  LatticeSystem.Sub.pullback_bot_sub_eq (eq_zero100 hq hm)
theorem pullback_eq_tov747052_binaryMonomials {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    LatticeSystem.Sub.pullback (M := M.toLatticeSystem) (binaryMonomials p (e + 1)) ⊥ = LatticeSystem.Sub.map (eqAddOne p.2 (-p.1) e) ⊤ := by
  have h₀ : binaryMonomials p (e + 1) * eqAddOne p.2 (-p.1) e = 0 := by
    ext u j
    have h := NSBinaryMonomialsMul.mul_eq_mul5 p (natDegree_linear_le (a := p.2) (b := -p.1)) ((natDegree_X_pow_le j).trans
      (Nat.le_sub_one_of_lt j.2))
    rw [show 1 + (e - 1) = e by have := j.2; omega, NSBinaryMonomialsMul.eq_sum_fin_add p 1, NSBinaryMonomialsMul.eq_sum_fin_add p e] at h
    rw [eqAdd_eq_mulMatrix_mul]
    refine h.trans (mul_eq_zero_of_left ?_ _)
    simp [coeff_X, coeff_C]
    ring
  refine LatticeSystem.Sub.pullback_bot_sub_eq_map_top h₀ (NSBinaryMonomialsMul.mul_eq2 h₀ ?_ ?_ (by simp))
  · rw [eqAdd_eq_mulMatrix_mul]
    refine eq_zero100 (fun h => hp ?_) natDegree_linear_le
    have h₀ := congrArg (coeff · 0) h
    have h₁ := congrArg (coeff · 1) h
    exact Prod.ext (by simpa using h₀) (by simpa [coeff_C] using h₁)
  · have : ∃ i, binaryMonomials p (e + 1) () i ≠ 0 := by
      rcases eq_or_ne p.2 0 with h | h
      · exact ⟨Fin.last e, by simpa [binaryMonomials] using fun h' => absurd (Prod.ext h' h) hp⟩
      · exact ⟨0, by simp [binaryMonomials, h]⟩
    obtain ⟨i, hi⟩ := this
    refine fun y => ⟨Pi.single i (y () / binaryMonomials p (e + 1) () i), funext fun u => ?_⟩
    simpa [div_eq_mul_inv] using mul_div_cancel₀ (y u) hi
theorem matrix_fin_add_sum {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (field16 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ) (e : ℕ) :
    let J : Matrix (Σ v, Fin (q v)) (Fin (e + ∑ v, q v)) K := fun i j => truncMulInv (g i.1) (q i.1) _ i.2 j
    LatticeSystem.Sub.map (M := M.toLatticeSystem) J ⊤ = ⊤ ∧
      LatticeSystem.Sub.pullback (M := M.toLatticeSystem) J ⊥ = LatticeSystem.Sub.map (mulMatrix (∏ v, linFactor (g v) 0 ^ q v) e _) ⊤ := by
  intro J
  have tendstoAtTop : ∀ x, J.mulVec x = 0 ↔ ∀ v, (truncMulInv (g v) (q v) _).mulVec x = 0 := fun x =>
    ⟨fun h v => funext fun i => congrFun h ⟨v, i⟩, fun h => funext fun i => congrFun (h i.1) i.2⟩
  have h6 : ∀ x, J.mulVec x = 0 → ∃ y, (mulMatrix (∏ v, linFactor (g v) 0 ^ q v) e _).mulVec y = x := fun x hx => by
    obtain ⟨f, hf, rfl⟩ := NSBinaryMonomialsMul.degree_lt_and_eq x
    obtain ⟨u, hu, rfl⟩ := NSBinaryMonomialsMul.degree_lt_and_eq_prod_linFactor_zero hg q field16 hf ((tendstoAtTop _).1 hx)
    exact ⟨_, NSBinaryMonomialsMul.mulMatrix_mul_eq_mul _ hu _⟩
  refine ⟨LatticeSystem.Sub.map_top_sub_eq (NSBinaryMonomialsMul.surjective_mulVec h6 (by simp)),
    LatticeSystem.Sub.pullback_bot_sub_eq_map_top ?_ h6⟩
  ext i j
  exact congrFun ((tendstoAtTop _).2 (NSBinaryMonomialsMul.truncMul_add_sum_mul hg q (NSBinaryMonomialsMul.pow_degree_lt2 j))) i

namespace Struct34
variable (Λ : Struct34 K)
theorem eq196 (f : ℕ) (s : OnePoint K) : Λ.up f (Λ.fn21 f s) = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.LeftInverse.iterate Λ.φ.apply_symm_apply f a)
theorem eq192 (f : ℕ) (s : OnePoint K) : Λ.fn21 f (Λ.up f s) = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.LeftInverse.iterate Λ.φ.symm_apply_apply f a)
@[simp] theorem zero_eq4 (s : OnePoint K) : Λ.fn21 0 s = s := by
  cases s <;> rfl
@[simp] theorem oneOne_eq3 (f : ℕ) (s : OnePoint K) : (one_one K).fn21 f s = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_fixed rfl f)
theorem one_add_one_eq (f : ℕ) (s : OnePoint K) : Λ.up 1 (Λ.fn21 (f + 1) s) = Λ.fn21 f s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ ((congrArg Λ.φ (Function.iterate_succ_apply' _ f a)).trans (Λ.φ.apply_symm_apply _))
theorem eq166 (f e : ℕ) (s : OnePoint K) : Λ.fn21 f (Λ.up e s) = Λ.up e (Λ.fn21 f s) := by
  cases s with
  | infty => rfl
  | coe a =>
    have h : Function.Commute Λ.φ.symm Λ.φ := fun x => (Λ.φ.symm_apply_apply x).trans (Λ.φ.apply_symm_apply x).symm
    exact congrArg _ (h.iterate_iterate f e a)
theorem pointOf_one_eq_pointOf (s : OnePoint K) : pointOf (Λ.up 1 s) = (Λ.φ (pointOf s).1, Λ.φ (pointOf s).2) := by
  cases s <;> simp [pointOf, up]
end Struct34
end ProjLine
end CoreLib
