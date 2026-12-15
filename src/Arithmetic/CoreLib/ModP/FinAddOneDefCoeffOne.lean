module

public import Arithmetic.CoreLib.ModP.MvPolynomialFinDef
public import Arithmetic.CoreLib.ModP.SumDimOfSubDimOf
public import Arithmetic.CoreLib.ProjLine.PowCoeffTheorem

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace CoreLib.ModP
namespace NSDef2
open MetricCone Convexity ProjLine LatticeSystem.Sub FinSystem
variable {K : Type} [Field K] {M : FinSystem.{0} K} {n : ℕ}

def fn125 (H : Matrix (Fin 3) (Fin 3) K) : MvPolynomialFinDef K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun r => C (C (H r 2)) + X * C (C (H r 0) * X + C (H r 1))

theorem mulSum_eq_vecMul_add (H : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) : fn125 H (mulSum l) =
    C (C (Matrix.vecMul l H 2)) + X * C (C (Matrix.vecMul l H 0) * X + C (Matrix.vecMul l H 1)) := by
  simp only [fn125, mulSum, Matrix.vecMul, dotProduct, Fin.sum_univ_three, map_add, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem coeff_natDegree_le (H : Matrix (Fin 3) (Fin 3) K) (F : MvPolynomialFinDef K) (d : ℕ) :
    ((fn125 H F).coeff d).natDegree ≤ d := by
  induction F using MvPolynomial.induction_on generalizing d with
  | C a =>
    rw [fn125, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, coeff_C]
    split_ifs <;> simp
  | add F G hF hG =>
    rw [map_add, coeff_add]
    exact natDegree_add_le_of_degree_le (hF d) (hG d)
  | mul_X F r hF =>
    rw [map_mul, fn125, MvPolynomial.aeval_X, ← fn125, mul_add, coeff_add, coeff_mul_C, mul_left_comm]
    refine natDegree_add_le_of_degree_le ((natDegree_mul_C_le _ _).trans (hF d)) ?_
    cases d with
    | zero => simp
    | succ d =>
      rw [coeff_X_mul, coeff_mul_C]
      exact natDegree_mul_le.trans (add_le_add (hF d) natDegree_linear_le)

abbrev FinAddOneDefCoeffOne (q : ℕ) : Type := Σ d : Fin q, Fin (d + 1)
def coeffOneCoeffDefMatrix {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) (f : ι → MvPolynomialFinDef K) : Matrix (FinAddOneDefCoeffOne q) ι K := fun a j =>
  ((fn125 H (f j)).coeff a.1).coeff a.2
def coeffOneEqGt (H : Matrix (Fin 3) (Fin 3) K) (q n : ℕ) : Matrix (FinAddOneDefCoeffOne q) (Mon n) K := coeffOneCoeffDefMatrix H q fun m => aux18 K m.1

theorem coeffOne_mul_coeffSymm_eq {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) {f : ι → MvPolynomialFinDef K}
    (hf : ∀ j, (f j).IsHomogeneous n) : coeffOneEqGt H q n * coeffSymmOne f n = coeffOneCoeffDefMatrix H q f := by
  ext a j
  exact sum_mon_aux_one (lcoeff K a.2 ∘ₗ (lcoeff K[X] a.1).restrictScalars K ∘ₗ (fn125 H).toLinearMap) (hf j)

def field17 (q : ℕ) (A : ∀ e, M.Sub (Fin e)) : M.Sub (FinAddOneDefCoeffOne q) :=
  NSDegNatDegree.iInfPullbackSelMat (fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : FinAddOneDefCoeffOne q)) fun d => A (d + 1)

theorem mem_field_one_iff {q : ℕ} {A : ∀ e, M.Sub (Fin e)} {x} :
    x ∈ (field17 q A).1 ↔ ∀ d : Fin q, (fun i => x ⟨d, i⟩) ∈ (A (d + 1)).1 := NSDegNatDegree.mem_iInf_one_iff_comp_mem_one _

theorem dimOf_field_eq_sum (q : ℕ) (A : ∀ e, M.Sub (Fin e)) :
    dimOfSubDimOf (field17 q A) = ∑ d ∈ Finset.range q, dimOfSubDimOf (A (d + 1)) := by
  rw [field17, dimOf_iInf_eq_sum_dimOf Function.bijective_id, Finset.sum_range fun d => dimOfSubDimOf (A (d + 1))]

theorem iInf_field_eq_field {V : Type} [Fintype V] (q : ℕ) (A : V → ∀ e, M.Sub (Fin e)) :
    ⨅ v, field17 q (A v) = field17 q fun e => ⨅ v, A v e :=
  eq213 fun _ => by simp only [NSDegNatDegree.mem_iInf_one_iff_mem_one, mem_field_one_iff]; exact forall_comm

theorem degree_lt_add_one {H : Matrix (Fin 3) (Fin 3) K} {l : Fin 3 → K} {g : Matrix (Fin 2) (Fin 2) K} {c : K}
    (hl : Matrix.vecMul l H = ![c * g 0 0, c * g 0 1, 0]) (j : ℕ) (F : MvPolynomialFinDef K) (d : ℕ) :
    ∃ f : K[X], f.degree < (d + 1 - j : ℕ) ∧ (fn125 H (mulSum l ^ j * F)).coeff d = linFactor g 0 ^ j * f := by
  have e : fn125 H (mulSum l) = C (linFactor g 0) * C (C c) * X := by
    simp only [mulSum_eq_vecMul_add, hl, linFactor, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_mul,
      map_zero]
    ring
  rw [map_mul, _root_.map_pow, e, mul_pow, mul_pow, ← C_pow, ← C_pow, ← C_pow, mul_assoc, mul_assoc, coeff_C_mul,
    coeff_C_mul, coeff_X_pow_mul']
  refine ⟨_, ?_, rfl⟩
  split_ifs with h
  · have := (natDegree_C_mul_le (c ^ j) _).trans (coeff_natDegree_le H F (d - j))
    exact ExistsFinFintypeEq.degree_lt (by omega)
  · rw [mul_zero]
    exact WithBot.bot_lt_coe _

theorem boxProd_map_coeffOne_le {H g : Matrix (Fin 3) (Fin 3) K} {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K}
    (hl : Matrix.vecMul (g 0) H = ![c * g' 0 0, c * g' 0 1, 0]) (z : M.F) (R q n : ℕ) :
    (boxProdMonEq g z R n).map (coeffOneEqGt H q n) ≤ field17 q (ExistsFinFintypeEq.fn236 g' fun j => z.step (R - j)) := by
  rw [boxProdMonEq, LatticeSystem.Sub.map_eq_map_mul, prodSum_eq_coeffSymm_mon, coeffOne_mul_coeffSymm_eq H q (prodPow_one_isHomogeneous g)]
  rintro _ ⟨x, hx, rfl⟩
  refine mem_field_one_iff.2 fun d => ?_
  have e : (fun i => actOn M.W (coeffOneCoeffDefMatrix H q fun m : Mon n => prodPowDefAuxField g m.1) x ⟨d, i⟩) =
      ∑ m : Mon n, ExistsFinFintypeEq.fn118 (d + 1) ((fn125 H (prodPowDefAuxField g m.1)).coeff d) (x m) := by
    funext i
    rw [actOn_eq_sum_smul, Finset.sum_apply]
    rfl
  rw [e]
  refine Submodule.sum_mem _ fun m _ => ?_
  obtain ⟨f, hf, e⟩ := degree_lt_add_one hl (m.1 0) (mulSum (g 1) ^ m.1 1 * mulSum (g 2) ^ m.1 2) d
  rw [prodPowDefAuxField, Fin.prod_univ_three, mul_assoc, e]
  refine ExistsFinFintypeEq.linFactor_zero_pow_mul_mem_one hg' _ (fun r hr => z.anti ?_ ((mem_boxProd_one_iff_eq_gt_mem _ _).1 hx m)) hf
  exact sub_le_sub_left (Nat.cast_le.2 hr) _

end NSDef2
end CoreLib.ModP
