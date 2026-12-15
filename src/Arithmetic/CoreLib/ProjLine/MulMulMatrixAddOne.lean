module

public import Arithmetic.CoreLib.ProjLine.IntegralIn
import Arithmetic.CoreLib.ProjLine.MulDegreeLtAdd

@[expose] public section

open Polynomial
open scoped BigOperators Kronecker
noncomputable section
namespace CoreLib
namespace ProjLine
namespace NSFintypeSubStruct
variable {A : Type} [CommRing A] {μ ι κ : Type}

def eq6 (A : Type) [CommRing A] (e e' n : ℕ) : Matrix (Fin n) (Fin e × Fin e') A := fun r q =>
  if (r : ℕ) = q.1 + q.2 then 1 else 0

theorem mul_eq_add {e e' n : ℕ} (t : Matrix μ (Fin n) A) (m : μ) (i : Fin e) (j : Fin e')
    (h : (i : ℕ) + j < n) : (t * eq6 A e e' n) m (i, j) = t m ⟨i + j, h⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i + j, h⟩ (fun r _ hr => ?_) (by simp)]
  · simp [eq6]
  · rw [eq6, ite_eq_right fun h' => hr (Fin.ext h'), mul_zero]

theorem mul_tensor_eq_mul {e e' n : ℕ} (t : Matrix (Fin e) ι A) (t' : Matrix (Fin e') κ A) (r : Fin n) (i : ι)
    (j : κ) {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e') (ht : ∀ a, t a i = f.coeff a)
    (ht' : ∀ b, t' b j = f'.coeff b) : (eq6 A e e' n * t ⊗ₖ t') r (i, j) = (f * f').coeff r := by
  conv_rhs => rw [← NSBinaryMonomialsMul.sum_fin_coeff_mul hf, ← NSBinaryMonomialsMul.sum_fin_coeff_mul hf', Finset.sum_mul_sum]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, finsetSum_coeff, Matrix.kroneckerMap_apply, ht, ht']
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_mul_mul_comm, ← C_mul, ← pow_add, coeff_C_mul_X_pow, eq6]
  simp

theorem mul_mulMatrix_add_one {q q' : A[X]} {d d' e e' : ℕ} (hq : q.natDegree + d < e) (hq' : q'.natDegree + d' < e')
    (n : ℕ) : eq6 A e e' n * mulMatrix q (d + 1) e ⊗ₖ mulMatrix q' (d' + 1) e' =
      mulMatrix (q * q') (d + d' + 1) n * eq6 A (d + 1) (d' + 1) (d + d' + 1) := by
  have deg {q : A[X]} {d e : ℕ} (hq : q.natDegree + d < e) (i : Fin (d + 1)) :
      degree (q * X ^ (i : ℕ)) < (e : WithBot ℕ) :=
    (NSBinaryMonomialsMul.mul_degree_lt_add (q := q) le_rfl (NSBinaryMonomialsMul.pow_degree_lt2 i)).trans_le (Nat.cast_le.2 (by omega))
  ext r ⟨i, j⟩
  rw [mul_tensor_eq_mul _ _ r i j (deg hq i) (deg hq' j) (fun _ => rfl) fun _ => rfl,
    mul_eq_add _ _ i j (by omega), mulMatrix, mul_mul_mul_comm, pow_add]

theorem add_one_add_one_add_one_mul (g : Matrix (Fin 2) (Fin 2) A) (d d' : ℕ) :
    eq6 A (d + 1) (d' + 1) (d + d' + 1) * linFactorZeroPow g (d + 1) ⊗ₖ linFactorZeroPow g (d' + 1) =
      linFactorZeroPow g (d + d' + 1) * eq6 A (d + 1) (d' + 1) (d + d' + 1) := by
  ext r ⟨i, j⟩
  rw [mul_tensor_eq_mul _ _ r i j (NSBinaryMonomialsMul.linFactor_zero_pow_mul_linFactor_one_pow g i) (NSBinaryMonomialsMul.linFactor_zero_pow_mul_linFactor_one_pow g j) (fun _ => rfl) fun _ => rfl,
    mul_eq_add _ _ i j (by omega), linFactorZeroPow, mul_mul_mul_comm, ← pow_add, ← pow_add,
    show d + 1 - 1 - i + (d' + 1 - 1 - j) = d + d' + 1 - 1 - (i + j) by omega]

theorem binaryMonomials_add_one_mul_add_one_add (p : A × A) (d d' : ℕ) :
    binaryMonomials p (d + d' + 1) * eq6 A (d + 1) (d' + 1) (d + d' + 1) =
      selMat A (fun _ : Unit => ((), ())) * binaryMonomials p (d + 1) ⊗ₖ binaryMonomials p (d' + 1) := by
  ext u ⟨i, j⟩
  rw [mul_eq_add _ _ i j (by omega), Matrix.mul_apply, Fintype.sum_subsingleton _ ((), ()),
    Matrix.kroneckerMap_apply, binaryMonomials, binaryMonomials, binaryMonomials, mul_mul_mul_comm, ← pow_add, ← pow_add,
    show d + 1 - 1 - i + (d' + 1 - 1 - j) = d + d' + 1 - 1 - (i + j) by omega]
  simp [selMat]

end NSFintypeSubStruct
end ProjLine
end CoreLib
