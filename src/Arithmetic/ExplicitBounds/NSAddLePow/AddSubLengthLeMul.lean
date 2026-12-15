import Arithmetic.ExplicitBounds.NSAddLePow.CoeffOneDiv

section

noncomputable section
namespace ExplicitBounds2.NS393.NSAddLePow
open Polynomial

namespace NSAddOneMap

variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

theorem addOne_map_ringHom_eq (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    addOneInv n (g.map (φ : R →+* S)) = (addOneInv n g).map (φ : R →+* S) := by
  ext i
  simp [addOneInv, Polynomial.coeff_smul, coeff_derivative, coeff_map, map_mul]

theorem eqGt_map_ringHom_eq (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    eqGtOneAddOne n (g.map (φ : R →+* S)) = (eqGtOneAddOne n g).map φ := by
  ext i j
  simp only [eqGtOneAddOne, Matrix.of_apply, Matrix.map_apply, coeff_map]
  split_ifs <;> simp

omit [Algebra ℚ R] [Algebra ℚ S] in
theorem aeval_map_eq_aeval (φ : R →+* S) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    aeval (M.map φ) (p.map φ) = (aeval M p).map φ := by
  have hc : (algebraMap S (Matrix (Fin n) (Fin n) S)).comp φ =
      φ.mapMatrix.comp (algebraMap R (Matrix (Fin n) (Fin n) R)) := by
    ext r i j
    simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.algebraMap_eq_diagonal,
      Matrix.map_apply, Matrix.diagonal_apply, Pi.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    split_ifs <;> simp
  rw [aeval_def, aeval_def, eval₂_map, hc, ← RingHom.mapMatrix_apply]
  exact (hom_eval₂ p _ φ.mapMatrix M).symm

theorem aevalEq_map_ringHom_eq (φ : R →ₐ[ℚ] S) (n k : ℕ) (g : R[X]) :
    aevalEqGtAddOne n k (g.map (φ : R →+* S)) = (aevalEqGtAddOne n k g).map (φ : R →+* S) := by
  rw [aevalEqGtAddOne, aevalEqGtAddOne, addOne_map_ringHom_eq, eqGt_map_ringHom_eq, hasseDeriv_map,
    ← Matrix.charpoly_map]
  congr 1
  exact aeval_map_eq_aeval (φ : R →+* S) _ _

theorem map_ringHom_eq_map (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    fn111 n (g.map (φ : R →+* S)) = (fn111 n g).map φ := by
  induction n generalizing g with
  | zero => simp [fn111]
  | succ n ih =>
    simp only [fn111, List.map_append, List.map_map, List.map_flatMap, addOne_map_ringHom_eq, ih,
      aevalEq_map_ringHom_eq]
    have hc : (g.map (φ : R →+* S)).coeff = φ ∘ g.coeff := funext fun i => coeff_map _ _
    rw [hc]

theorem length_add_one_eq (n : ℕ) (g : R[X]) : (fn111 n g).length + 1 = (n + 1).factorial := by
  induction n generalizing g with
  | zero => simp [fn111]
  | succ n ih =>
    obtain ⟨m, hm⟩ : ∃ m, (n + 1).factorial = m + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (Nat.factorial_pos _)).symm⟩
    have h : ∀ q : R[X], (fn111 n q).length = m := fun q => by have := ih q; omega
    simp only [fn111, List.length_append, List.length_map, List.length_range,
      List.length_flatMap, h, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [Nat.factorial_succ (n + 1), hm]
    ring

theorem powAdd_comp_eq_powAdd (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    powAddSum (φ ∘ t) = (powAddSum t).map (φ : R →+* S) := by
  simp [powAddSum, Polynomial.map_add, Polynomial.map_sum]

theorem addSub_comp_eq_addSub (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    addSubOne (φ ∘ t) = (addSubOne t).map φ := by
  have h2 : (-1) ^ d * (powAddSum (φ ∘ t)).comp (1 - X) =
      ((-1) ^ d * (powAddSum t).comp (1 - X)).map (φ : R →+* S) := by
    simp [powAdd_comp_eq_powAdd, Polynomial.map_mul, Polynomial.map_comp]
  rw [addSubOne, addSubOne, h2, powAdd_comp_eq_powAdd, map_ringHom_eq_map, map_ringHom_eq_map, List.map_append]

theorem addSub_length_le_mul {d : ℕ} (t : Fin d → R) : (addSubOne t).length ≤
    2 * (d + 1).factorial := by
  have h1 := length_add_one_eq d (powAddSum t)
  have h2 := length_add_one_eq d ((-1) ^ d * (powAddSum t).comp (1 - X))
  rw [addSubOne, List.length_append]
  omega

end NSAddOneMap
end ExplicitBounds2.NS393.NSAddLePow
