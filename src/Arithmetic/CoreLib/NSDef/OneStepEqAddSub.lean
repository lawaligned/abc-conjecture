module

public import Arithmetic.CoreLib.NSFinMulTheorem.FinMulTheorem
import Arithmetic.CoreLib.LatticeSystem.EqOneZeroTheoremCommRing

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace CoreLib
namespace NSDef3
open ProjLine LatticeSystem.Sub
variable {k : ℕ}

def struct (e e' : ℕ) : Matrix (Fin e') (Fin e × Fin (e' - e + 1)) ℤ :=
  fun r p => mulMatrix (X ^ (p.2 : ℕ)) e e' r p.1

def prodLinFactorZeroPowMul (field40 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) : ℤ[X] := ∏ v, linFactor (field40 v) 0 ^ (2 * R v)

section Field
variable {K : Type} [Field K] {M : FinSystem.{0} K}

theorem piProd_map_eq_gt {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] (t : J → Matrix κ ι K)
    (S : J → M.Sub ι) :
    ((LatticeSystem.Sub.piProd S).map (Matrix.of fun r p => t p.2 r p.1) : M.Sub κ) = ⨆ j, ((S j).map (t j) : M.Sub κ) := by
  refine le_antisymm ?_ (iSup_le fun j => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have split : actOn M.W (Matrix.of fun r (p : ι × J) => t p.2 r p.1) x =
        ∑ j, actOn M.W (t j) fun i => x (i, j) := by
      funext r
      simp [actOn_eq_sum_smul, Fintype.sum_prod_type_right]
    rw [split]
    exact Submodule.sum_mem _ fun j _ =>
      (le_iSup (fun j => ((S j).map (t j) : M.Sub κ)) j :) ⟨_, mem_piProd_one_iff_eq_gt.1 hx j, rfl⟩
  · have block : t j =
        (Matrix.of fun r (p : ι × J) => t p.2 r p.1) * (eqOneZeroTheoremCommRing K fun i : ι => (i, j)).transpose := by
      classical
      ext r i
      simp [Matrix.mul_apply, eqOneZeroTheoremCommRing]
    rw [block, ← LatticeSystem.Sub.map_eq_map_mul]
    exact LatticeSystem.Sub.map_le_map2 _ (map_eqOne_eq_gt S j)

variable (D : Data2 M k) {field40 : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem addOne_eq_piProd_fin (e e' : ℕ) :
    D.addOne e e' = (LatticeSystem.Sub.piProd fun _ : Fin (e' - e + 1) => D.fn138 e).map (castMat K (struct e e')) := by
  rw [Data2.addOne, ← piProd_map_eq_gt]
  congr 1
  ext r p
  simpa [struct] using (congrFun₂ (mulMatrix_map_eq_mulMatrix (Int.castRingHom K) (X ^ (p.2 : ℕ)) e e') r p.1).symm

theorem castMat_mulMatrix_prodLin_field (hg : ∀ v, D.g v = castMat K (field40 v)) (e e' : ℕ) :
    castMat K (mulMatrix (prodLinFactorZeroPowMul field40 D.R) e e') = mulMatrix D.mul11 e e' := by
  refine (mulMatrix_map_eq_mulMatrix (Int.castRingHom K) _ e e').trans (congrArg (mulMatrix · e e') ?_)
  simp [prodLinFactorZeroPowMul, Data2.mul11, linFactor, hg, Polynomial.map_prod]

theorem one_step_eqAdd_sub [Infinite K] (hg : ∀ v, D.g v = castMat K (field40 v)) {p : ℤ × ℤ} (hp : ((p.1 : K), (p.2 : K)) ≠ 0)
    {j : ℕ} (hj : j < 2 * D.eq_add) :
    (D.eqGtTheoremPred.eq20 (p.1, p.2)).step (D.eq_add - j) =
      (((LatticeSystem.Sub.piProd fun _ => D.fn138 (j + 1)).map (castMat K (struct (j + 1) (j + 1 + 2 * D.eq_add)))).pullback
        (castMat K (mulMatrix (prodLinFactorZeroPowMul field40 D.R) (j + 1) (j + 1 + 2 * D.eq_add)))).map (castMat K (binaryMonomials p (j + 1))) := by
  have idx : D.fn248 (D.eq_add - j) = j + 1 := by
    rw [Data2.fn248, show (D.eq_add - j : ℝ) = ((D.eq_add - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [D.step_eq_theoremPred, idx, D.theoremPred_eq_add_map _ hp, Data2.add3, min_eq_left (by omega), ← addOne_eq_piProd_fin, castMat_mulMatrix_prodLin_field D hg]
  exact congrArg (LatticeSystem.Sub.map · _) (binaryMonomials_map_eq_binaryMonomials (Int.castRingHom K) p _).symm
end Field

theorem absLe_castMat_struct_one (e e' : ℕ) : AbsLeDef (castMat ℚ (struct e e')) 1 := by
  intro r p
  simp only [struct, mulMatrix, ← pow_add, coeff_X_pow, Matrix.map_apply]
  split_ifs <;> simp

theorem absLe_binaryMonomials_add_one_max_one (p : ℤ × ℤ) (j : ℕ) :
    AbsLeDef (castMat ℚ (binaryMonomials p (j + 1))) ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) := by
  intro u i
  have nat : (binaryMonomials p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
    rw [binaryMonomials, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ p.2.natAbs) _)
      (Nat.pow_le_pow_left (le_max_right p.1.natAbs _) _)).trans_eq ?_
    rw [← pow_add, Nat.add_sub_cancel, Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)]
  simp only [Matrix.map_apply]
  rw [Rat.cast_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast nat

variable {A : GlobalSystem} (E : GlobalSystem.Data2FinImpMatrixFin A k)

theorem abs_prodLin_field_coeff (i : ℕ) : |(prodLinFactorZeroPowMul E.field40 E.R).coeff i| ≤ (2 * E.H) ^ (2 * E.eq_add) := by
  have part : ∀ (s : Finset (Fin k)) (i : ℕ),
      |(∏ v ∈ s, linFactor (E.field40 v) 0 ^ (2 * E.R v)).coeff i| ≤ (2 * E.H) ^ (2 * ∑ v ∈ s, E.R v) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      intro i
      rw [Finset.prod_empty, coeff_one]
      split_ifs <;> simp
    | insert v s fn94 ih =>
      intro i
      rw [Finset.prod_insert fn94, Finset.sum_insert fn94, mul_comm, mul_add, add_comm, pow_add]
      exact NSFinMulTheorem.abs_mul_add_pow ih (NSFinMulTheorem.abs_field_abs_le E v 0 0) (NSFinMulTheorem.abs_field_abs_le E v 0 1) _ i
  exact part Finset.univ i

theorem absLe_castMat_mulMatrix_prodLin (e e' : ℕ) :
    AbsLeDef (castMat ℚ (mulMatrix (prodLinFactorZeroPowMul E.field40 E.R) e e')) ((2 * E.H) ^ (2 * E.eq_add)) := by
  intro r i
  have int : |mulMatrix (prodLinFactorZeroPowMul E.field40 E.R) e e' r i| ≤ (2 * E.H) ^ (2 * E.eq_add) := by
    rw [mulMatrix, coeff_mul_X_pow']
    split_ifs
    · exact abs_prodLin_field_coeff E _
    · rw [abs_zero]
      positivity
  simp only [Matrix.map_apply]
  exact_mod_cast int

end NSDef3
end CoreLib
