module

public import Arithmetic.CoreLib.ProjLine.PtMatrixDetEqOne
public import Arithmetic.CoreLib.ProjLine.TheoremImpStep
import Arithmetic.CoreLib.ProjLine.LeISup
import Arithmetic.CoreLib.ProjLine.BoxProdPullbackEqBoxProd

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone
namespace ProjLine
namespace NSActOnEq
open LatticeSystem LatticeSystem.Sub
variable {K : Type} [Field K] {M : FinSystem.{0} K} {g g' : Matrix (Fin 2) (Fin 2) K} {X X' : ℕ → M.Sub Unit}

def eq19 (g : Matrix (Fin 2) (Fin 2) K) (X : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (boxProd fun j : Fin e => X j).map (linFactorZeroPow g e)

theorem map_linFactor_eq_pullback (hg : g.det ≠ 0) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (linFactorZeroPow g e) = A.pullback (linFactorZeroPow g⁻¹ e) :=
  map_eq_pullback (by rw [← linFactor_mul_eq_linFactor_mul_linFactor, Matrix.nonsing_inv_mul g hg.isUnit, linFactor_one_matrix_fin_eq_one])
    (by rw [← linFactor_mul_eq_linFactor_mul_linFactor, Matrix.mul_nonsing_inv g hg.isUnit, linFactor_one_matrix_fin_eq_one]) A

theorem eq_top9 (hg : g.det ≠ 0) (hX : ∀ j, X j = ⊤) (e : ℕ) : eq19 g X e = ⊤ := by
  simp only [eq19, hX, boxProd_eq_gt_top, map_linFactor_eq_pullback hg, top_sub_pullback_eq_top]

private theorem linFactor_eq_zero {u : Matrix (Fin 2) (Fin 2) K} (hu : u 0 1 = 0) {e : ℕ} {i j : Fin e} (h : i < j) :
    linFactorZeroPow u e i j = 0 := by
  rw [linFactorZeroPow, linFactor, hu, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    ite_eq_right (not_le.2 (show (i : ℕ) < j from h)), mul_zero]

private theorem le85 (hg : g.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    eq19 g' X e ≤ eq19 g X e := by
  have eq : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit).symm
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 0) 1
    rw [Matrix.mul_apply] at this ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, this]
    simp
  rw [eq19, eq, linFactor_mul_eq_linFactor_mul_linFactor, ← Sub.map_eq_map_mul]
  exact Sub.map_le_map2 _ (boxProd_map_le_boxProd (fun _ _ hij => hX hij) fun _ _ => linFactor_eq_zero hu)

theorem eq240 (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    eq19 g' X e = eq19 g X e := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 (congrFun (h.trans (zero_smul _ _))))
  exact le_antisymm (le85 hg h hX e) (le85 hg' (c := c⁻¹) (by rw [h, inv_smul_smul₀ hc]) hX e)

private theorem actOn_eqAdd_one_zero {e : ℕ} (y : Fin e → M.W) : actOn M.W (eqAddOne (1 : K) 0 e) y = Fin.cons 0 y := by
  funext i
  simp only [actOn_eq_sum_smul, eqAddOne, ite_self, add_zero]
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.val_inj]

private theorem actOn_eqAdd_zero_one {e : ℕ} (y : Fin e → M.W) : actOn M.W (eqAddOne (0 : K) 1 e) y = Fin.snoc y 0 := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [actOn_eq_sum_smul, eqAddOne, fun j : Fin e => j.2.ne']
  · simp [actOn_eq_sum_smul, eqAddOne, Fin.val_inj]

private theorem boxProd_fin_add_one_eq_gt_eq (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    (boxProd fun j : Fin (e + 1) => X' j) = (boxProd fun j : Fin e => X j).map (eqAddOne 1 0 e) := by
  refine Sub.ext fun x => (mem_boxProd_one_iff_eq_gt_mem _ x).trans (Fin.forall_fin_succ.trans ?_)
  simp only [Sub.mem_map_one_iff_exists_mem_one, mem_boxProd_one_iff_eq_gt_mem, actOn_eqAdd_one_zero, Fin.val_zero, Fin.val_succ, h₀, h]
  constructor
  · rintro ⟨hx₀, hx⟩
    have : x 0 = 0 := congrFun hx₀ ()
    exact ⟨Fin.tail x, hx, this ▸ Fin.cons_self_tail x⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩

private theorem boxProd_fin_add_one (X : ℕ → M.Sub Unit) (e : ℕ) :
    (boxProd fun j : Fin (e + 1) => X j).pullback (eqAddOne 0 1 e) = boxProd fun j : Fin e => X j := by
  refine Sub.ext fun y => ?_
  simp only [Sub.mem_pullback_one_iff_actOn_mem_one, mem_boxProd_one_iff_eq_gt_mem, actOn_eqAdd_zero_one, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc]
  exact and_iff_left (Submodule.zero_mem _)

theorem add_one_eq_map_eqAdd_zero_one (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    eq19 g X' (e + 1) = (eq19 g X e).map (eqAddOne (g 0 0) (g 0 1) e) := by
  rw [eq19, eq19, boxProd_fin_add_one_eq_gt_eq h₀ h, Sub.map_eq_map_mul, Sub.map_eq_map_mul, NSAbsOneZero.linFactor_add_one_mul]
  simp

private theorem add_one_pullback_eqAdd_one_zero_one (hg : g.det ≠ 0) (e : ℕ) :
    (eq19 g X (e + 1)).pullback (eqAddOne (g 1 0) (g 1 1) e) = eq19 g X e := by
  have inv := fun j => congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at inv
  rw [eq19, eq19, map_linFactor_eq_pullback hg, map_linFactor_eq_pullback hg, pullback_eq_pullback_mul, NSAbsOneZero.linFactor_add_one_mul, inv, inv,
    ← pullback_eq_pullback_mul, ← boxProd_fin_add_one X e]
  simp

theorem add_one_pullback_eqAdd (hg : g.det ≠ 0) {α β : K} (h : g 0 0 * β ≠ g 0 1 * α) (hX : Monotone X) (e : ℕ) :
    (eq19 g X (e + 1)).pullback (eqAddOne α β e) = eq19 g X e := by
  have det : (!![g 0 0, g 0 1; α, β] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rwa [Matrix.det_fin_two_of, sub_ne_zero]
  have row : (!![g 0 0, g 0 1; α, β] : Matrix (Fin 2) (Fin 2) K) 0 = (1 : K) • g 0 := by
    funext i
    fin_cases i <;> simp
  rw [← eq240 hg det row hX, ← eq240 hg det row hX]
  exact add_one_pullback_eqAdd_one_zero_one det e

end NSActOnEq
end ProjLine
end CoreLib
