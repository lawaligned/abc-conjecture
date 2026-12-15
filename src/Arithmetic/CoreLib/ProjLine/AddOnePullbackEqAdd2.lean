module

public import Arithmetic.CoreLib.ProjLine.DimOfEqZero
public import Arithmetic.CoreLib.ProjLine.TruncMulOneAbbrev
import Arithmetic.CoreLib.ProjLine.BoxProdPullbackEqBoxProd

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace CoreLib
namespace ProjLine
namespace NSAddOneAdd
open LatticeSystem.Sub FinSystem NSDegNatDegree
variable {K : Type} [Field K] {M : FinSystem.{0} K}

variable {U : ℕ → M.Sub Unit}

def fn236 (U : ℕ → M.Sub Unit) : fn2 M := fun e => boxProd fun j : Fin e => U j

theorem map_le2 (hU : Monotone U) {e e' : ℕ} {T : Matrix (Fin e') (Fin e) K}
    (hT : ∀ (i : Fin e') (j : Fin e), (i : ℕ) < j → T i j = 0) : (fn236 U e).map T ≤ fn236 U e' := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun i => ?_
  have sum : (fun _ : Unit => actOn M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
    funext u
    simp [actOn_eq_sum_smul]
  rw [sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases lt_or_ge (i : ℕ) j with h | h
  · rw [hT i j h, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hU h ((mem_boxProd_one_iff_eq_gt_mem _ x).1 hx j))

theorem map_trunc_le (hU : Monotone U) (q e : ℕ) : (fn236 U e).map (trunc K q e) ≤ fn236 U q :=
  map_le2 hU fun _ _ h => ite_eq_right h.ne

theorem mapEq4 (hU : Monotone U) : (fn236 U).MapEqAddLe := fun α β e =>
  map_le2 hU fun i j h => by simp [eqAddOne, h.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem add_one_pullback_eqAdd_eq (hU : Monotone U) (α : K) {β : K} (hβ : β ≠ 0) (e : ℕ) :
    (fn236 U (e + 1)).pullback (eqAddOne α β e) = fn236 U e := by
  refine le_antisymm ?_ (map_le_iff_le_pullback.1 (mapEq4 hU α β e))
  refine (aux293 _ (map_le_iff_le_pullback.1 (map_trunc_le hU e (e + 1)))).trans_eq ?_
  have entry : ∀ i j : Fin e, (trunc K e (e + 1) * eqAddOne α β e) i j =
      (if (i : ℕ) = j + 1 then α else 0) + if (i : ℕ) = j then β else 0 := fun i j => by
    simp [mul_eqAdd_eq_succ, trunc]
  rw [pullback_eq_pullback_mul]
  refine boxProd_pullback_eq_boxProd (fun _ _ h => hU h) (fun i j h => ?_) fun i => by simpa [entry] using hβ
  have h' : (i : ℕ) < j := h
  simp [entry, h'.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem eq_pullback_trunc (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    fn236 U e = (fn236 U q).pullback (trunc K q e) := by
  refine le_antisymm (map_le_iff_le_pullback.1 (map_trunc_le hU q e)) fun x hx => (mem_boxProd_one_iff_eq_gt_mem _ x).2 fun j => ?_
  rcases lt_or_ge (j : ℕ) q with h | h
  · have coeff : actOn M.W (trunc K q e) x ⟨j, h⟩ = x j := by simp [actOn_eq_sum_smul, trunc, Fin.val_inj]
    simpa only [coeff] using (mem_boxProd_one_iff_eq_gt_mem _ _).1 (mem_pullback_one_iff_actOn_mem_one.1 hx)      ⟨j, h⟩
  · exact hU h (hq.ge (mem_top_sub_one _))

variable {g : Matrix (Fin 2) (Fin 2) K}

def fn144 (g : Matrix (Fin 2) (Fin 2) K) (U : ℕ → M.Sub Unit) : fn2 M := fun e => (fn236 U e).map (linFactorZeroPow g e)

theorem eq_pullback_truncMul (hg : g.det ≠ 0) (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    fn144 g U e = (fn236 U q).pullback (truncMulInv g q e) := by
  have unit := (linFactor_det_ne_zero hg e).isUnit
  rw [fn144, map_eq_pullback (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit),
    eq_pullback_trunc hU hq e, pullback_eq_pullback_mul, truncMulInv]

theorem eqAdd_mul_linFactor_eq (hg : g.det ≠ 0) (α β : K) (e : ℕ) : eqAddOne α β e * linFactorZeroPow g e = linFactorZeroPow g (e + 1) *
    eqAddOne ((α * g 1 1 - β * g 1 0) / g.det) ((g 0 0 * β - g 0 1 * α) / g.det) e := by
  rw [NSAbsOneZero.linFactor_add_one_mul]
  congr 2 <;> field_simp <;> rw [Matrix.det_fin_two] <;> ring

theorem mapEq5 (hg : g.det ≠ 0) (hU : Monotone U) : (fn144 g U).MapEqAddLe := fun α β e => by
  rw [fn144, fn144, map_eq_map_mul, eqAdd_mul_linFactor_eq hg, ← map_eq_map_mul]
  exact map_le_map2 _ (mapEq4 hU _ _ e)

theorem add_one_pullback_eqAdd3 (hg : g.det ≠ 0) (hU : Monotone U) {α β : K} (h : g 0 0 * β - g 0 1 * α ≠ 0) (e : ℕ) :
    (fn144 g U (e + 1)).pullback (eqAddOne α β e) = fn144 g U e := by
  rw [← pullback_map_eq2 (linFactor_det_ne_zero hg e) (pullback _ _), pullback_eq_pullback_mul, eqAdd_mul_linFactor_eq hg, ← pullback_eq_pullback_mul, fn144,
    map_pullback_eq (linFactor_det_ne_zero hg _), add_one_pullback_eqAdd_eq hU _ (div_ne_zero h hg), fn144]

end NSAddOneAdd
end ProjLine
end CoreLib
