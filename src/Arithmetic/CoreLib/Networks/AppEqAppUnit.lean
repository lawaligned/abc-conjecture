module

public import Arithmetic.CoreLib.Networks.ZeroImpSubUnitImp
public import Arithmetic.CoreLib.LatticeSystem.EqOneZeroTheoremCommRing

@[expose] public section

open Matrix Finset
noncomputable section
namespace CoreLib.Networks.NSColNeZero
open LatticeSystem LatticeSystem.Sub

variable {M N : LatticeSystem.{0} ℚ} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem map_eq_mul2 (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : (fn86 q U).map p = fn86 (p * q) U := by
  unfold fn86
  rw [Finset.apply_sup_eq_sup_comp (Sub.map p) (Sub.map3 p) (Sub.bot_sub_map_eq p)]
  refine Finset.sup_congr rfl fun i _ => ?_
  exact Sub.map_eq_map_mul p _ (U i)

theorem fromCols_elim_eq (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    fn86 (fromCols q q') (Sum.elim U U') = fn86 q U ⊔ fn86 q' U' := by
  unfold fn86
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem one_matrix_eq_eq [DecidableEq κ] (K : κ → M.Sub Unit) :
    fn86 (1 : Matrix κ κ ℚ) K = eqGt15 (1 : Matrix κ κ ℚ) K := by
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_inf fun k _ => ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    change (fun _ => ∑ m, (1 : Matrix κ κ ℚ) k m • ∑ u, (1 : Matrix κ κ ℚ) m i • x u) ∈ (K k).1
    by_cases h : k = i
    · subst h
      simpa [one_apply] using hx
    · convert (K k).1.zero_mem using 1
      funext
      simp [one_apply, h]
  · refine inf_eq_gt_pullback (fun k => of fun _ m => (1 : Matrix κ κ ℚ) k m)
      (fun k => of fun m _ => (1 : Matrix κ κ ℚ) m k) ?_
      fun k => Finset.le_sup (f := fun i => Sub.along (fun m => (1 : Matrix κ κ ℚ) m i) (K i)) (mem_univ k)
    ext k l
    simp [Matrix.sum_apply, mul_apply, one_apply]

theorem eqGt_pullback_eq_eqGt (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (K : κ → M.Sub Unit) :
    (eqGt15 p K).pullback q = eqGt15 (p * q) K := by
  unfold eqGt15
  rw [Finset.apply_inf_eq_inf_comp (Sub.pullback q) (Sub.pullback_eq_pullback q) (Sub.top_sub_pullback_eq_top q)]
  refine Finset.inf_congr rfl fun i _ => ?_
  exact Sub.pullback_eq_pullback_mul _ q (K i)

theorem app_eq_app_unit (φ : M.Hom N) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    φ.app μ (fn86 q U) = fn86 q (φ.app Unit ∘ U) := by
  unfold fn86
  rw [map_finset_sup]
  exact Finset.sup_congr rfl fun i _ => φ.fintypeMatrix2 _ _

theorem app_eqGt_eq_app_eqGt (φ : M.Hom N) (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    φ.app μ (eqGt15 p K) = eqGt15 p (φ.app Unit ∘ K) := by
  unfold eqGt15
  rw [map_finset_inf]
  exact Finset.inf_congr rfl fun i _ => φ.fintypeMatrix3 _ _

end CoreLib.Networks.NSColNeZero
