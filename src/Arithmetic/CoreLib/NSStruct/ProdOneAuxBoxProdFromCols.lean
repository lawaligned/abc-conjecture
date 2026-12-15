module

public import Arithmetic.CoreLib.DegreeFn.StructBoxProd
public import Arithmetic.CoreLib.NSStruct.BoxProdFinEq
public import Arithmetic.CoreLib.NSStruct.SumFinMulTheoremZero
import Arithmetic.CoreLib.NSAbsLe.StructPullbackBot
import Arithmetic.CoreLib.GlobalSystem.AuxSymmEq
import Arithmetic.CoreLib.LatticeSystem.PiProdMapBlockDiagonalEq

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib
namespace NSStruct
open GlobalSystem LatticeSystem.Sub Matrix
variable {A : GlobalSystem} (d : DegreeFn A) {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]
  [DecidableEq J]

omit [Fintype ι] [Fintype κ] [Fintype J] in
theorem castMat_blockDiagonal_eq_blockDiagonal (t : J → Matrix κ ι ℤ) :
    castMat ℚ (blockDiagonal t) = blockDiagonal fun j => castMat ℚ (t j) := blockDiagonal_map t _ Int.cast_zero

theorem piProd_blockDiagonal_eq_sum {S : J → A.M.Sub ι} (hS : ∀ j, A.Struct70 (S j)) (t : J → Matrix κ ι ℤ) :
    d.fn269 (LatticeSystem.Sub.piProd S) (blockDiagonal t) = ∑ j, d.fn269 (S j) (t j) := by
  have h6 : aux23 (blockDiagonal t) (LatticeSystem.Sub.piProd S) = LatticeSystem.Sub.piProd fun j => aux23 (t j) (S j) := by
    rw [aux23, castMat_blockDiagonal_eq_blockDiagonal, piProd_map_blockDiagonal_eq]
  have h8 : botEq (blockDiagonal t) (LatticeSystem.Sub.piProd S) = LatticeSystem.Sub.piProd fun j => botEq (t j) (S j) := by
    rw [botEq, castMat_blockDiagonal_eq_blockDiagonal, ← piProd_eq_gt_bot, piProd_pullback_blockDiagonal_eq, ← piProd_eq_gt_eq_piProd]
  have relInclOfMapCastMatInclOf : ∀ ℓ, A.relInclOfMapCastMatInclOf ℓ (blockDiagonal t) (LatticeSystem.Sub.piProd S) = ∑ j, A.relInclOfMapCastMatInclOf ℓ (t j) (S j) := fun ℓ => by
    rw [GlobalSystem.relInclOfMapCastMatInclOf, show LatticeSystem.Sub.map _ _ = _ from h6, inclOf_piProd_sub_eq, inclOf_piProd_sub_eq, piProd_map_blockDiagonal_eq, LatticeSystemRelFintypeSubImp.rel_piProd_eq_sum_rel]
    exact ENNReal.toReal_sum fun j _ => relIncl_ne ℓ (d.summable _ _ (hS j))
  have tau : A.fn119 (blockDiagonal t) (LatticeSystem.Sub.piProd S) = ∑ j, A.fn119 (t j) (S j) := by
    simp only [GlobalSystem.fn119, relInclOfMapCastMatInclOf, Finset.mul_sum]
    exact Summable.tsum_finsetSum fun j _ => summable_primes_eq_gt_log_mul_relIncl (d.summable _ _ (hS j))
  rw [DegreeFn.fn269, h6, h8, tau, d.deg_piProd_sub_eq_sum_deg hS, d.deg_piProd_sub_eq_sum_deg fun j => struct_botEq _ (hS j),
    d.deg_piProd_sub_eq_sum_deg fun j => struct_map_sub _ (hS j)]
  simp only [DegreeFn.fn269, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem prodOne_piProd_blockDiagonal_eq {S : J → A.M.Sub ι} (hS : ∀ j, A.Struct70 (S j)) (t : J → Matrix κ ι ℚ) :
    d.prodOneSubDimOf (LatticeSystem.Sub.piProd S) (blockDiagonal t) = ∑ j, d.prodOneSubDimOf (S j) (t j) := by
  let N : ℤ := prodOneDen (blockDiagonal t)
  have hN₀ : N ≠ 0 := Int.natCast_ne_zero.2 (zero_lt_prodOne _).ne'
  let t' : J → Matrix κ ι ℤ := fun j => of fun k i => prodOneMulNum (blockDiagonal t) (k, j) (i, j)
  have cast : ∀ j, castMat ℚ (t' j) = (N : ℚ) • t j := fun j => by
    ext k i
    simpa [N, t'] using congrFun (congrFun (castMat_prodOne_eq_prodOne_smul (blockDiagonal t)) (k, j)) (i, j)
  rw [d.prodOne_eq_sub_dimOf (struct_piProd_sub hS) hN₀ (t' := blockDiagonal t')
    (by rw [castMat_blockDiagonal_eq_blockDiagonal, ← blockDiagonal_smul]; exact congrArg _ (funext cast)), piProd_blockDiagonal_eq_sum d hS,
    piProd_map_blockDiagonal_eq, FinSystem.dimOf_piProd_sub_eq, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (d.prodOne_eq_sub_dimOf (hS j) hN₀ (cast j)).symm

variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem prodOne_aux_fromCols_smul (h₀ : A.Struct70 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : A.M.Sub Unit} (hU : A.Struct70 U)
    {c q : ℚ} (hc : 0 < c) (hq : 0 < q) (hn : AbsLeDef t (q / c : ℚ)) :
    d.prodOneSubDimOf (aux51 S₀ U) (fromCols (c • t) (q • 1)) ≤ (1 - FinSystem.dimOf U) * Real.log c + FinSystem.dimOf U * Real.log q +
      d.prodOneSubDimOf S₀ t - d.prodOnePullbackDef S₀ t U + 3 * mulLogMul (2 * Fintype.card ι + 1) := by
  have e : fromCols (c • t) (q • (1 : Matrix Unit Unit ℚ)) = c • fromCols t ((q / c) • 1) := by
    ext k (i | i) <;> simp [mul_div_cancel₀ _ hc.ne']
  have top : (aux51 S₀ U).map (fromCols t ((q / c) • (1 : Matrix Unit Unit ℚ))) = ⊤ := by
    rw [oplus_map_fromCols_eq, ht, top_sup_eq]
  have h := (abs_le.1 (d.abs_prodOne_sub_prodOne_sub_prodOne_aux h₀ ht hU (div_pos hq hc) hn)).2
  have hc' : (0 : ℝ) < c := Rat.cast_pos.2 hc
  rw [Rat.cast_div, Real.log_div (Rat.cast_pos.2 hq).ne' hc'.ne'] at h
  rw [e, d.prodOne_smul_eq_prodOne (struct_aux2 h₀ hU) _ hc.ne', top, show FinSystem.dimOf (⊤ : A.M.Sub Unit) = 1 from A.mass,
    abs_of_pos hc']
  linarith

theorem prodOne_aux_boxProd_fromCols {Γ : A.M.Sub ι'} (hΓ : A.Struct70 Γ) (h₀ : A.Struct70 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤)
    {U : J → A.M.Sub Unit} (hU : ∀ j, A.Struct70 (U j)) {r : Matrix J ι' ℚ} {g : J → Matrix ι ι' ℚ} {c : J → ℚ} {q : ℚ}
    (hc : ∀ j, c j ≠ 0) (hg : ∀ j, AbsLeDef (g j) 1) (h6 : ∀ j, (Γ.map (g j) : A.M.Sub ι) ≤ S₀)
    (hr : ∀ j i, r j i = c j * (t * g j) () i)
    (top : ((aux51 Γ (ProjLine.boxProd U)).map (fromCols r (q • 1)) : A.M.Sub J) = ⊤) :
    d.prodOneSubDimOf (aux51 Γ (ProjLine.boxProd U)) (fromCols r (q • 1)) ≤ ∑ j, d.prodOneSubDimOf (aux51 S₀ (U j)) (fromCols (c j • t) (q • 1)) +
      3 * mulLogMul ((Fintype.card ι + 1) * Fintype.card J + (Fintype.card ι' + Fintype.card J)) := by
  have hS := struct_aux2 hΓ (struct_boxProd2 hU)
  let B : J → Matrix (ι ⊕ Unit) (ι' ⊕ J) ℚ := fun j => fromBlocks (g j) 0 0 (eqOneZeroTheoremCommRing ℚ fun _ => j)
  let G : Matrix ((ι ⊕ Unit) × J) (ι' ⊕ J) ℚ := of fun p => B p.2 p.1
  let T : J → Matrix Unit (ι ⊕ Unit) ℚ := fun j => fromCols (c j • t) (q • 1)
  have eqGt15 : blockDiagonal T * G = eqOneZeroTheoremCommRing ℚ (Prod.snd : Unit × J → J) * fromCols r (q • 1) := by
    ext ⟨k, j⟩ i
    have : (blockDiagonal T * G) (k, j) i = (T j * B j) k i := by
      simp [mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, G]
    rw [this, eqOne_mul_eq_submatrix, fromCols_mul_fromBlocks]
    cases i <;> simp [hr, eqOneZeroTheoremCommRing, one_apply, eq_comm]
  have norm : AbsLeDef G 1 := fun p => NSAbsLe.absLe_fromBlocks (hg p.2) NSAbsLe.absLe_zero_matrix_one NSAbsLe.absLe_zero_matrix_one
    (fun k i => by rw [eqOneZeroTheoremCommRing]; split_ifs <;> simp) p.1
  have le : (aux51 Γ (ProjLine.boxProd U)).map G ≤ LatticeSystem.Sub.piProd fun j => aux51 S₀ (U j) := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_piProd_one_iff_eq_gt.2 fun j => ?_
    change actOn A.M.W (B j) x ∈ _
    rw [actOn_fromBlocks_eq_elim_actOn_eq, actOn_zero_eq_zero, actOn_zero_eq_zero, add_zero, zero_add, actOn_eqOne_eq_gt]
    exact ⟨h6 j ⟨_, hx.1, rfl⟩, NSAbsLe.mem_boxProd_one_iff_eq_gt_mem.1 hx.2 j⟩
  have top' : (LatticeSystem.Sub.piProd fun j => aux51 S₀ (U j)).map (blockDiagonal T) = ⊤ := by
    rw [piProd_map_blockDiagonal_eq, ← piProd_eq_gt_top]
    congr 1
    funext j
    rw [oplus_map_fromCols_eq, map_smul_eq_map2 (hc j).isUnit, ht, top_sup_eq]
  have snd : Function.Injective (Prod.snd : Unit × J → J) := Prod.snd_injective
  have mon := d.aux18 (struct_piProd_sub fun j => struct_aux2 h₀ (hU j)) hS (t := blockDiagonal T) (t' := blockDiagonal T * G)
    one_pos norm le (by rw [sub_self, pullback_zero_matrix_eq]; exact le_top)
    (by rw [top', eqGt15, ← LatticeSystem.Sub.map_eq_map_mul, top, LatticeSystem.Sub.top_sub_map_eq (eqOne_mul_eqOne_transpose snd)])
  have perm := d.prodOne_aux_submatrix_symm (Equiv.refl _) (Equiv.uniqueProd J Unit).symm hS (fromCols r (q • 1))
  rw [NSActOnCast2.aux_refl_eq] at perm
  rw [prodOne_piProd_blockDiagonal_eq d fun j => struct_aux2 h₀ (hU j), eqGt15, eqOne_mul_eq_submatrix, Real.log_one, mul_zero, add_zero, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_unit] at mon
  exact perm.ge.trans mon

omit [DecidableEq J] in
theorem aux112 (t : Matrix Unit ι ℚ) {c : J → ℚ} (hc : ∀ j, 0 < c j) :
    ∃ q : ℚ, 0 < q ∧ ∀ j, AbsLeDef t (q / c j : ℚ) := by
  obtain ⟨q, hq⟩ := Finite.exists_le fun p : J × ι => |t () p.2| * c p.1
  refine ⟨max q 1, lt_max_of_lt_right one_pos, fun j k i => ?_⟩
  rw [← Rat.cast_abs, Rat.cast_le, le_div_iff₀ (hc j)]
  exact le_max_of_le_left (hq (j, i))

end NSStruct
end CoreLib
