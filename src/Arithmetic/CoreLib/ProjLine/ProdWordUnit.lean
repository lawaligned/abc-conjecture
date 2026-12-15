module

public import Arithmetic.CoreLib.ProjLine.StepEqTheoremPred
public import Arithmetic.CoreLib.ProjLine.MapTensorEqMap
public import Arithmetic.CoreLib.ProjLine.MulMulMatrixAddOne
import Arithmetic.CoreLib.ProjLine.MulDegreeLtAdd
import Arithmetic.CoreLib.FinSystem.MemIInfOneIff
import Arithmetic.CoreLib.RFiltration.StepLeStepAdd

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators Kronecker
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
namespace NSFintypeSubStruct
open LatticeSystem.Sub FinSystem
variable {K : Type} [Field K] {M : FinSystem.{0} K} {k : ℕ} {𝒰 𝒰' : Set (M.Sub Unit)}

theorem boxProd_fin_eq_gt_boxProd_fin_eq {U U' arg6 : ℕ → M.Sub Unit} (hU : ∀ i j, U i ⊓ U' j ≤ arg6 (i + j)) (e e' n : ℕ) :
    ((boxProd fun i : Fin e => U i).fn169 (boxProd fun j : Fin e' => U' j)).map (eq6 K e e' n) ≤
      boxProd fun r : Fin n => arg6 r := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := mem_one_iff_eq_gt_mem_one2.1 hx
  refine (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun r => ?_
  have sum : (fun _ : Unit => actOn M.W (eq6 K e e' n) x r) = ∑ q, eq6 K e e' n r q • fun _ : Unit => x q := by
    funext u
    simp [actOn_eq_sum_smul]
  rw [sum]
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [eq6]
  split_ifs with hr
  · rw [one_smul, hr]
    exact hU _ _ ⟨(mem_boxProd_one_iff_eq_gt_mem _ _).1 (col q.2) q.1, (mem_boxProd_one_iff_eq_gt_mem _ _).1 (row q.1) q.2⟩
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem struct_boxProd2 {J : Type} [Fintype J] {A : J → M.Sub Unit} (hA : ∀ j, LatticeSystem.Struct70 𝒰 Unit (A j)) :
    LatticeSystem.Struct70 𝒰 J (boxProd A) := by
  rw [boxProd, ← Finset.inf_univ_eq_iInf]
  exact LatticeSystem.Struct70.struct_inf _ fun j _ => (hA j).comap _

theorem natDegree_add_lt_add (D : Data2 M k) (n : ℕ) : D.mul11.natDegree + n < n + 2 * D.eq_add + 1 := by
  have deg : D.mul11.natDegree ≤ ∑ v, 2 * D.R v :=
    (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => NSBinaryMonomialsMul.linFactor_pow_natDegree_le _ _ _)
  rw [← Finset.mul_sum, ← Data2.eq_add] at deg
  omega

theorem add_one_add_one_eq_addOne_add (D : Data2 M k) {d n m N : ℕ} (hm : m = min d (2 * D.eq_add)) (hN : N = n + 2 * D.eq_add) :
    D.add3 (d + 1) (n + 1) = (D.addOne (m + 1) (N + 1)).pullback (mulMatrix D.mul11 (n + 1) (N + 1)) := by
  rw [hm, hN, Data2.add3, Nat.add_min_add_right, add_right_comm n 1]

structure ProdWordUnit (𝒰 𝒰' : Set (M.Sub Unit)) (D D' D'' : Data2 M k) : Prop where
  prod : FintypeSubStruct 𝒰 𝒰'
  word : ∀ v a, LatticeSystem.Struct70 𝒰 Unit ((D.z v).step a)
  structUnitStep : ∀ v a, LatticeSystem.Struct70 𝒰' Unit ((D'.z v).step a)
  g' : D'.g = D.g
  g'' : D''.g = D.g
  z : ∀ v, D''.z v = D.z v ⊞₂ D'.z v
  R : ∀ v, D''.R v = D.R v + D'.R v

namespace ProdWordUnit
variable {D D' D'' : Data2 M k} (h : ProdWordUnit 𝒰 𝒰' D D' D'')
include h

theorem eq_add : D''.eq_add = D.eq_add + D'.eq_add := by simp only [Data2.eq_add, h.R, Finset.sum_add_distrib]

theorem mul11 : D''.mul11 = D.mul11 * D'.mul11 := by
  simp only [Data2.mul11, h.R, h.g', h.g'', mul_add, pow_add, Finset.prod_mul_distrib]

theorem fn138 (d d' : ℕ) : ((D.fn138 (d + 1)).fn169 (D'.fn138 (d' + 1))).map (eq6 K (d + 1) (d' + 1) (d + d' + 1)) ≤
    D''.fn138 (d + d' + 1) := by
  refine le_iInf (α := M.Sub _) fun v => ?_
  refine (map_le_map2 _ (le243 (iInf_le (α := M.Sub _) _ v) (iInf_le (α := M.Sub _) _ v))).trans ?_
  rw [← h.prod.map_tensor_eq_map (struct_boxProd2 fun _ => h.word v _) (struct_boxProd2 fun _ => h.structUnitStep v _), map_eq_map_mul, h.g', h.g'',
    add_one_add_one_add_one_mul, ← map_eq_map_mul]
  refine map_le_map2 _ (boxProd_fin_eq_gt_boxProd_fin_eq (U := fun i => (D.z v).step (D.R v - i))
    (U' := fun j => (D'.z v).step (D'.R v - j)) (arg6 := fun r => (D''.z v).step (D''.R v - r)) (fun i j => ?_) ..)
  rw [h.z, h.R]
  exact (RFiltration.step_le_step_add ..).trans_eq (congrArg _ (by push_cast; ring))

variable [Infinite K]

theorem addOne {d d' n n' : ℕ} (hn : d ≤ n) (hn' : d' ≤ n') :
    ((D.addOne (d + 1) (n + 1)).fn169 (D'.addOne (d' + 1) (n' + 1))).map (eq6 K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.addOne (d + d' + 1) (n + n' + 1) := by
  have word := (D.struct_fin_add_and h.word 0 (d + 1)).2
  have structUnitStep := (D'.struct_fin_add_and h.structUnitStep 0 (d' + 1)).2
  refine map_le_iff_le_pullback.2 (h.prod.iSup_sub_iSup_sub (fun _ => word.map _) (fun _ => structUnitStep.map _) fun i j => ?_)
  rw [← map_le_iff_le_pullback, ← h.prod.map_tensor_eq_map word structUnitStep, map_eq_map_mul,
    mul_mulMatrix_add_one (by rw [natDegree_X_pow]; omega) (by rw [natDegree_X_pow]; omega), ← map_eq_map_mul, ← pow_add]
  exact (map_le_map2 _ (h.fn138 d d')).trans (le_iSup_of_le (α := M.Sub _) ⟨i + j, by omega⟩ le_rfl)

theorem add3 (d d' n n' : ℕ) :
    ((D.add3 (d + 1) (n + 1)).fn169 (D'.add3 (d' + 1) (n' + 1))).map (eq6 K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.add3 (d + d' + 1) (n + n' + 1) := by
  have eq_add := h.eq_add
  have le : min d (2 * D.eq_add) + min d' (2 * D'.eq_add) + 1 ≤ d + d' + 1 := by omega
  refine le_trans ?_ (D''.monotone_add le _)
  rw [add_one_add_one_eq_addOne_add D rfl rfl, add_one_add_one_eq_addOne_add D' rfl rfl,
    add_one_add_one_eq_addOne_add D'' (m := min d (2 * D.eq_add) + min d' (2 * D'.eq_add)) (N := n + 2 * D.eq_add + (n' + 2 * D'.eq_add)) (by omega)
      (by omega), map_le_iff_le_pullback, pullback_eq_pullback_mul, h.mul11, ← mul_mulMatrix_add_one (natDegree_add_lt_add D n) (natDegree_add_lt_add D' n'), ← pullback_eq_pullback_mul]
  exact (pullback_le_pullback_tensor ..).trans (aux293 _ (map_le_iff_le_pullback.1 (h.addOne (by omega) (by omega))))

theorem eq20 {p : K × K} (hp : p ≠ 0) (d d' : ℕ) :
    (D.theoremPredEq (d + 1)).eq20 p ⊓ (D'.theoremPredEq (d' + 1)).eq20 p ≤ (D''.theoremPredEq (d + d' + 1)).eq20 p := by
  rw [D.theoremPred_eq_add_map _ hp, D'.theoremPred_eq_add_map _ hp, D''.theoremPred_eq_add_map _ hp]
  refine le_trans ?_ (map_le_map2 _ (h.add3 d d' d d'))
  rw [map_eq_map_mul, binaryMonomials_add_one_mul_add_one_add, ← map_eq_map_mul,
    h.prod.map_tensor_eq_map (D.struct_fin_add_and h.word _ _).1 (D'.struct_fin_add_and h.structUnitStep _ _).1]
  exact fun y hy => mem_map_selMat_one.2 ⟨fun _ => y (), mem_one_iff_eq_gt_mem_one2.2 ⟨fun _ => hy.1, fun _ => hy.2⟩, rfl⟩

theorem aux29 {p : K × K} (hp : p ≠ 0) (a b : ℝ) :
    (D.eqGtTheoremPred.eq20 p).step a ⊓ (D'.eqGtTheoremPred.eq20 p).step b ≤ (D''.eqGtTheoremPred.eq20 p).step (a + b) := by
  have bot : ∀ E : Data2 M k, (E.theoremPredEq 0).eq20 p = ⊥ := fun E => by rw [E.theoremPred_eq_add_map _ hp, E.add_zero_eq_bot, LatticeSystem.Sub.bot_sub_map_eq]
  simp only [Data2.step_eq_theoremPred]
  rcases ha : D.fn248 a with _ | d
  · exact inf_le_left.trans ((bot D).trans_le bot_le)
  rcases hb : D'.fn248 b with _ | d'
  · exact inf_le_right.trans ((bot D').trans_le bot_le)
  refine (h.eq20 hp d d').trans (SatIsSaturatedNamespace.le244 (D''.monotone_add ?_) p)
  have ceil := Int.ceil_add_le a b
  have eq_add := h.eq_add
  simp only [Data2.fn248] at ha hb ⊢
  omega

theorem add {p : K × K} (hp : p ≠ 0) : D''.eqGtTheoremPred.eq20 p = D.eqGtTheoremPred.eq20 p ⊞₂ D'.eqGtTheoremPred.eq20 p :=
  (RFiltration.eq259 (h.aux29 hp) (by
    simp only [Data2.average_eq_sum_average _ hp, h.z, RFiltration.average_eq_average_add_average, Finset.sum_add_distrib, le_refl])).symm
end ProdWordUnit

end NSFintypeSubStruct
end ProjLine
end CoreLib
