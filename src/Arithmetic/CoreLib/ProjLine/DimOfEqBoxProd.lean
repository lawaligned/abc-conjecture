module

public import Arithmetic.CoreLib.ProjLine.BoxProdFinMulEqGt
public import Arithmetic.CoreLib.FinSystem.MemIInfOneIff

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}
open LatticeSystem LatticeSystem.Sub

theorem actOn_trunc_eq (q e : ℕ) (x : Fin e → M.W) (i : Fin q) :
    actOn M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [actOn_eq_sum_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp [trunc]
    · rw [trunc, ite_eq_right fun e => hj (Fin.ext e.symm), zero_smul]
  · exact Finset.sum_eq_zero fun j _ => by rw [trunc, ite_eq_right fun e' : (i : ℕ) = j => h (e' ▸ j.2), zero_smul]

theorem actOn_mulMatrix_pow_one_add_one_eq (q : ℕ) (x : Fin q → M.W) :
    actOn M.W (mulMatrix (X ^ 1 : K[X]) q (q + 1)) x = Fin.cons 0 x := by
  funext r
  rw [actOn_eq_sum_smul]
  simp only [mulMatrix, ← pow_add, coeff_X_pow]
  refine Fin.cases ?_ (fun r => ?_) r
  · exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by simp; omega), zero_smul]
  · rw [Finset.sum_eq_single r (fun j _ hj => ?_) (by simp)]
    · simp [add_comm]
    · rw [ite_eq_right fun e => hj (Fin.ext (by simp at e; omega)), zero_smul]

namespace SatIsSaturatedNamespace
variable (𝔟 : SatIsSaturatedNamespace M) {g : Matrix (Fin 2) (Fin 2) K}

def dimOfEqBoxProd (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (X : ℕ → M.Sub Unit) : ℝ :=
  FinSystem.dimOf (M := M) (𝔟.fn125 g q ⊓ boxProd fun i : Fin q => X i)

theorem dimOf_zero_eq_zero (X : ℕ → M.Sub Unit) : 𝔟.dimOfEqBoxProd g 0 X = 0 := by
  rw [dimOfEqBoxProd, eq250 (_ ⊓ _) ⊥, FinSystem.dimOf_bot_sub_eq]

theorem dimOf_add_one_eq (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X q = ⊤) :
    𝔟.dimOfEqBoxProd g (q + 1) X = 𝔟.dimOfEqBoxProd g q X + 𝔟.fn262 := by
  have pre : (boxProd fun i : Fin (q + 1) => X i) = (boxProd fun i : Fin q => X i).pullback (trunc K q (q + 1)) := by
    refine eq213 fun x => ?_
    simp only [Sub.mem_pullback_one_iff_actOn_mem_one, mem_boxProd_one_iff_eq_gt_mem, actOn_trunc_eq, Fin.forall_fin_succ', Fin.val_last, h, Sub.mem_top_sub_one, and_true]
    refine forall_congr' fun i => ?_
    rw [dite_eq_left (i.2.trans q.lt_succ_self)]
    rfl
  have mulAddTheoremComm := FinSystem.dimOf_eq_dimOf_map (trunc K q (q + 1)) (𝔟.fn125 g (q + 1))
  rw [𝔟.map_trunc_eq hg q.le_succ, 𝔟.dimOf_eq_mul hg, 𝔟.dimOf_eq_mul hg] at mulAddTheoremComm
  rw [dimOfEqBoxProd, dimOfEqBoxProd, FinSystem.dimOf_eq_dimOf_map (trunc K q (q + 1)), pre, pullback_map_eq_map, 𝔟.map_trunc_eq hg q.le_succ, inf_assoc,
    inf_eq_right.2 (Sub.aux293 _ bot_le)]
  push_cast at mulAddTheoremComm
  linarith

theorem dimOf_add_one_eq_dimOf_eq_gt (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X 0 = ⊥) :
    𝔟.dimOfEqBoxProd g (q + 1) X = 𝔟.dimOfEqBoxProd g q fun i => X (i + 1) := by
  rw [dimOfEqBoxProd, dimOfEqBoxProd, ← FinSystem.dimOf_eq_map_eq_dimOf (pullback_eq_tov747052_mulMatrix (pow_ne_zero 1 X_ne_zero) q 1 (by simp)),
    ← 𝔟.add_pullback_mulMatrix_pow hg q 1, inf_comm (Sub.pullback _ _), pullback_map_eq_map, inf_comm]
  congr 2
  refine eq213 fun x => ?_
  simp only [Sub.mem_map_one_iff_exists_mem_one, mem_boxProd_one_iff_eq_gt_mem, actOn_mulMatrix_pow_one_add_one_eq, Fin.forall_fin_succ, Fin.val_zero, h, Sub.mem_bot_sub_one_iff_eq_zero, Fin.val_succ]
  constructor
  · rintro ⟨h₀, hx⟩
    exact ⟨Fin.tail x, hx, by rw [← show x 0 = 0 from congrFun h₀ (), Fin.cons_self_tail]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩

theorem dimOf_add_eq_dimOf_add_mul (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i ≥ q, X i = ⊤) (n : ℕ) :
    𝔟.dimOfEqBoxProd g (q + n) X = 𝔟.dimOfEqBoxProd g q X + n * 𝔟.fn262 := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, 𝔟.dimOf_add_one_eq hg (h _ (by omega)), ih]; push_cast; ring

theorem dimOf_add_eq_dimOf (hg : g.det ≠ 0) (q : ℕ) {n : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i < n, X i = ⊥) :
    𝔟.dimOfEqBoxProd g (q + n) X = 𝔟.dimOfEqBoxProd g q fun i => X (i + n) := by
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, 𝔟.dimOf_add_one_eq_dimOf_eq_gt hg (h 0 (by omega)), ih fun i hi => h _ (by omega)]
    rfl

theorem dimOf_one_eq_dimOf (hg : g.det ≠ 0) (X : ℕ → M.Sub Unit) :
    𝔟.dimOfEqBoxProd g 1 X = FinSystem.dimOf (M := M) (𝔟.eq20 (subZeroOne g) ⊓ X 0) := by
  have co : ∀ x : Fin 1 → M.W, actOn M.W (coordOf K 1 0) x = fun _ => x 0 := fun x => by
    funext u
    simp [actOn_eq_sum_smul, coordOf]
  have ker : LatticeSystem.Sub.pullback (M := M.toLatticeSystem) (coordOf K 1 0) ⊥ = ⊥ := bot_unique fun x hx => by
    rw [Sub.mem_pullback_one_iff_actOn_mem_one, co] at hx
    exact Sub.mem_bot_sub_one_iff_eq_zero.2 (funext fun i => by rw [Subsingleton.elim i 0]; exact congrFun (Sub.mem_bot_sub_one_iff_eq_zero.1 hx) ())
  rw [dimOfEqBoxProd, ← FinSystem.dimOf_eq_map_eq_dimOf ker, ← 𝔟.one_map_coordOf_one_zero_eq_subZero hg, ← pullback_map_eq_map]
  congr 3
  exact eq213 fun x => by simp [mem_boxProd_one_iff_eq_gt_mem, co]

end SatIsSaturatedNamespace
end ProjLine
end CoreLib
