module

public import Arithmetic.CoreLib.Networks.ConvexHullRangeDef
public import Arithmetic.CoreLib.Networks.DefSumSumImpNodeElim
import Arithmetic.CoreLib.Networks.PowerOfNeZero

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem dvd_and_exists_imp (F : Flat) {T : fn2 B Z W V X} {y : V → Plane} (h0 : T ≠ 0) (hy : 0 < Flat.halfPerimeter y)
    {D : FintypeDecidableEqFintypeDecidableEqFintype B} {ε γ₀ : ℝ} (hD : D.And3 ε γ₀) (hγ : 0 < γ₀) (hR : ∀ b, D.absEqNodePos b ⊆ convexHullRangeDef y) {κ e₀ : ℝ}
    (hκ : 0 ≤ κ) (h : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (mul6 (D.absEqNodePos b) - mul6 (D.absNodeEqAnd t b)) ≤ fn257 F T y fun b => convexHull ℝ (D.absNodeEqAnd t b))
    {ε' : ℝ} (hε' : 0 < ε') (q : ℕ) (hq : 0 < q) :
    ∃ N > 0, q ∣ N ∧ ∃ t : Imp5 D (Fin N → Z) (Fin N → W), t.impEqNoneSum (T.powerOf N) ≠ 0 ∧
      (∀ i, κ * N * D.sumEqDef i ≤ t.fn227 i) ∧
      ∑ b, t.aux32 b + N * (e₀ - ε') ≤ F.val (defSumLogStruct (t.impEqNoneSum (T.powerOf N)) (D.elimPosElimEqGt y)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨n, hn, t, x2, hs, fn94⟩ := NSDivEqNone.impEq_powerOf_ne_zero F (NSDivEqNone.powerOf_ne_zero2 h0 q) hy hD hγ hR
    (κ := q * κ) (e₀ := q * e₀) (by positivity) (fun t ψ hψ => by
      rw [ψ.pow, mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left ((h _ fun j => (t j).2).trans (le_subsetConvex F hψ)) hq'.le) (mul_pos hq' hε')
  obtain ⟨t', h1, h2, hres⟩ := NSDivEqNone.aux_eq_aux_and t (S := (T.powerOf q).powerOf n) (T := T.powerOf (n * q)) _
    (fun w k => w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun _ x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) (NSDivEqNone.powerOf_eq_powerOf3 T n q)
  refine ⟨n * q, mul_pos hn hq, dvd_mul_left q n, t', hres.ne_zero14 x2, fun i => ?_, ?_⟩
  · rw [h2]
    refine le_trans (le_of_eq ?_) (hs i)
    push_cast
    ring
  · refine le_trans (le_of_eq ?_) (fn94.trans (F.toImpZeroImp.eq52 hres _))
    simp only [h1]
    push_cast
    ring

end CoreLib.Networks
