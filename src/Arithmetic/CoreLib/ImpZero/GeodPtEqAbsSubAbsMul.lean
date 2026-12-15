module

public import Arithmetic.CoreLib.PlaneEqGtDefSum
import Arithmetic.CoreLib.NSEq.PlaneAbsZeroLe

@[expose] public section

open Finset Filter Topology

namespace CoreLib

namespace ImpZero
variable {P : Type} (G : ImpZero P)

theorem geodPt_eq_abs_sub_abs_mul (p q : P) {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geodPt p q r) (G.geodPt p q s) = |r - s| * G.d p q :=
  NSEq17.geodPt_eq_abs_sub_abs_mul G p q hr hs
theorem geodPt_le_one_sub_mul_add_mul (p q p' q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geodPt p q r) (G.geodPt p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' :=
  NSEq17.geodPt_le_one_sub_mul_add_mul G p q p' q' hr
theorem convexOn_icc_zero_one_eq_gt_geodPt (a b q : P) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.geodPt a b s) :=
  NSEq17.convexOn_icc_zero_one_eq_gt_geodPt G a b q
theorem differentiableAt_eq_gt_geodPt (a b q : P) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < r₁) (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.geodPt a b s)) r :=
  NSEq17.differentiableAt_eq_gt_geodPt G a b q h0 h h1

theorem eq_gt_sum_smul_of_exists_flat (a b q : P) (r θ : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hab : 0 < G.d a b) (hq : 0 < G.d q (G.geodPt a b r))
    (hd : HasDerivAt (fun s => G.d q (G.geodPt a b s)) (-Real.cos θ * G.d a b) r)
    (A B Q c : Plane) (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.geodPt a b r) • !₂[Real.cos θ, Real.sin θ]) (hc : 0 < c 1) :
    ∃ F' : Flat, F'.Pred35 ∧ (∀ O, G.Struct19 O → F'.Struct19 O) ∧
      ∀ (x : Struct33 P) (N ε : ℝ) (l : x.V → Fin 3 → ℝ), x.ExistsFinsetNe N → 0 ≤ ε →
        (∀ v, (∀ i, 0 ≤ l v i) ∧ ∑ i, l v i = 1) →
        (∀ v, ∑ i, l v i * (G.d (x.y v) (![a, b, q] i) ^ 2 -
          dist (∑ j, l v j • ![A, B, Q] j) (![A, B, Q] i) ^ 2) ≤ ε ^ 2) →
        F'.val { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } ≤ G.val x + ε * N :=
  NSEq17.eq_gt_sum_smul_of_exists_flat G a b q r θ hr hθ hab hq hd A B Q c hA hB hQ hc

end ImpZero

end CoreLib
