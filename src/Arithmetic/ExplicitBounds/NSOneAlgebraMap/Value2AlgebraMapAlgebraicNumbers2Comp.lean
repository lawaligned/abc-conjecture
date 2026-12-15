import Arithmetic.ExplicitBounds.NSOneAlgebraMap.MulValue2AlgebraMapAlgebraicNumbers

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers2 Ω]

private theorem foldl_eq_gt_one (M : Struct30 K δ Λ) (ι : K →+* AlgebraicNumbers2) (Pred36 : Struct21 Ω) (y : Ω)
    (hM : M.Pred5 ι Pred36 y)
    (l : List (ℕ × ℕ)) (A : (𝓞 K)[X][X]) (k : ℕ) :
    l.foldl (fun u (p : ℕ × ℕ) => (p.1 : Ω) * value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y
        (.C M.R) * Pred36.d u +
        (p.2 : Ω) * Pred36.d (value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y (.C M.R)) * u)
        (value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y A / value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y
            (.C M.Δ) ^ (k + 1)) =
      value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y (foldlEqGt M l A k) /
        value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y (.C M.Δ) ^ (k + l.length + 1) := by
  induction l generalizing A k with
  | nil => simp [foldlEqGt]
  | cons p l ih =>
    rw [List.foldl_cons, mul_value2_algebraMap_algebraicNumbers2 M ι Pred36 y hM, ih]
    simp only [foldlEqGt, List.foldl_cons, List.length_cons]
    congr 2
    omega
theorem value2_algebraMap_algebraicNumbers2_comp_value2 (M : Struct30 K δ Λ) (ι : K →+* AlgebraicNumbers2) (Pred36 : Struct21 Ω) (y : Ω)
    (hM : M.Pred5 ι Pred36 y)
    (N m : ℕ) (A : (𝓞 K)[X][X]) :
    Pred36.fn8 (value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y (.C M.R)) N m
        (value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y A / value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y
            (.C M.Δ)) =
      value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y (rangeFlatMapEq M N m A) /
        value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y (.C M.Δ) ^ (N * m + 1) := by
  have hlen : ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)).length =
      N * m := by
    simp [List.length_flatMap, List.sum_replicate]
  have h := foldl_eq_gt_one M ι Pred36 y hM ((List.range N).flatMap fun e => (List.range m).map fun i =>
      (e + 1, m - i)) A 0
  rw [hlen, zero_add, pow_one, zero_add] at h
  exact h

end ExplicitBounds2.NSOneAlgebraMap
