import Arithmetic.ExplicitBounds.NSOneAlgebraMap.FinrankAlgebraicNumbers2Def

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

def fn95 (P : (𝓞 K)[X][X]) : (𝓞 K)[X][X] := P.sum fun j p => monomial j (derivative p)

def mulSubMulDerivativeSub (M : Struct30 K δ Λ) (e c k : ℕ) (A : (𝓞 K)[X][X]) : (𝓞 K)[X][X] :=
  (e : (𝓞 K)[X][X]) * C M.R * (C M.Δ * fn95 A - fn95 M.g * M.B * derivative A -
    ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A) + (c : (𝓞 K)[X][X]) * C
        (derivative M.R) * C M.Δ * A

def foldlEqGt (M : Struct30 K δ Λ) (l : List (ℕ × ℕ)) (A : (𝓞 K)[X][X]) (k : ℕ) : (𝓞 K)[X][X] :=
  (l.foldl (fun q p => (mulSubMulDerivativeSub M p.1 p.2 q.2 q.1, q.2 + 1)) (A, k)).1

def rangeFlatMapEq (M : Struct30 K δ Λ) (N m : ℕ) (A : (𝓞 K)[X][X]) : (𝓞 K)[X][X] :=
  foldlEqGt M ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)) A 0

end ExplicitBounds2.NSOneAlgebraMap
