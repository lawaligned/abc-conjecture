import Arithmetic.ExplicitBounds.SubspaceTheorem.AbsInlEq
import Arithmetic.ExplicitBounds.SubspaceTheorem.SumMemRangeTeichmullerCoeff
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
def kappa4 (N t : ℕ) : ℕ := 24 * N * (N + 1) * (t + 1)
def kappa5 (N t : ℕ) : ℕ := kappa4 N t ^ 2
def kappa6 (N q : ℕ) : ℕ := Nat.log 2 (8 * (q + 1) * N) + 1
def kappa7 (N q : ℕ) : ℕ := N + (kappa6 N q + 1) * N + kappa6 N q
def kappa8 (N q : ℕ) : ℕ := kappa6 N q + 2 * kappa7 N q + 4
def kappa9 (N q t : ℕ) : ℕ := 16 * N * kappa8 N q * (t + 1)
def kappa10 (N q t : ℕ) : ℕ := 4 ^ ((kappa9 N q t + 3 + kappa6 N q + 1) / 2) - 1
def kappa11 (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) + 1
def kappa12 (N q d t : ℕ) : ℕ := (4 * kappa10 N q t + 4) * (kappa10 N q t + 1) * (kappa5 N t +
    1) + 8 * kappa11 N q d t + 5
def kappa13 (N q d t : ℕ) : ℕ := d * ((kappa10 N q t + 1) * N * (kappa9 N q t + kappa8 N q) + 1)
def kappa14 (N q d t : ℕ) : ℕ := N * (kappa9 N q t + kappa8 N q) * kappa12 N q d t
def kappa9MulSumSubOne (N q t : ℕ) (g : FinImpFinAddOne N q (kappa5 N t)) : ℕ :=
  kappa9 N q t * ((∑ i, (g.2 i : ℕ)) - 1) - kappa8 N q
def kappa15 (N q t : ℕ) : ℕ := kappa9 N q t * N * kappa5 N t
def kappa16 (N q d t : ℕ) : ℕ := addMulAddPowMul (kappa10 N q t) (kappa14 N q d t)
def kappa17 (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * kappa12 N q d t * (2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t) + kappa12 N q
      d t +
    2 * kappa16 N q d t * N)
def kappa18 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * kappa16 N q d t
  | j + 2 => kappa18 N q d t u (j + 1) + kappa16 N q d t +
      (d - 1) * (4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u)
def kappa19 (N q d t u j : ℕ) : ℕ := 4 * (kappa18 N q d t u (j - 1) + kappa16 N q d t) + 2 + kappa17 N q d t u
def absZeroEqGtKappa12 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => kappa12 N q d t
  | j + 1 => kappa19 N q d t u (j + 2)
def kappa20 (N q t : ℕ) : ℕ := q * (kappa5 N t + 1) ^ N
def kappa21 (N q d t : ℕ) : ℕ :=
  4 * kappa11 N q d t * kappa13 N q d t + 4 * kappa11 N q d t + kappa15 N q t * kappa20 N q t * (8 * d * N +
      8) + 4 * N + 4
def kappa22 (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + kappa10 N q t + kappa5 N t + kappa11 N q d t + kappa12 N q d t + kappa13 N q d t + kappa15 N q t +
    kappa14 N q d t + kappa16 N q d t + kappa17 N q d t u + kappa18 N q d t u (d + 1) + kappa19 N q d t u (d +
        1) +
    kappa21 N q d t + kappa20 N q t + 10) ^ 8

def absInlEq15 (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : FinSubOne3 N q d (kappa5 N t) → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * kappa11 N q d t + c ρ i + 1 / (2 * kappa13 N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * kappa11 N q d t - (kappa9 N q t * ∑ i, c ρ i + N * kappa8 N q) + 1 / (2 * kappa13 N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * kappa11 N q d t : ℝ), (2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N
        q d t,
      kappa21 N q d t, (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, kappa21 N q d t, kappa21 N q d t]
          : Fin 8 → ℝ) k
  | _ => kappa21 N q d t

def absZeroEqGtMul (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * kappa11 N q d t * kappa13 N q d t + kappa11 N q d t + 1) * kappa12 N q d t
  | j + 1 => d * (kappa12 N q d t * ((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11
      N q d t) +
      kappa16 N q d t * N) + (1 + 1 / (4 * d)) * h' * kappa18 N q d t u (j + 2)

end ExplicitBounds2.SubspaceTheorem2
