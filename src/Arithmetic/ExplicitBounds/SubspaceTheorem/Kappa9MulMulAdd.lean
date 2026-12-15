import Arithmetic.ExplicitBounds.SubspaceTheorem.AbsInlEq2
import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa8

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2

def mulAddOneDefEq (N t : ℕ) : ℕ := 64 * N * (t + 1)
def mulAddPowMul (N q t : ℕ) : ℕ := mulAddOneDefEq N t ^ 2 * (2 * kappa6 N q) - 1
def mulAddOne8 (N q t : ℕ) : ℕ := 48 * N * (mulAddPowMul N q t + 1) * (t + 1)
def mulMulAddAdd (N q d t : ℕ) : ℕ := (4 * mulAddPowMul N q t + 4) * (mulAddPowMul N q t + 1) * (mulAddOne8 N q t + 1) + 8 * kappa11 N
    q d t + 5
def field25 (N q d t : ℕ) : ℕ := d * ((mulAddPowMul N q t + 1) * N * (kappa9 N q t + kappa8 N q) + 1)
def mulKappa9Add (N q d t : ℕ) : ℕ := N * (kappa9 N q t + kappa8 N q) * mulMulAddAdd N q d t
def mulAddSubMulAdd (N q t : ℕ) : ℕ := (mulAddOne8 N q t - mulAddPowMul N q t) * kappa9 N q t
def kappa9MulMulAdd (N q t : ℕ) : ℕ := kappa9 N q t * N * mulAddOne8 N q t
def addMulMulAddDef (N q d t : ℕ) : ℕ := addMulAddPowMul (mulAddPowMul N q t) (mulKappa9Add N q d t)
def mulAddOneMulKappa11 (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * mulMulAddAdd N q d t * (2 * kappa11 N q d t * field25 N q d t + 2 * kappa11 N q d t) + mulMulAddAdd
      N q d t +
    2 * addMulMulAddDef N q d t * N)
def absZeroEq12 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * addMulMulAddDef N q d t
  | j + 2 => absZeroEq12 N q d t u (j + 1) + addMulMulAddDef N q d t +
      (d - 1) * (4 * (absZeroEq12 N q d t u (j + 1) + addMulMulAddDef N q d t) + 2 + mulAddOneMulKappa11 N q d t u)
def mulAbsZeroSub (N q d t u j : ℕ) : ℕ := 4 * (absZeroEq12 N q d t u (j - 1) + addMulMulAddDef N q d t) + 2 + mulAddOneMulKappa11 N q d t u
def absZeroEq13 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => mulMulAddAdd N q d t
  | j + 1 => mulAbsZeroSub N q d t u (j + 2)
def mulDefMulMul (N q _t : ℕ) : ℕ := q * N
def mulMulAddMul (N q t : ℕ) : ℕ := 8 * N * mulAddOne8 N q t * (t + 1)
def mulKappa11Mul (N q d t : ℕ) : ℕ :=
  4 * kappa11 N q d t * field25 N q d t + 4 * kappa11 N q d t + kappa9MulMulAdd N q t * mulDefMulMul N q t * (8 * d * N + 8) +
      4 * N + 4
def addMulAddAddMulAddAdd (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + mulAddPowMul N q t + mulAddOne8 N q t + kappa11 N q d t + mulMulAddAdd N q d t + field25 N q d t + kappa9MulMulAdd N q t +
    mulKappa9Add N q d t + addMulMulAddDef N q d t + mulAddOneMulKappa11 N q d t u + absZeroEq12 N q d t u (d + 1) + mulAbsZeroSub N q d t u (d + 1) +
    mulKappa11Mul N q d t + mulDefMulMul N q t + 10) ^ 8

def absInlEq12 (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : FinSubOneFinSub N q d → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * kappa11 N q d t + 1 / (2 * field25 N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * kappa11 N q d t + c ρ i + 1 / (2 * field25 N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * kappa11 N q d t - (kappa9 N q t * ∑ i, c ρ i + N * kappa8 N q) + 1 / (2 * field25 N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * kappa11 N q d t : ℝ), (2 * kappa11 N q d t + 1 / (2 * field25 N q d t)) * field25 N q d t + 2 * kappa11
        N q d t,
      mulKappa11Mul N q d t, (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, mulKappa11Mul N q d t, mulKappa11Mul N q d t] :
              Fin 8 → ℝ) k
  | _ => mulKappa11Mul N q d t

def absZeroEq24 (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * kappa11 N q d t * field25 N q d t + kappa11 N q d t + 1) * mulMulAddAdd N q d t
  | j + 1 => d * (mulMulAddAdd N q d t * ((2 * kappa11 N q d t + 1 / (2 * field25 N q d t)) * field25 N q d t + 2 * kappa11 N
      q d t) +
      addMulMulAddDef N q d t * N) + (1 + 1 / (4 * d)) * h' * absZeroEq12 N q d t u (j + 2)

theorem mulAdd_le_kappaMul {N : ℕ} (q t : ℕ) (hN : 1 ≤ N) : mulAddSubMulAdd N q t ≤ kappa9MulMulAdd N q t :=
  (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans <| (mul_comm _ _).trans_le <|
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hN)

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
