import Arithmetic.ExplicitBounds.SubspaceTheorem.AbsInlEqGtSub
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
def mulAddOne7 (N t : ℕ) : ℕ := 8 * N * (t + 1) + 1
def mulLogMulAddDef (N q : ℕ) : ℕ := 2 * (Nat.log 2 (q * N) + 4)
def mulAddPowMul2 (N q t : ℕ) : ℕ := mulAddOne7 N t ^ 2 * mulLogMulAddDef N q - 1
def mulAddPowMulMulLogSub (N q t : ℕ) : ℕ := mulAddOne7 N t ^ 2 * mulLogMulAddDef N q - mulAddOne7 N t * mulLogMulAddDef N q - 1
def mulMulAddMulAddOne (N q t : ℕ) : ℕ := 3 * mulAddOne7 N t * mulLogMulAddDef N q + 1
def mulPowMul3 (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (mulAddPowMulMulLogSub N q t + mulMulAddMulAddOne N q t) + 1
def mulAddMulMulPowAdd (N q d t : ℕ) : ℕ := 4 * mulAddPowMul2 N q t + 8 * mulPowMul3 N q d t + 5
def mulAddPowAddOne (N q d t : ℕ) : ℕ := d * (N * (mulAddPowMulMulLogSub N q t + mulMulAddMulAddOne N q t) ^ 2 + 1)
def mulAddMulMul (N q d t : ℕ) : ℕ := N * (mulAddPowMulMulLogSub N q t + mulMulAddMulAddOne N q t) * mulAddMulMulPowAdd N q d t
def mulAddOne12 (N q t : ℕ) : ℕ := 16 * N * mulAddPowMul2 N q t * (t + 1)
def mulAddSubMul (N q t : ℕ) : ℕ := (mulAddOne12 N q t - mulAddPowMul2 N q t) * mulAddPowMulMulLogSub N q t
def mulPowAddOneMul (N q d t : ℕ) : ℕ := (2 * mulAddMulMul N q d t) ^ 4 ^ mulAddPowMul2 N q t + (mulAddPowMul2 N q t + 1) * mulAddMulMul N q d t
def mulAddOne9 (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * mulAddMulMulPowAdd N q d t * (2 * mulPowMul3 N q d t * mulAddPowAddOne N q d t + 2 * mulPowMul3 N q d t) + mulAddMulMulPowAdd N q d t +
    2 * mulPowAddOneMul N q d t * N)
def absZeroEq16 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * mulPowAddOneMul N q d t
  | j + 2 => absZeroEq16 N q d t u (j + 1) + mulPowAddOneMul N q d t +
      (d - 1) * (4 * (absZeroEq16 N q d t u (j + 1) + mulPowAddOneMul N q d t) + 2 + mulAddOne9 N q d t u)
def mulAbsZeroSubOneAdd (N q d t u j : ℕ) : ℕ := 4 * (absZeroEq16 N q d t u (j - 1) + mulPowAddOneMul N q d t) + 2 + mulAddOne9 N q d t u
def absZeroEq20 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => mulAddMulMulPowAdd N q d t
  | j + 1 => mulAbsZeroSubOneAdd N q d t u (j + 2)
def mulMulPowMul (N q d t : ℕ) : ℕ :=
  4 * mulPowMul3 N q d t * mulAddPowAddOne N q d t + mulAddSubMul N q t * q * N + 4 * mulPowMul3 N q d t + 4 * N + 4
def addMulAddAddMulPowAdd (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + mulAddPowMul2 N q t + mulAddOne12 N q t + mulPowMul3 N q d t + mulAddMulMulPowAdd N q d t + mulAddPowAddOne N q d t + mulAddSubMul N q t + mulAddMulMul
      N q d t +
    mulPowAddOneMul N q d t + mulAddOne9 N q d t u + absZeroEq16 N q d t u (d + 1) + mulAbsZeroSubOneAdd N q d t u (d +
        1) + mulMulPowMul N q d t + 10) ^ 8

def absInlEq11 (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : FinSubOneFinSub N q d → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * mulPowMul3 N q d t + 1 / (2 * mulAddPowAddOne N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * mulPowMul3 N q d t + c ρ i + 1 / (2 * mulAddPowAddOne N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * mulPowMul3 N q d t - (mulAddPowMulMulLogSub N q t * ∑ i, c ρ i + N * mulMulAddMulAddOne N q t) + 1 / (2 * mulAddPowAddOne N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * mulPowMul3 N q d t : ℝ), (2 * mulPowMul3 N q d t + 1 / (2 * mulAddPowAddOne N q d t)) * mulAddPowAddOne N q d t + 2 * mulPowMul3 N q d
        t, mulMulPowMul N q d t,
      (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, mulMulPowMul N q d t, mulMulPowMul N q d t] : Fin 8 → ℝ) k
  | _ => mulMulPowMul N q d t

def absZeroEq25 (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * mulPowMul3 N q d t * mulAddPowAddOne N q d t + mulPowMul3 N q d t + 1) * mulAddMulMulPowAdd N q d t
  | j + 1 => d * (mulAddMulMulPowAdd N q d t * ((2 * mulPowMul3 N q d t + 1 / (2 * mulAddPowAddOne N q d t)) * mulAddPowAddOne N q d t + 2 * mulPowMul3 N q
      d t) +
      mulPowAddOneMul N q d t * N) + (1 + 1 / (4 * d)) * h' * absZeroEq16 N q d t u (j + 2)

end ExplicitBounds2.SubspaceTheorem2
