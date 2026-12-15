import Arithmetic.CoreLib.JetTheory.AddFintypeLamStruct
import Arithmetic.CoreLib.JetTheory.SumMemUpperEndPowSub
import Arithmetic.CoreLib.ModP.ToInt
import Arithmetic.CoreLib.NSAbsFinEq.AddFintypeSumMemPow

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2
open CoreLib CoreLib.NSAbsFinEq CoreLib.NSAbsFinEq.NSEq21

structure LogLeAnd (n b C : ℕ) (c₀ J t : ℝ) : Prop where
  log_le : Real.log J ≤ t
  le12 : 20 ≤ J
  le16 : 20 ≤ b
  leAndMul : (C : ℝ) ≤ t ∧ 11 * (n : ℝ) + 20 ≤ t ∧ c₀ ≤ t ^ 2
  powLe2 : t ^ C ≤ J
  powMulAddLe : t ^ (10 * (b + 30)) ≤ J

structure ScaleStructLogLe {A : GlobalSystem} (d : DegreeFn A) (n : ℕ) where
  field56 : ℕ
  field55 : ℕ
  field105 : ℝ
  scale : ℝ
  structField : d.Struct65 field105
  field167 : LogLeAnd n field56 field55 field105 scale (Real.log scale)
  eq32 : ∀ P : Nat.Primes, Struct71 (p := P) (A.res P) n
  field128 : ∀ P : Nat.Primes, Struct71 (p := P) (A.res P) n
  leMemField : LeMemZeroLt d field56 field55 scale
    (field24 (1 / 2) (invPow scale) (Real.log scale ^ field56)) eq32
  field38 : ∀ P : Nat.Primes, scale ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * scale ^ 10 →
    JetTheory.NSAddFintypeLam.AddFintypeLamStruct (invPow scale)
      (field24 (1 / 2) (invPow scale) (Real.log scale ^ field56))
      (fn289 field56 scale) (field128 P) (eq32 P)

namespace ScaleStructLogLe
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ}

def logScaleDef (W : ScaleStructLogLe d n) : ℝ := Real.log W.scale

def fieldOneDiv (W : ScaleStructLogLe d n) : Finset ℝ :=
  field24 (1 / 2) (invPow W.scale) (Real.log W.scale ^ W.field56)

end ScaleStructLogLe

def powDefPrincipalAbs : ℝ := 10 ^ 30

def principalAbsLe {A : GlobalSystem} (d : DegreeFn A) (n : ℕ) : Filter (ScaleStructLogLe d n) :=
  Filter.principal {W | powDefPrincipalAbs ≤ W.logScaleDef}

class Abs_leAbsLe (Q x : ℝ) (w : outParam ℤ) : Prop where
  abs_le : |x| ≤ Q ^ w

def iccPowMul (J : ℝ) : Finset Nat.Primes :=
  ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).subtype Nat.Prime

namespace ScaleStructLogLe
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (W : ScaleStructLogLe d n)

def field43 : ℕ := ⌊W.logScaleDef ^ (W.field56 + 5)⌋₊

def field37 : ℝ := 3 / √W.logScaleDef

def field36 : ℝ :=
  2 * W.logScaleDef ^ 2 * (W.logScaleDef ^ (W.field56 + W.field55) +
    2 * W.field105 * W.logScaleDef ^ (2 * W.field56 + 10))

def field26 : ℝ := 2 * W.logScaleDef ^ 2 * (3 + 2 * W.logScaleDef ^ (W.field56 - 5))

def field21 : ℝ := √(2 * n) * invPow W.scale * (fn289 W.field56 W.scale : ℝ)

def field22 (k : ℕ) (s : ℝ) : ℝ := invPow W.scale * (n * pow2 W.scale W.fieldOneDiv) +
  2 * n * k * (2 + 2 * n + n * s) * (W.fieldOneDiv.card + 1) ^ 2 *
    (fn289 W.field56 W.scale : ℝ) ^ 2 / ⌈W.scale ^ 10⌉₊

end ScaleStructLogLe

end ExplicitBounds2
