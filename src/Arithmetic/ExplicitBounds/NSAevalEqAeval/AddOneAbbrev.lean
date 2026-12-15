import Arithmetic.CoreLib.ModP.Fbar
import Arithmetic.CoreLib.JetTheory.LogRadicalMulEq
import Arithmetic.CoreLib.JetTheory.InclOfDepMemWtEq
import Arithmetic.NSFactPrimeField.FinPowAddOneNamespace
import Arithmetic.Criterion
import Arithmetic.CoreLib.JetTheory.FinrankSubFinrank
import Arithmetic.CoreLib.JetTheory.NumAtoms
import Arithmetic.CoreLib.JetTheory.NeZeroAndIsHomogeneousOfExistsFact

section

noncomputable section

namespace ExplicitBounds2.NSAevalEqAeval

open CoreLib.JetTheory.Jet MvPolynomial

abbrev addOneAbbrev (r m : ℕ) : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r → ℕ := fun _ => m + 1

abbrev addOneSection (d r m : ℕ) : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r × Fin d → ℕ := fun _ => m + 1

section Sec9

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def relPt : WittPt p (Fin 7) (Alg K (addOneAbbrev r m)) :=
  fun j => aeval (genPt p (addOneAbbrev r m) K) (Arithmetic2.NSFactPrimeField.rel r j)

def aevalEqGtGenPtRel : WittPt p (Fin 7 × Fin d) (Alg K (addOneSection d r m)) :=
  fun x => aeval (fun y => genPt p (addOneSection d r m) K (y, x.2)) (Arithmetic2.NSFactPrimeField.rel r x.1)

def relSpanAddOne (k : ℕ) : Submodule K (Alg K (addOneAbbrev r m)) :=
  Arithmetic2.relSpan p K (m + 1) k (relPt p K r m)

def relSpanAddOneAevalEqDef (k : ℕ) : Submodule K (Alg K (addOneSection d r m)) :=
  Arithmetic2.relSpan p K (m + 1) k (aevalEqGtGenPtRel p K d r m)

def eqGtGenPt (i : Fin d) : Alg K (addOneAbbrev r m) →ₐ[K] Alg K (addOneSection d r m) :=
  ev (p := p) K (addOneAbbrev r m) (fun y => genPt p (addOneSection d r m) K (y, i))

def genPtPowMul : WittPt p (Fin 2) (Alg K (addOneAbbrev r m)) :=
  ![genPt p (addOneAbbrev r m) K Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev ^ r * genPt p (addOneAbbrev r m) K
      Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev,
    genPt p (addOneAbbrev r m) K Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev ^ r * genPt p (addOneAbbrev r m) K
            Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow]

def inclOfSectionVariable (y : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) : Alg K (addOneAbbrev r m) := inclOf p (addOneAbbrev r m) K (X y)

end Sec9

section Sec128

variable (K : Type) [Field K] (d r : ℕ)

def aevalSubDef (h : MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r × Fin d)
    K :=
  aeval ![X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a, i), X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i) - X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a, i)] h

def renamingGroupAddOne (κ : ℕ) (i : Fin d) : ℕ := Arithmetic2.NSFactPrimeField.RenamingGroup d κ ((i : ℕ) + 1)

def powMulPowRenamingGroupMul (κ δ : ℕ) (i : Fin d) : MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r × Fin d) K :=
  X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i) ^ δ * X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.m, i) ^ renamingGroupAddOne d κ i *
    (∏ i' ∈ Finset.univ.erase i, X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i')) ^ renamingGroupAddOne d κ i

def prodFin (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) : MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), aevalSubDef K d r h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), powMulPowRenamingGroupMul K d r κ δ i

def renameEqGtMapCastRingHom (j : Fin 7) (i : Fin d) : MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r × Fin d) K :=
  rename (fun y => (y, i)) (map (Int.castRingHom K) (Arithmetic2.NSFactPrimeField.rel r j))

end Sec128

def mulAddMulSub (r s l m : ℕ) : ℕ := Arithmetic2.NSFactPrimeField.mulAddOne4 m * ((r - 1) * l - s * r)

def mulPowMulMulAddMul (r s l m : ℕ) : ℕ := 3 * (6 * r ^ 4) * (2 * Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s))

def addSumMem (d κ δ : ℕ) (i : Fin d) : ℕ :=
  δ + ∑ i' ∈ Finset.univ.erase i, renamingGroupAddOne d κ i'

def renamingGroupSectionDef (d κ : ℕ) (i : Fin d) : ℕ := renamingGroupAddOne d κ i

section Sec10

def powerOfZeroMul (r : ℕ) : MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) ℤ :=
  Arithmetic2.NSFactPrimeField.powerOf r 0 * (Arithmetic2.NSFactPrimeField.powerOf r 2 * X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.q 1) + X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev ^ r * Arithmetic2.NSFactPrimeField.powerOf r
      1 * X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.q 2))

def powerOfOneMul (r : ℕ) : MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) ℤ :=
  Arithmetic2.NSFactPrimeField.powerOf r 1 * (Arithmetic2.NSFactPrimeField.powerOf r 2 * X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.q 0) - X Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev ^ r * Arithmetic2.NSFactPrimeField.powerOf
      r 0 * X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.q 2))

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def eqGtEqGenPtAdd : Alg K (addOneAbbrev r m) →ₐ[K] Alg K (addOneAbbrev r m) :=
  ev (p := p) K (addOneAbbrev r m) fun y =>
    if y = Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev then
      genPt p (addOneAbbrev r m) K Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev + aeval (genPt p (addOneAbbrev r m) K)
              (powerOfZeroMul r)
    else if y = Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow then
      genPt p (addOneAbbrev r m) K Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow + aeval (genPt p (addOneAbbrev r m) K)
              (powerOfOneMul r)
    else genPt p (addOneAbbrev r m) K y

def eqGtEqGenPtSub : Alg K (addOneAbbrev r m) →ₐ[K] Alg K (addOneAbbrev r m) :=
  ev (p := p) K (addOneAbbrev r m) fun y =>
    if y = Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev then
      genPt p (addOneAbbrev r m) K Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev - aeval (genPt p (addOneAbbrev r m) K)
              (powerOfZeroMul r)
    else if y = Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow then
      genPt p (addOneAbbrev r m) K Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow - aeval (genPt p (addOneAbbrev r m) K)
              (powerOfOneMul r)
    else genPt p (addOneAbbrev r m) K y

end Sec10

def zeroSucc_posDefOneLeMon {r m : ℕ} (y : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) : VarT (addOneAbbrev r m) := ⟨(y, 0), Nat.succ_pos
    m⟩

def OneLeWdeg (p r s l m : ℕ) (a : Mon (addOneAbbrev r m)) : Prop :=
  1 ≤ wdeg p (indWt {Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow}) a ∨
    ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ CoreLib.JetTheory.NSCoprime.ex r j →
      (CoreLib.JetTheory.NSCoprime.ex r j - 1) * (Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l - (2 * s + 1))) * p ^ m ≤
        a (zeroSucc_posDefOneLeMon (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.u v j))

def mulMulAddMulAddMul (r s l m : ℕ) (τ : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r → ℝ) : ℝ :=
  τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev * ((Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s) : ℕ) : ℝ) + τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow *
      ((Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s) : ℕ) : ℝ) +
    τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev * ((Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + 2 * s * r) : ℕ) : ℝ) + τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev *
        ((Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + 2 * s * r) : ℕ) : ℝ)

def absMemSpan (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (τ : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r → ℝ) :
    Set (Alg (CoreLib.ModP.Fbar p) (addOneAbbrev r m)) :=
  {Q | Q ∈ (Submodule.span (CoreLib.ModP.Fbar p)
        {inclOfSectionVariable p _ r m Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.fn235 ^ (Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l - (2 * s + 1)))} ⊔
        relSpanAddOne p (CoreLib.ModP.Fbar p) r m k) *
      wtLE p (addOneAbbrev r m) _ 1 (mulPowMulMulAddMul r s l m) ∧
    Q ∈ wtLE p (addOneAbbrev r m) _ 1 (mulPowMulMulAddMul r s l m) ∧
    Q ∈ wtLE p (addOneAbbrev r m) _ τ (mulMulAddMulAddMul r s l m τ)}

end ExplicitBounds2.NSAevalEqAeval
