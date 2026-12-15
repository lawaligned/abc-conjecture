import Arithmetic.CriterionConclusion
import Arithmetic.Criterion
import Arithmetic.CoreLib.JetTheory.FinrankSubFinrank
import Arithmetic.CoreLib.JetTheory.NumAtoms
import Arithmetic.CoreLib.JetTheory.InclOfDepMemWtEq

section

noncomputable section
namespace ExplicitBounds2.NSAux11
open scoped NNReal BigOperators
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
open CoreLib.JetTheory (Term finrankSubFinrank)

section add4
def oneDivMul2 (k : ℕ) : ℝ := 1 / (12 * (k : ℝ) ^ 2)

def powAddDefEqZeroEq (k : ℕ) : ℝ := (k : ℝ) ^ 2 + k

def eqZeroOneDivMul (k s j : ℕ) : ℝ := if j = 0 then 0 else 1 / (4 * powAddDefEqZeroEq k) *
    (oneDivMul2 k / (k : ℝ) ^ 2) ^ (s - j)

def eqZeroOneMul (k s : ℕ) : ℝ := eqZeroOneDivMul k s 1 * oneDivMul2 k / (20 * (k : ℝ) ^ 2)

def oneAddMulSubMul (k s j : ℕ) : ℝ := (1 + 2 * ((s - j : ℕ) : ℝ)) * eqZeroOneMul k s

def eqZeroAddPowAdd (k s j : ℕ) : ℝ := eqZeroOneMul k s + powAddDefEqZeroEq k * ∑ i ∈ Finset.Ioc j s, eqZeroOneDivMul k s i

def eqZeroMulDef (k s j : ℕ) (N : ℝ) : ℕ := ⌊eqZeroOneDivMul k s j * N⌋₊

def mulEqZeroSub (k s j G : ℕ) : ℝ := G *
    (eqZeroOneDivMul k s j - 2 * eqZeroOneDivMul k s (j - 1) - 4 * eqZeroOneMul k s) - 4 * eqZeroOneMul k s

def def5 (k s j G : ℕ) : ℝ := max 0 (mulEqZeroSub k s j G)

def eqZeroMulAdd (k s j : ℕ) (γ' : ℝ) : ℝ := eqZeroOneDivMul k s j * γ' + oneAddMulSubMul k s j + eqZeroOneMul k s

def divEqZeroDef (k s : ℕ) : ℕ := ⌈(k : ℝ) / eqZeroOneMul k s⌉₊

def fn259 (d n k s : ℕ) : ℕ := Arithmetic2.ConstantTuple.mulSectionVariable d n (divEqZeroDef k s)

def powDivMul (k s j : ℕ) : ℝ :=
    ((k : ℝ) ^ 2 / (3 * oneDivMul2 k) + 2) ^ (j + 1) / (eqZeroOneDivMul k s 1 * oneDivMul2 k)

end add4
def cardFin (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := fn259 (Fintype.card ι) n k s

abbrev Struct16 (ι κ φ : Type) (s : ℕ) : Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit

noncomputable instance (priority := high) decidableEqStructInst (ι κ φ : Type) (s : ℕ) :
    DecidableEq (Struct16 ι κ φ s) := Classical.decEq _

abbrev PointBounds (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))

section Sec144
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
def absInrInl : Struct16 ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n

variable {ι κ φ s k}
variable (κ)
open Classical in
def filterEqGtAbsInr (i : Fin s) : Finset (Struct16 ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inr (.inr (.inl (j, _)))) => j ≤ i
    | _ => True

open Classical in
def filterEqGt2 : Finset (Struct16 ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inl _) => True
    | .inr (.inr (.inr (.inr _))) => True
    | _ => False

open Classical in
def foldrSupAtomInrEqGt (i : Fin s) : Term (Arithmetic2.Constraint (Struct16 ι κ φ s) (PointBounds ι s (cardFin ι n s k))) :=
  .foldrSupDef (.atom (.t (.inr (.inr (i, fun _ => 0))) (filterEqGtAbsInr κ i) (2 * eqZeroOneMul k s)))
    ((Finset.univ : Finset (ι → Fin (cardFin ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, g))) (filterEqGtAbsInr κ i) (2 * eqZeroOneMul k s)))

def atomInlFilterEq : Term (Arithmetic2.Constraint (Struct16 ι κ φ s) (PointBounds ι s (cardFin ι n s k))) :=
    .atom (.t (.inl ()) (filterEqGt2 κ) (eqZeroOneMul k s))

end Sec144
section absExistsStruct
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
open Classical in
def absEqZero (n : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    PointBounds ι s (cardFin ι n s k) → Struct16 ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => eval z (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => (g m : ℤ)
    | .inr (.inl c) => eval (fun m => (g m : ℤ)) (ρ c)
    | .inr (.inr (.inl (j, f))) => eval (fun m => (g m : ℤ)) (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then (g m : ℤ) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def inlOneDefFactPrime (n : ℕ) (v : VarT (fun _ : ι => n)) : VarT (absInrInl ι κ φ n s) :=
    ⟨(.inl v.1.1, v.1.2), v.2⟩

def renameInlOneEq (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Alg (ModP.Fbar p) (fun _ : ι => n) →ₐ[ModP.Fbar p] Alg (ModP.Fbar p)
    (absInrInl ι κ φ n s) :=
  rename (inlOneDefFactPrime (κ := κ) (φ := φ) (s := s) n)

end absExistsStruct
end ExplicitBounds2.NSAux11
