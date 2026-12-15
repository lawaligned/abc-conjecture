module

public import Arithmetic.CoreLib.VarPath.FinsetImpPos

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option warn.classDefReducibility false
noncomputable section
namespace CoreLib.ModP

abbrev Omega := Sample CoordIdx
abbrev Ren := RenamingGroup CoordIdx
def eqGt12 : Measure Omega :=
  Measure.infinitePi fun m => (PMF.uniformOfFintype (Fin (Alphabet.size m))).toMeasure
instance : IsProbabilityMeasure eqGt12 := by unfold eqGt12; infer_instance
def prOf (A : Omega → Prop) : ℝ := eqGt12.real {ω | A ω}
open Classical in
def prOfImpFinSize (I : Finset CoordIdx) (A : Omega → Prop) : ℝ :=
  ImpAbbrevAbbrevAux.prOf fun x : (n : I) → Fin (Alphabet.size (n : CoordIdx)) => A (extend2 I x)

section Defs
variable {Γ Δ Θ : Type}
def Loc (Z : Omega → Γ) : Prop := ∃ I : Finset CoordIdx, DependsOn Z (I : Set CoordIdx)
abbrev paired (Z : Omega → Γ) (Z' : Omega → Δ) : Omega → Γ × Δ := fun ω => (Z ω, Z' ω)
abbrev permute (g : Ren) (Z : Omega → Γ) : Omega → Γ := Z ∘ g.1.symm
def coordsOn (I : Finset CoordIdx) : Omega → ((n : I) → Fin (Alphabet.size (n : CoordIdx))) := fun ω n => ω n
def IsUniform [Fintype Γ] (E : Omega → Γ) : Prop := Loc E ∧ ∀ c, prOf (fun ω => E ω = c) = 1 / Fintype.card Γ
def Indep (Z : Omega → Γ) (Z' : Omega → Δ) : Prop :=
  Loc Z ∧ Loc Z' ∧ ∀ c z, prOf (fun ω => Z ω = c ∧ Z' ω = z) = prOf (fun ω => Z ω = c) * prOf (fun ω => Z' ω = z)
def LocAndPrOf {σ : Type} [Fintype σ] {Γ : σ → Type} (Z : ∀ α, Omega → Γ α) : Prop :=
  (∀ α, Loc (Z α)) ∧ ∀ c : ∀ α, Γ α, prOf (fun ω => ∀ α, Z α ω = c α) = ∏ α, prOf (fun ω => Z α ω = c α)
def LocAndLoc (Z : Omega → Γ) (Z' : Omega → Δ) (E : Omega → Θ) : Prop :=
  Loc Z ∧ Loc Z' ∧ Loc E ∧ ∀ c z e, prOf (fun ω => Z ω = c ∧ Z' ω = z ∧ E ω = e) * prOf (fun ω => E ω = e) =
    prOf (fun ω => Z ω = c ∧ E ω = e) * prOf (fun ω => Z' ω = z ∧ E ω = e)
def EqGt (Z Z' : Omega → Γ) : Prop := ∀ c, prOf (fun ω => Z ω = c) = prOf (fun ω => Z' ω = c)
def FactorsThru (Z' : Omega → Δ) (Z : Omega → Γ) : Prop := ∀ ω ω', Z ω = Z ω' → Z' ω = Z' ω'
def H (Z : Omega → Γ) : ℝ := ∑ᶠ c, Real.negMulLog (prOf fun ω => Z ω = c)
def CardDivEq [Fintype Γ] [Fintype Δ] (f : Γ → Δ) : Prop :=
  ∀ c, Nat.card {a // f a = c} * Fintype.card Δ = Fintype.card Γ
end Defs

def oneDefEqOne (τ : ℕ → Equiv.Perm ℕ) (n : CoordIdx) : CoordIdx := (n.1, τ n.1 n.2)
def eqOneSymm (τ : ℕ → Equiv.Perm ℕ) : Equiv.Perm Omega where
  toFun ω n := ω (n.1, (τ n.1).symm n.2)
  invFun ω n := ω (n.1, τ n.1 n.2)
  left_inv ω := funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) ((τ n.1).symm_apply_apply n.2)
  right_inv ω := funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) ((τ n.1).apply_symm_apply n.2)
def ExistsImpPerm (g : Ren) (I I' : Finset CoordIdx) : Prop :=
  ∃ τ : ℕ → Equiv.Perm ℕ, g.1 = eqOneSymm τ ∧ (∀ n, oneDefEqOne τ (oneDefEqOne τ n) = n) ∧ I.image (oneDefEqOne τ) = I' ∧
    ∀ n, n ∉ I → n ∉ I' → oneDefEqOne τ n = n

structure Struct4 where
  g : Ren
  I : Finset CoordIdx
namespace Struct4
def aux45 (B : Struct4) : VarT CoordIdx := VarT.move B.g.1 (ofCoords B.I)
def moveOneOffPart (B : Struct4) : VarT CoordIdx := VarT.move B.g.1 (offPart B.I)
def Is {Γ : Type} (B : Struct4) (Z : Omega → Γ) : Prop := Setoid.ker Z = B.aux45
def LeKerDef {Γ : Type} (B : Struct4) (Z : Omega → Γ) : Prop := B.aux45 ≤ Setoid.ker Z
def LocAndLe {Γ : Type} (B : Struct4) (Z : Omega → Γ) : Prop := Loc Z ∧ B.moveOneOffPart ≤ Setoid.ker Z
def move (g : Ren) (B : Struct4) : Struct4 := ⟨g * B.g, B.I⟩
def oneEq (I : Finset CoordIdx) : Struct4 := ⟨1, I⟩
def Struct42 (B B₁ B₂ : Struct4) : Prop :=
  ∃ (g : Ren) (I₁ I₂ : Finset CoordIdx), Disjoint I₁ I₂ ∧ B₁.aux45 = (Struct4.mk g I₁).aux45 ∧ B₁.moveOneOffPart = (Struct4.mk g I₁).moveOneOffPart ∧
    B₂.aux45 = (Struct4.mk g I₂).aux45 ∧ B₂.moveOneOffPart = (Struct4.mk g I₂).moveOneOffPart ∧
    B.aux45 = (Struct4.mk g (I₁ ∪ I₂)).aux45 ∧ B.moveOneOffPart = (Struct4.mk g (I₁ ∪ I₂)).moveOneOffPart
end Struct4

def coordIdx (q l : ℕ) : CoordIdx := (q - 2, l)
def coordOf (q l : ℕ) : Omega → ZMod q := fun ω => ((ω (coordIdx q l) : ℕ) : ZMod q)

end CoreLib.ModP
