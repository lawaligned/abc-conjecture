import Arithmetic.ExplicitBounds.NSFactPrimeLt.FinEqTrueImpZero
import Arithmetic.ExplicitBounds.NSAux.EqAddOneInlTheorem
import Arithmetic.ExplicitBounds.NSAux.TranslateAbsInrAddOne
import Arithmetic.ExplicitBounds.NSAux.GenPtVariableDefFbar

noncomputable section
namespace ExplicitBounds2.NSFactPrimeLt
open Arithmetic2 Arithmetic2.ConstantTuple
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
open CoreLib.JetTheory (Term)

private theorem mem_absAtom_foldrSup_iff {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ}
    [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : TruncJets p dep (ModP.Fbar p) N} (x₀ : Term (Constraint ι V)) (l : List (Term
        (Constraint ι V))) :
    q ∈ absAtomEqGtAbsEq p dep N y (Term.foldrSupDef x₀ l) ↔ q ∈ absAtomEqGtAbsEq p dep N y x₀ ∧ ∀ w ∈ l, q ∈ absAtomEqGtAbsEq p dep N y w := by
  induction l with
  | nil => exact ⟨fun h => ⟨h, fun _ hw => absurd hw List.not_mem_nil⟩, fun h => h.1⟩
  | cons a l ih =>
    show q ∈ absAtomEqGtAbsEq p dep N y a ⊓ absAtomEqGtAbsEq p dep N y (Term.foldrSupDef x₀ l) ↔ _
    rw [Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

variable [Pred13]

private theorem absAtom_absInr_foldrSup_le {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
    {n s k p : ℕ} [Fact p.Prime] {N : ℝ}
    {y : NSAux11.PointBounds ι s (NSAux11.cardFin ι n s k) → NSAux11.Struct16 ι κ φ s → ℤ}
    (i : Fin s) :
    absAtomEqGtAbsEq p (NSAux11.absInrInl ι κ φ n s) N y (NSAux11.foldrSupAtomInrEqGt κ n i) ≤
        absAtomEqGtAbsEq p (NSAux11.absInrInl ι κ φ n s) N y (foldrSupAtomInrEqGt κ n i) := by
  intro q hq
  unfold NSAux11.foldrSupAtomInrEqGt at hq
  unfold foldrSupAtomInrEqGt
  rw [mem_absAtom_foldrSup_iff] at hq ⊢
  refine ⟨hq.1, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact hq.2 _ (List.mem_map.2 ⟨castLESucc_le_succSection g, by simp, rfl⟩)

theorem fintypeDecidable52 : FintypeDecidableImpFintypeCardLe3 := by
  intro h ι κ φ _ _ _ n s k c1 c2 x2 falseTrueDef addMul2 x3 z ρ u p _ N
      y' hρ hy i B A x4 h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := NSAux11.fintypeDecidable52 h ι κ φ n s k c1 c2 x2 falseTrueDef addMul2 x3
      z ρ u p N
      y' hρ hy i B A x4 h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (absAtom_absInr_foldrSup_le i) _ hA⟩

theorem fintypeDecidable48 : FintypeDecidableImpFintypeCardLe2 := by
  intro h ι κ φ _ _ _ n s k c1 c2 x2 falseTrueDef addMul2 x3 z ρ u p _ N
      y' hu hy i f gg E A x4 h₀ h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := NSAux11.fintypeDecidable48 h ι κ φ n s k c1 c2 x2 falseTrueDef addMul2 x3 z ρ u
      p N y'
      hu hy i f gg E A x4 h₀ h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (absAtom_absInr_foldrSup_le i) _ hA⟩

theorem fintypeDecidable44 : FintypeDecidableImpFintypeCardLe := by
  intro h ι κ φ _ _ _ n s k c1 c2 x2 falseTrueDef addMul2 x3 z ρ u p _ N
      y' hy i C A x5 x4 h₀ h₁ h₂ h₃
  obtain ⟨S, hS, hm, hA⟩ :=
      NSAux11.fintypeDecidable44 h ι κ φ n s k c1 c2 x2 falseTrueDef addMul2 x3 z ρ u p N
          y' hy i C A x5 x4
      h₀ h₁ h₂ h₃
  exact ⟨S, hS, hm, absAtom_absInr_foldrSup_le i hA⟩

end ExplicitBounds2.NSFactPrimeLt
