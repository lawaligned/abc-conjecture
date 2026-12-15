module

public import Arithmetic.CoreLib.ProjLine.GenEqGenOne2
public import Arithmetic.CoreLib.RFiltration.StepLeStepAdd

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity LatticeSystem LatticeSystem.Sub
namespace ProjLine.NSEqGenAdd

section Lattice
variable {L : Type*} [ValLattice L]

theorem pred_and_pred5 {n n' z z' : RFiltration L} (hn : RFiltration.Opposite n n') (hz : RFiltration.Opposite z z') (k : RFiltration.Pred64 n n' z)
    (k' : RFiltration.Pred64 n n' z') : RFiltration.Pred64 z z' n ∧ RFiltration.Pred64 z z' n' := by
  have h₁ := (hn.eq_pred_iff z).1 k
  have h₂ := (hn.eq_pred_iff z').1 k'
  have h₃ := hz.inner__inner__le n
  have h₄ := hz.inner__inner__le n'
  rw [hz.eq_pred_iff, hz.eq_pred_iff]
  rw [inner__eq_inner_ z n, inner__eq_inner_ z n'] at h₁
  rw [inner__eq_inner_ z' n, inner__eq_inner_ z' n'] at h₂
  constructor <;> linarith

theorem le_add13 {S A B : L} (h : S = A ⊔ B) : val S ≤ val A + val B := by
  rw [h]
  linarith [ModularVal.modular A B, ValLattice.zero_le28 (A ⊓ B)]
end Lattice

variable {K : Type} [Field K] {Λ : Struct34 K} {M : FinSystem.{0} K}

variable [Infinite K]

theorem le_add21 (x : Pred36 Λ M) {S A B : M.Sub Unit}
    (h : ∀ t, val (x.1 t ⊓ S) ≤ val (x.1 t ⊓ A) + val (x.1 t ⊓ B)) :
    val (x ⊓ Pred36.fn274 Λ S) ≤ val (x ⊓ Pred36.fn274 Λ A) + val (x ⊓ Pred36.fn274 Λ B) :=
  le_of_tendsto_of_tendsto' (Pred36.tendsto_eq_gt5 x (Pred36.fn274 Λ S))
    ((Pred36.tendsto_eq_gt5 x (Pred36.fn274 Λ A)).add (Pred36.tendsto_eq_gt5 x (Pred36.fn274 Λ B))) h

namespace EqGenAdd
variable {j : ℕ} {s : OnePoint K} {c : OppositePair M} {F F' : Pred36 Λ M →o M.Sub Unit} (hF : EqGenAdd j s c F)
include hF

theorem eq536 (x : Pred36 Λ M) {S A B : M.Sub Unit} (hA : A ≤ S) (hB : B ≤ S) (hAB : Disjoint A B)
    (mulPowMulAddOne : RFiltration.Pred37 c.z c.z' A) (h6 : RFiltration.Pred37 c.z c.z' B) (h : ∀ t, x.1 t ⊓ S = x.1 t ⊓ A ⊔ x.1 t ⊓ B) :
    F (x ⊓ Pred36.fn274 Λ S) = F (x ⊓ Pred36.fn274 Λ A) ⊔ F (x ⊓ Pred36.fn274 Λ B) :=
  ValLattice.eq392 F.mono hF.val (inf_le_inf_left x fun _ => hA) (inf_le_inf_left x fun _ => hB)
    (le_add21 x fun t => le_add13 (h t))
    (hAB.mono (hF.le194 mulPowMulAddOne inf_le_right) (hF.le194 h6 inf_le_right))

theorem pred43 {n n' : M.F} (hn : RFiltration.Opposite n n') (hz : RFiltration.Pred64 n n' c.z) (hz' : RFiltration.Pred64 n n' c.z')
    {x : Pred36 Λ M} (hx : ∀ t, RFiltration.Pred37 n n' (x.1 t)) : RFiltration.Pred37 n n' (F x) := by
  obtain ⟨k, k'⟩ := pred_and_pred5 hn c.opposite2 hz hz'
  refine (hn.pred_iff2 _).2 fun a ha => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  have split := hF.eq536 x le_top le_top (hn.isCompl5 ha).disjoint (k a) (k' (-a)) fun t => by
    rw [inf_top_eq]
    exact (hn.pred_iff2 _).1 (hx t) a ha
  rw [Pred36.top_sub_unit_eq, inf_top_eq] at split
  exact split.trans_le (sup_le_sup (le_inf (F.mono inf_le_left) (hF.le194 (k a) inf_le_right))
    (le_inf (F.mono inf_le_left) (hF.le194 (k' (-a)) inf_le_right)))

end EqGenAdd

end ProjLine.NSEqGenAdd
end CoreLib
