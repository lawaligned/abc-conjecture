module

public import Arithmetic.CoreLib.ISupAlongEq
import Arithmetic.CoreLib.Networks.PredPullbackBotMap

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks

inductive AbsSumFintype {M : FinSystem.{0} ℚ} (B : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | sum {ι κ : Type} [Fintype ι] [Fintype κ] (v : Matrix ι κ ℚ) (U : κ → M.Sub Unit) :
      (∀ k, U k ∈ B ∨ U k = ⊤) → AbsSumFintype B ι (⨆ k, LatticeSystem.Sub.along (fun i => v i k) (U k))
  | ker {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (v : Matrix κ ι ℚ) (U : ι → M.Sub Unit) :
      (∀ i, U i ∈ B ∨ U i = ⊤) →
      AbsSumFintype B ι ((⨆ i, LatticeSystem.Sub.along (Pi.single i 1) (U i)) ⊓ LatticeSystem.Sub.pullback v ⊥)

section
variable {M : FinSystem.{0} ℚ} {B : Set (M.Sub Unit)} {J ρ : Type} [Fintype J] [Fintype ρ] {U : J → M.Sub Unit}

private theorem piProd_map_eq_iSup_along_eq_gt (t : Matrix ρ (Unit × J) ℚ) (U : J → M.Sub Unit) :
    (LatticeSystem.Sub.piProd U).map t = (⨆ j, LatticeSystem.Sub.along (fun i => t i ((), j)) (U j) : M.Sub ρ) :=
  (FinSystem.iSup_along_eq_gt_eq_piProd (fun i j => t i ((), j)) U).symm

private theorem absSum_piProd_map (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    AbsSumFintype B ρ ((LatticeSystem.Sub.piProd U).map t) :=
  piProd_map_eq_iSup_along_eq_gt t U ▸ AbsSumFintype.sum (fun i j => t i ((), j)) U hU

private theorem absSum_unit_piProd_pullback (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    AbsSumFintype B (Unit × J) (LatticeSystem.Sub.piProd U ⊓ LatticeSystem.Sub.pullback t ⊥) := by
  classical
  have sum : (⨆ i : Unit × J, LatticeSystem.Sub.along (Pi.single i 1) (U i.2) : M.Sub (Unit × J)) = LatticeSystem.Sub.piProd U := by
    rw [← LatticeSystem.Sub.map_one_matrix_eq (LatticeSystem.Sub.piProd U), piProd_map_eq_iSup_along_eq_gt, iSup_prod, iSup_unique]
    refine iSup_congr fun j => congrArg (LatticeSystem.Sub.along · (U j)) (funext fun i => ?_)
    rw [Matrix.one_apply, Pi.single_apply]
  exact sum ▸ AbsSumFintype.ker t (fun i => U i.2) fun i => hU i.2

private theorem pred67 {ι κ : Type} [Fintype ι] [Fintype κ] {T : M.Sub κ}
    (h : ∀ {ρ : Type} [Fintype ρ] (S : M.Sub ρ), AbsSumFintype B ρ S → NSPred5.Pred60 T S) {S : M.Sub ι} (hS : LatticeSystem.Struct70 B ι S) :
    NSPred5.Pred60 T S := by
  obtain ⟨n, m, U, k, p, hU, rfl⟩ := hS.eq_eq6
  exact NSPred5.pred_pullback_bot_map (fun t => h _ (absSum_piProd_map hU t)) (fun t => h _ (absSum_unit_piProd_pullback hU t)) k p

end

theorem dimOf_eq_dimOf_mul_dimOf {M : FinSystem.{0} ℚ} (B B' : Set (M.Sub Unit))
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), AbsSumFintype B ι S → AbsSumFintype B' κ T →
      FinSystem.dimOf (M := M) (S.fn169 T) = FinSystem.dimOf S * FinSystem.dimOf T)
    {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ) (hS : LatticeSystem.Struct70 B ι S)
    (hT : LatticeSystem.Struct70 B' κ T) : FinSystem.dimOf (M := M) (S.fn169 T) = FinSystem.dimOf S * FinSystem.dimOf T := by
  have left : ∀ {ρ : Type} [Fintype ρ] (T : M.Sub ρ), AbsSumFintype B' ρ T → NSPred5.Pred60 S T := fun T hT => by
    have : NSPred5.Pred60 T S := pred67 (fun A hA => h A T hA hT) hS
    rw [NSPred5.Pred60, NSPred5.dimOf_eq_dimOf_eq2, this, mul_comm]
  rw [NSPred5.dimOf_eq_dimOf_eq2, pred67 left hT, mul_comm]

end CoreLib.Networks
