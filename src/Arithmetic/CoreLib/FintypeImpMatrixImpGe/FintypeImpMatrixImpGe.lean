module

public import Arithmetic.CoreLib.FinSystem.AppEqOneMapSupEq
public import Arithmetic.CoreLib.FinSystem.ClsEqEqEqMapSupEq
import Arithmetic.CoreLib.NSFn.SupEqGtAlong

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

structure FintypeImpMatrixImpGe (R : Type) [CommRing R] (T : Type) [Preorder T] where
  rk : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → T) → (ι → T) → Matrix κ ι R → ℝ≥0
  fintypeImpZero : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → T) (a : ι → T), rk b a 0 = 0
  fintypeImp2 : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (c : μ → T) (b : κ → T) (a : ι → T)
    (s : Matrix μ κ R) (t : Matrix κ ι R), (∀ m k, s m k ≠ 0 → b k ≤ c m) → (∀ k i, t k i ≠ 0 → a i ≤ b k) →
    rk c a (s * t) ≤ rk c b s ∧ rk c a (s * t) ≤ rk b a t
  fintypeImp : ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (b : κ → T) (b' : κ' → T)
    (a : ι → T) (a' : ι' → T) (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (w : Matrix κ ι' R),
    (∀ k i, t k i ≠ 0 → a i ≤ b k) → (∀ k i, t' k i ≠ 0 → a' i ≤ b' k) → (∀ k i, w k i ≠ 0 → a' i ≤ b k) →
    rk (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 0 t') = rk b a t + rk b' a' t' ∧
    rk b a t + rk b' a' t' ≤ rk (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t w 0 t')
private def FintypeImpMatrixImpGe.eqGtTop {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : FintypeImpMatrixImpGe R T) :
    NSFn.FintypeImpMatrixImpZero R T where
  N a t := r.rk (fun _ => ⊤) a t
  zero a := by rw [r.fintypeImpZero, NNReal.coe_zero]
  row a s t := (r.fintypeImp2 _ (fun _ => ⊤) a s t (fun _ _ _ => le_top) fun _ _ _ => le_top).2
  col b a s t h := (r.fintypeImp2 _ b a s t (fun _ _ _ => le_top) h).1
  diag a a' t t' := by
    have h := (r.fintypeImp (fun _ => ⊤) (fun _ => ⊤) a a' t t' 0 (fun _ _ _ => le_top) (fun _ _ _ => le_top)
      fun _ _ _ => le_top).1
    rw [Sum.elim_lam_const_lam_const] at h
    exact_mod_cast h.le
  fn103 a a' t t' w := by
    have h := (r.fintypeImp (fun _ => ⊤) (fun _ => ⊤) a a' t t' w (fun _ _ _ => le_top) (fun _ _ _ => le_top)
      fun _ _ _ => le_top).2
    rw [Sum.elim_lam_const_lam_const] at h
    exact_mod_cast h
theorem FintypeImpMatrixImpGe.fintype_and_fintype {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : FintypeImpMatrixImpGe R T) :
    ∃ (M : FinSystem.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
        FinSystem.dimOf (M := M) (⨆ i, LatticeSystem.Sub.along (fun k => t k i) (U (a i))) = r.rk (fun _ => ⊤) a t :=
  r.eqGtTop.fintype_and_fintype

end CoreLib
