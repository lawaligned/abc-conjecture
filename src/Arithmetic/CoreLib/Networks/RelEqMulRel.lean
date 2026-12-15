module

public import Arithmetic.CoreLib.Networks.AbsFintypeImp
import Arithmetic.CoreLib.NSAbsZeroEq.TendstoEqGtOplus

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal CoreLib.NSAbsZeroEq2
noncomputable section
namespace CoreLib.Networks.NSRelEqRel
open LatticeSystem LatticeSystem.Sub NSAbsZeroEq2 ZeroImpSubUnitImp
variable {C R : Type} [Preorder C] [Preorder R] {r r' : FintypeImpMatrix C R} {ρ : ZeroImpSubUnitImp r} {ρ' : ZeroImpSubUnitImp r'}
  {ι arg48 : Type} [Fintype ι] [Fintype arg48] {b₀ : arg48 → R}

private def absPredOne (ρ : ZeroImpSubUnitImp r) (ρ' : ZeroImpSubUnitImp r') (b₀ : arg48 → R) (ι : Type) [Fintype ι] :
    Set (ρ.Sub ι × ρ'.Sub ι) := {p | Pred14 ρ ρ' b₀ p.1 p.2}

private theorem mem_closure {α α' β β' γ γ' : Type} [TopologicalSpace α] [TopologicalSpace α'] [TopologicalSpace β]
    [TopologicalSpace β'] [TopologicalSpace γ] [TopologicalSpace γ'] {s : Set (α × α')} {t : Set (β × β')}
    {u : Set (γ × γ')} (f : α → β → γ) (f' : α' → β' → γ') (hf : Continuous fun p : α × β => f p.1 p.2)
    (hf' : Continuous fun p : α' × β' => f' p.1 p.2) {a a' b b'} (ha : (a, a') ∈ closure s)
    (hb : (b, b') ∈ closure t) (h : ∀ p ∈ s, ∀ q ∈ t, (f p.1 q.1, f' p.2 q.2) ∈ u) : (f a b, f' a' b') ∈ closure u :=
  map_mem_closure₂ (f := fun (p : α × α') (q : β × β') => (f p.1 q.1, f' p.2 q.2))
    ((hf.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (hf'.comp (continuous_fst.snd.prodMk continuous_snd.snd))) ha hb h

section ops
variable {M : LatticeSystemStrictFintypeSubRel.{0} ℚ} {κ : Type} [Fintype κ] (t : Matrix κ ι ℚ)
private theorem continuous_sub_eq_gt_one_map (L : M.toLatticeSystem.Sub κ) :
    Continuous fun p : M.toLatticeSystem.Sub ι × M.toLatticeSystem.Sub ι => p.1.map t ⊔ L :=
  continuous_sub_eq_gt_one fun _ _ _ _ => le_add_right ((M.rel_le_rel4 _ _ _).trans (M.rel_le_rel6 t _ _))
private theorem continuous_sub_eq_gt_one_pullback : Continuous fun p : M.toLatticeSystem.Sub ι × M.toLatticeSystem.Sub κ => p.1 ⊓ p.2.pullback t :=
  continuous_sub_eq_gt_one fun _ _ _ _ => (M.rel_le_rel_add_rel3 _ _ _ _).trans (add_le_add le_rfl (M.rel_pullback_le_rel t _ _))
end ops

private theorem mem_closure_mem {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : Struct58 ρ ρ' b₀ ι A A') :
    (A, A') ∈ closure (absPredOne ρ ρ' b₀ ι) := by
  induction h with
  | basic a b q p m => exact subset_closure (Pred14.mk (.mk a b q p) m)
  | sup _ _ x2 x3 =>
    exact mem_closure (· ⊔ ·) (· ⊔ ·) NSAbsZeroEq2.continuous_sub_eq_gt2 NSAbsZeroEq2.continuous_sub_eq_gt2
      x2 x3 fun _ h _ h' => Pred14.aux20 h h'
  | inf _ _ x2 x3 =>
    exact mem_closure (· ⊓ ·) (· ⊓ ·) NSAbsZeroEq2.continuous_sub_eq_gt3 NSAbsZeroEq2.continuous_sub_eq_gt3
      x2 x3 fun _ h _ h' => Pred14.aux41 h h'
  | @map ι κ _ _ t _ _ _ ih =>
    exact mem_closure (fun A _ : ρ.Sub ι => A.map t ⊔ (ρ.low b₀).pow κ)
      (fun A _ : ρ'.Sub ι => A.map t ⊔ (ρ'.low b₀).pow κ) (continuous_sub_eq_gt_one_map t ((ρ.low b₀).pow κ))
      (continuous_sub_eq_gt_one_map t ((ρ'.low b₀).pow κ)) ih ih fun _ h _ _ => Pred14.map t h
  | @comap ι κ _ _ t _ _ _ _ _ _ x2 x3 =>
    exact mem_closure (fun (A : ρ.Sub ι) (B : ρ.Sub κ) => A ⊓ B.pullback t)
      (fun (A : ρ'.Sub ι) (B : ρ'.Sub κ) => A ⊓ B.pullback t) (continuous_sub_eq_gt_one_pullback t) (continuous_sub_eq_gt_one_pullback t)
      x2 x3 fun _ h _ h' => Pred14.pullback t h h'
  | lim _ lim lim' ih =>
    exact isClosed_closure.mem_of_tendsto ((tendsto_iff_tendsto_eq_gt_rel_add.2 lim).prodMk_nhds (tendsto_iff_tendsto_eq_gt_rel_add.2 lim')) (.of_forall ih)

theorem rel_eq_mul_rel {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C)
    (m : Matrix κ ι ℚ), r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : Struct58 ρ ρ' b₀ ι A A') (hB : Struct58 ρ ρ' b₀ ι B B') : ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have closed : IsClosed {p : (ρ.Sub ι × ρ'.Sub ι) × ρ.Sub ι × ρ'.Sub ι |
      ρ'.M.rel p.1.2 p.2.2 = c * ρ.M.rel p.1.1 p.2.1} :=
    isClosed_eq (continuous_sub_eq_gt_rel_one.comp (continuous_fst.snd.prodMk continuous_snd.snd))
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (continuous_sub_eq_gt_rel_one.comp (continuous_fst.fst.prodMk continuous_snd.fst)))
  have mem : ((A, A'), (B, B')) ∈ closure (absPredOne ρ ρ' b₀ ι ×ˢ absPredOne ρ ρ' b₀ ι) := by
    rw [closure_prod_eq]
    exact ⟨mem_closure_mem hA, mem_closure_mem hB⟩
  exact closed.closure_subset_iff.2 (fun _ h => Pred14.rel_eq_rel12 hN h.1 h.2) mem

end CoreLib.Networks.NSRelEqRel
