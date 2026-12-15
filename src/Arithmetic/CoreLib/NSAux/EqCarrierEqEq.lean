module

public import Arithmetic.CoreLib.NSAux.Injective
public import Arithmetic.CoreLib.NSAux.SubImpSubmodule

@[expose] public section

noncomputable section
namespace CoreLib.NSAux12
open LatticeSystem Function Set
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {c : M.Struct} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem eq_and_injective_and {n : ℕ} (x : Fin n → VarT M) (T : M.Sub (Fin n ⊕ ι)) : ∃ (g : Struct17 M) (y : ι → VarT M),
    g.n = n ∧ Injective y ∧ range y ⊆ range g.fn168 ∧ g.linForm = pull (Sum.elim x y) T ∧
      g.pre = pull x (T.map (selMat R Sum.inl)) := by
  let e := Fintype.equivFin ι
  let g : Struct17 M := ⟨n, Fintype.card ι, T.pullback (selMat R (Sum.map id e)), x⟩
  refine ⟨g, g.fn168 ∘ e, rfl, g.injective7.comp e.injective, range_comp_subset_range _ _, ?_, ?_⟩
  · rw [Struct17.linForm, ← pull_comp_eq_pull, Sum.elim_comp_map]
    rfl
  · have h := pullback_selMat_map_selMat (f := Sum.map (id : Fin n → Fin n) e) (injective_id.sumMap e.injective) T
    rw [← congrArg (Sub.map (selMat R Sum.inl)) h, Sub.map_eq_map_mul, selMat_mul_selMat_eq]
    rfl

def carrierEqAbsPredAux (c : M.Struct) {α : Type} (S : M.Sub α) : Submodule R (α → VarT M →₀ R) where
  carrier := {v | Pred57 c (aux36 v S)}
  zero_mem' := pred_top2.mono fun ω _ => mem_aux_one_iff.2 (by rw [zero_eq5]; exact zero_mem _)
  add_mem' h h' := (Pred57.aux41 h h').mono fun ω hω => mem_aux_one_iff.2 (by rw [add_eq_add10]; exact add_mem hω.1 hω.2)
  smul_mem' r _ h := Pred57.mono h fun ω hω => mem_aux_one_iff.2 (by rw [smul_eq_smul5]; exact S.1.smul_mem r hω)

theorem mem_carrierEq_iff_pred_aux {α : Type} {S : M.Sub α} {v : α → VarT M →₀ R} : v ∈ carrierEqAbsPredAux c S ↔ Pred57 c (aux36 v S) := Iff.rfl

theorem carrierEq_eq_carrierEq (A B : M.Sub ι) : carrierEqAbsPredAux c (A ⊓ B) = carrierEqAbsPredAux c A ⊓ carrierEqAbsPredAux c B :=
  Submodule.ext fun _ =>
    ⟨fun h => ⟨Pred57.mono h fun _ hω => hω.1, Pred57.mono h fun _ hω => hω.2⟩, fun h => Pred57.aux41 h.1 h.2⟩

theorem carrierEq_pullback_eq_carrierEq_comap_actOn (t : Matrix κ ι R) (B : M.Sub κ) :
    carrierEqAbsPredAux c (B.pullback t) = (carrierEqAbsPredAux c B).comap (actOn (VarT M →₀ R) t) :=
  Submodule.ext fun v => by rw [Submodule.mem_comap, mem_carrierEq_iff_pred_aux, mem_carrierEq_iff_pred_aux, aux_actOn_imp_eq]

theorem carrierEq_map_le_carrierEq (t : Matrix κ ι R) (A : M.Sub ι) :
    carrierEqAbsPredAux c (A.map t) ≤ (carrierEqAbsPredAux c A).map (actOn (VarT M →₀ R) t) ⊔ carrierEqAbsPredAux c (⊥ : M.Sub κ) := by
  intro v fn94
  obtain ⟨n, x, V, rfl⟩ := aux150 v
  let T : M.Sub (Fin n ⊕ ι) := A.pullback (selMat R Sum.inr) ⊓ (⊥ : M.Sub κ).pullback (Matrix.fromCols V (-t))
  have hT : ∀ a, a ∈ T.1 ↔ a ∘ Sum.inr ∈ A.1 ∧ actOn M.W V (a ∘ Sum.inl) - actOn M.W t (a ∘ Sum.inr) = 0 := fun a => by
    refine and_congr Sub.mem_pullback_selMat_one ?_
    rw [SetLike.mem_coe, Sub.mem_pullback_one_iff_actOn_mem_one, actOn_fromCols_eq_actOn, actOn_sub_eq_sub_actOn, sub_eq_add_neg]
    rfl
  obtain ⟨g, y, -, -, -, h6, hpre⟩ := eq_and_injective_and x T
  have hg : Pred57 c g.pre := Pred57.mono fn94 fun ω hω => by
    rw [mem_aux_one_iff, actOn_imp_eq_actOn, singleOne_eq_comp] at hω
    obtain ⟨b, hb, e⟩ := Sub.mem_map_one_iff_exists_mem_one.1 hω
    rw [hpre, mem_pull_one_iff]
    exact Sub.mem_map_selMat_one.2 ⟨Sum.elim (ω ∘ x) b, (hT _).2 ⟨hb, sub_eq_zero.2 e.symm⟩, rfl⟩
  have hy := h6 ▸ hg.linForm
  refine Submodule.mem_sup.2 ⟨_, ⟨singleOneTheorem R y, hy.mono fun ω hω => ?_, rfl⟩, _, hy.mono fun ω hω => ?_,
    add_sub_cancel _ _⟩
  · rw [aux_singleOne_eq_pull]
    exact ((hT _).1 hω).1
  · rw [mem_aux_one_iff, eq241, actOn_imp_eq_actOn, actOn_imp_eq_actOn, singleOne_eq_comp, singleOne_eq_comp]
    exact ((hT _).1 hω).2

def eqCarrierEqEq (c : M.Struct) : SubImpSubmodule M (VarT M →₀ R) where
  ψ := carrierEqAbsPredAux c
  fintypeSubEq := carrierEq_eq_carrierEq
  fintypeMatrixSubPullbackEq := carrierEq_pullback_eq_carrierEq_comap_actOn
  fintypeMatrixSub := carrierEq_map_le_carrierEq

theorem carrierEq_le_carrierEq_iff2 {A B : M.Sub ι} : carrierEqAbsPredAux c A ≤ carrierEqAbsPredAux c B ↔ c.le A B := by
  refine ⟨fun h => ?_, fun h v fn94 => Pred57.pred47 fn94 (aux436 v h)⟩
  obtain ⟨g, y, hn, hy, hyg, h6, hpre⟩ := eq_and_injective_and (M := M) Fin.elim0 (A.pullback (selMat R Sum.inr))
  have h8 : g.linForm = pull y A := by rw [h6, ← pull_comp_eq_pull, Sum.elim_comp_inr]
  have hg : Pred57 c g.pre := pred_top2.mono fun ω _ => by
    rw [hpre, mem_pull_one_iff, Subsingleton.elim (ω ∘ Fin.elim0) 0]
    exact zero_mem _
  have hA : singleOneTheorem R y ∈ carrierEqAbsPredAux c A := by rw [mem_carrierEq_iff_pred_aux, aux_singleOne_eq_pull, ← h8]; exact hg.linForm
  have hB : Pred57 c (pull y B) := aux_singleOne_eq_pull y B ▸ mem_carrierEq_iff_pred_aux.1 (h hA)
  exact (h8 ▸ hB.aux218 hn (supported_pull hyg B)).congr hy

theorem fintype_surjective_app_and_fintype_sub_app (M : LatticeSystem.{u} R) (c : M.Struct) : ∃ (N : LatticeSystem.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  ⟨(eqCarrierEqEq c).eqEq22, (eqCarrierEqEq c).hom, fun _ _ => (eqCarrierEqEq c).surjective_app,
    fun _ _ _ _ => (eqCarrierEqEq c).app_le_app_iff.trans carrierEq_le_carrierEq_iff2⟩

end CoreLib.NSAux12
