module

public import Arithmetic.CoreLib.FinSystem

@[expose] public section

open scoped ENNReal
noncomputable section
namespace CoreLib.NSFn

variable {R : Type} [CommRing R] {M : LatticeSystem.{0} R}

structure Struct18 (l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ) : Prop where
  mono : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → l A ≤ l B
  fintypeMatrixSub2 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    l A = l (A ⊓ LatticeSystem.Sub.pullback t ⊥) + l (A.map t)

namespace Struct18
variable {l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ} (h : Struct18 l) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem bot_bot : l (⊥ : M.Sub ι) = 0 := by
  have := h.fintypeMatrixSub2 (0 : Matrix ι ι R) ⊥
  rw [bot_inf_eq, LatticeSystem.Sub.bot_sub_map_eq] at this
  linarith

theorem map_eq6 (t : Matrix κ ι R) (A : M.Sub ι) (hA : ∀ x ∈ A.1, actOn M.W t x = 0 → x = 0) :
    l (A.map t) = l A := by
  have : A ⊓ LatticeSystem.Sub.pullback t ⊥ = ⊥ := bot_unique fun x hx => hA x hx.1 hx.2
  rw [h.fintypeMatrixSub2 t A, this, h.bot_bot, zero_add]

theorem eq319 (X : M.Sub (ι ⊕ κ)) (A : M.Sub ι) (hX : ∀ x ∈ X.1, x ∘ Sum.inl = 0 → x ∘ Sum.inr = 0)
    (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ Sum.inl = y) : l X = l A := by
  rw [← h.map_eq6 (selMat R Sum.inl) X fun x hx e => ?_]
  · exact congrArg l (LatticeSystem.Sub.ext fun y => LatticeSystem.Sub.mem_map_selMat_one.trans (hA y).symm)
  · rw [actOn_selMat_eq_comp] at e
    funext k
    cases k with
    | inl i => exact congrFun e i
    | inr k => exact congrFun (hX x hx e) k

theorem oplus (A : M.Sub ι) (B : M.Sub κ) : l (A.oplus B) = l A + l B := by
  have h6 : ∀ x : ι ⊕ κ → M.W, x ∈ (LatticeSystem.Sub.pullback (selMat R Sum.inr) (⊥ : M.Sub κ)).1 ↔ x ∘ Sum.inr = 0 :=
    fun x => LatticeSystem.Sub.mem_pullback_selMat_one
  rw [h.fintypeMatrixSub2 (selMat R Sum.inr) (A.oplus B)]
  congr 1
  · refine h.eq319 _ A (fun x hx _ => (h6 x).1 hx.2) fun y => ⟨fun hy => ?_, ?_⟩
    · exact ⟨Sum.elim y 0, ⟨⟨hy, B.1.zero_mem⟩, (h6 _).2 rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx.1.1
  · refine congrArg l (LatticeSystem.Sub.ext fun y => LatticeSystem.Sub.mem_map_selMat_one.trans ⟨?_, fun hy => ?_⟩)
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · exact ⟨Sum.elim 0 y, ⟨A.1.zero_mem, hy⟩, rfl⟩

theorem map3 (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    l (A.map t ⊔ B) + l (A ⊓ B.pullback t) = l A + l B := by
  classical
  have hact : ∀ x : ι ⊕ κ → M.W, actOn M.W (Matrix.fromCols t 1) x = actOn M.W t (x ∘ Sum.inl) + x ∘ Sum.inr :=
    fun x => by rw [actOn_fromCols_eq_actOn, actOn_one_matrix_eq2]; rfl
  rw [← h.oplus A B, h.fintypeMatrixSub2 (Matrix.fromCols t 1) (A.oplus B), add_comm]
  congr 1
  · refine (h.eq319 _ _ (fun x hx e => ?_) fun y => ⟨fun hy => ?_, ?_⟩).symm
    · have : actOn M.W (Matrix.fromCols t 1) x = 0 := hx.2
      rwa [hact, e, map_zero, zero_add] at this
    · exact ⟨Sum.elim y (-actOn M.W t y), ⟨⟨hy.1, B.1.neg_mem hy.2⟩, (hact _).trans (add_neg_cancel _)⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have e : actOn M.W t (x ∘ Sum.inl) + x ∘ Sum.inr = 0 := (hact x).symm.trans hx.2
      refine ⟨hx.1.1, LatticeSystem.Sub.mem_pullback_one_iff_actOn_mem_one.2 ?_⟩
      rw [eq_neg_of_add_eq_zero_left e]
      exact B.1.neg_mem hx.1.2
  · refine congrArg l (LatticeSystem.Sub.ext fun y => Submodule.mem_sup.trans ⟨?_, ?_⟩)
    · rintro ⟨_, ⟨u, hu, rfl⟩, v, fn94, rfl⟩
      exact ⟨Sum.elim u v, ⟨hu, fn94⟩, hact _⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨_, hx.1, rfl⟩, _, hx.2, (hact x).symm⟩

theorem fintypeSub_eq_gt : FintypeSubLe M fun A B => ENNReal.ofReal (l A - l (A ⊓ B)) where
  rel2 e := by simp only [inf_eq_left.2 e, sub_self, ENNReal.ofReal_zero]
  fintypeSubRelEqRel A B := by simp only [inf_left_idem]
  rel_add hCB hBA := by
    simp only [inf_eq_right.2 hCB, inf_eq_right.2 hBA, inf_eq_right.2 (hCB.trans hBA)]
    rw [← ENNReal.ofReal_add (sub_nonneg.2 (h.mono hBA)) (sub_nonneg.2 (h.mono hCB)), sub_add_sub_cancel]
  rel_map t A B := by
    simp only [inf_eq_right.2 (le_sup_right : B ≤ A.map t ⊔ B)]
    congr 1
    linarith [h.map3 t A B]

end Struct18
end CoreLib.NSFn
