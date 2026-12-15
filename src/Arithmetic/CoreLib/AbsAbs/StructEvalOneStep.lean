module

public import Arithmetic.CoreLib.Struct.DistEqDistOnImports

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace AbsAbs
variable {R : Type} [CommRing R] {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem eval_eq_inf_eq {J : Type} (s : Finset J) (w : J → AbsAbs R A ι) :
    ∃ w' : AbsAbs R A ι, ∀ (M : LatticeSystem.{u} R) (U : A → M.Sub Unit), w'.eval U = s.inf fun j => (w j).eval U := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨(AbsAbs.bot ι).comap 0, fun M U => by simp [eval]⟩
  | cons j s _ ih =>
    obtain ⟨v, e⟩ := ih
    exact ⟨(w j).inf v, fun M U => by simp only [eval, e, Finset.inf_cons]⟩

theorem eval_eq_piProd_eq_gt_eval (w : AbsAbs R A ι) (κ : Type) [Fintype κ] : ∃ w' : AbsAbs R A (ι × κ),
    ∀ (M : LatticeSystem.{u} R) (U : A → M.Sub Unit), w'.eval U = LatticeSystem.Sub.piProd fun _ : κ => w.eval U := by
  obtain ⟨v, e⟩ := eval_eq_inf_eq.{u} Finset.univ fun j : κ => w.comap (selMat R fun i => (i, j))
  exact ⟨v, fun M U => by rw [e, LatticeSystem.Sub.piProd_eq_inf_eq]; rfl⟩

theorem eq357 (w : AbsAbs R A ι) (w' : AbsAbs R A κ) : ∃ v : AbsAbs R A (ι × κ),
    ∀ (M : LatticeSystem.{u} R) (U : A → M.Sub Unit), v.eval U = (w.eval U).fn169 (w'.eval U) := by
  obtain ⟨p, e⟩ := w.eval_eq_piProd_eq_gt_eval.{u} κ
  obtain ⟨p', e'⟩ := w'.eval_eq_piProd_eq_gt_eval.{u} ι
  classical
  exact ⟨p.inf (p'.comap fun (a : κ × ι) (b : ι × κ) => if a = b.swap then 1 else 0), fun M U => by
    rw [LatticeSystem.Sub.fn169, ← e, ← e']
    rfl⟩
end AbsAbs

variable {N : Type} [Alphabet N] {K : Type} [Field K] {Q : VarPath N → Prop}

theorem struct_eval_oneStep {M : FinSystem.{u} K} {F : VarPath N → M.F} {A : Finset N} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : LatticeSystem.Struct70 (absExistsAnd Q F A) ι S) : ∃ w : AbsAbs K ({x // Q x} × ℝ) ι, w.eval (oneStepCoreLib2 Q F) = S ∧
      ∀ (M' : FinSystem.{u} K) (F' : VarPath N → M'.F) (𝒰 : Set (M'.Sub Unit)),
        (∀ x a, Q x → x.Tame A → (F' x).step a ∈ 𝒰) → LatticeSystem.Struct70 𝒰 ι (w.eval (oneStepCoreLib2 Q F')) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, on, rfl⟩ := hU
    exact ⟨.gen (⟨x, hx⟩, a), rfl, fun _ _ _ h => .gen (h x a hx on)⟩
  | bot ι => exact ⟨.bot ι, rfl, fun _ _ _ _ => .bot ι⟩
  | inf _ _ h h' =>
    obtain ⟨⟨w, rfl, e⟩, w', rfl, e'⟩ := And.intro h h'
    exact ⟨w.inf w', rfl, fun _ _ _ h => (e _ _ _ h).inf (e' _ _ _ h)⟩
  | sup _ _ h h' =>
    obtain ⟨⟨w, rfl, e⟩, w', rfl, e'⟩ := And.intro h h'
    exact ⟨w.sup w', rfl, fun _ _ _ h => (e _ _ _ h).sup (e' _ _ _ h)⟩
  | map t _ h =>
    obtain ⟨w, rfl, e⟩ := h
    exact ⟨w.map t, rfl, fun _ _ _ h => (e _ _ _ h).map t⟩
  | comap t _ h =>
    obtain ⟨w, rfl, e⟩ := h
    exact ⟨w.comap t, rfl, fun _ _ _ h => (e _ _ _ h).comap t⟩

end CoreLib
