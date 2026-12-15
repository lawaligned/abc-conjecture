module

public import Arithmetic.CoreLib.FinSystem.AbsExistsMemEqVariable

@[expose] public section

open Filter Topology
noncomputable section
namespace CoreLib
universe u
open LatticeSystem LatticeSystem.Sub

variable {R : Type} [CommRing R] {A B ι κ : Type} [Fintype ι] [Fintype κ]

private theorem AbsAbs.eval_eq_eval_eq_gt (f : A → B) (w : AbsAbs R A ι) :
    ∃ w' : AbsAbs R B ι, ∀ (M : LatticeSystem.{u} R) (U : B → M.Sub Unit), w'.eval U = w.eval fun a => U (f a) := by
  induction w with
  | gen a => exact ⟨.gen (f a), fun _ _ => rfl⟩
  | bot ι => exact ⟨.bot ι, fun _ _ => rfl⟩
  | inf _ _ h h' =>
    obtain ⟨⟨w, hw⟩, w', hw'⟩ := And.intro h h'
    exact ⟨w.inf w', fun M U => congrArg₂ (· ⊓ ·) (hw M U) (hw' M U)⟩
  | sup _ _ h h' =>
    obtain ⟨⟨w, hw⟩, w', hw'⟩ := And.intro h h'
    exact ⟨w.sup w', fun M U => congrArg₂ (· ⊔ ·) (hw M U) (hw' M U)⟩
  | map t _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w.map t, fun M U => congrArg (Sub.map t) (hw M U)⟩
  | comap t _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w.comap t, fun M U => congrArg (Sub.pullback t) (hw M U)⟩

private theorem AbsAbs.eval_eq_piProd_eq (w : AbsAbs R A ι) (κ : Type) [Fintype κ] : ∃ w' : AbsAbs R A (ι × κ),
    ∀ (M : LatticeSystem.{u} R) (U : A → M.Sub Unit), w'.eval U = Sub.piProd fun _ : κ => w.eval U := by
  have key : ∀ s : Finset κ, ∃ w' : AbsAbs R A (ι × κ), ∀ (M : LatticeSystem.{u} R) (U : A → M.Sub Unit),
      w'.eval U = s.inf fun k => (w.eval U).pullback (selMat R fun i => (i, k)) := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact ⟨(AbsAbs.bot Unit).comap 0, fun _ _ => pullback_zero_matrix_eq _⟩
    | cons k s _ ih =>
      obtain ⟨w', hw'⟩ := ih
      exact ⟨(w.comap (selMat R fun i => (i, k))).inf w', fun M U => by rw [Finset.inf_cons, ← hw']; rfl⟩
  simpa only [piProd_eq_inf_eq] using key Finset.univ

private theorem AbsAbs.eval_eq_eval4 (w : AbsAbs R A ι) (w' : AbsAbs R A κ) : ∃ p : AbsAbs R A (ι × κ),
    ∀ (M : LatticeSystem.{u} R) (U : A → M.Sub Unit), p.eval U = (w.eval U).fn169 (w'.eval U) := by
  classical
  obtain ⟨a, ha⟩ := AbsAbs.eval_eq_piProd_eq.{u} w κ
  obtain ⟨b, hb⟩ := AbsAbs.eval_eq_piProd_eq.{u} w' ι
  refine ⟨a.inf (b.comap fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0), fun M U => ?_⟩
  rw [fn169, ← ha, ← hb]
  rfl

theorem AbsAbs.eval_mem {I : Type*} {l : Filter I} {M : I → LatticeSystem.{u} R}
    {𝒱 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, LatticeSystem.Closed2 (𝒱 i)) {U : ∀ i, A → (M i).Sub Unit}
    (h : ∀ a, ∀ᶠ i in l, U i a ∈ 𝒱 i Unit) (w : AbsAbs R A ι) : ∀ᶠ i in l, w.eval (U i) ∈ 𝒱 i ι := by
  induction w with
  | gen a => exact h a
  | bot ι => exact .of_forall fun i => (c i).bot ι
  | inf _ _ h h' => exact (h.and h').mono fun i hi => (c i).inf _ hi.1 _ hi.2
  | sup _ _ h h' => exact (h.and h').mono fun i hi => (c i).sup _ hi.1 _ hi.2
  | map t _ h => exact h.mono fun i hi => (c i).map t _ hi
  | comap t _ h => exact h.mono fun i hi => (c i).comap t _ hi

theorem FinSystem.dimOf_eq_dimOf_mul3 {I : Type*} {l : Filter I} [l.NeBot] {M : I → FinSystem.{u} R} {N : FinSystem.{u} R}
    {U : ∀ i, A → (M i).Sub Unit} {V : A → N.Sub Unit}
    (lim : ∀ {ι : Type} [Fintype ι] (w : AbsAbs R A ι), Tendsto (fun i => FinSystem.dimOf (M := M i) (w.eval (U i))) l
      (𝓝 (FinSystem.dimOf (M := N) (w.eval V))))
    {𝒱 fintypeSetSub : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, LatticeSystem.Closed2 (𝒱 i)) (c' : ∀ i, LatticeSystem.Closed2 (fintypeSetSub i))
    (h : ∀ i, (M i).Indep (𝒱 i) (fintypeSetSub i)) {p p' : A → Prop} (hp : ∀ a, p a → ∀ᶠ i in l, U i a ∈ 𝒱 i Unit)
    (hp' : ∀ a, p' a → ∀ᶠ i in l, U i a ∈ fintypeSetSub i Unit) {S : N.Sub ι} {T : N.Sub κ}
    (hS : LatticeSystem.Struct70 (Set.range fun a : Subtype p => V a) ι S) (hT : LatticeSystem.Struct70 (Set.range fun a : Subtype p' => V a) κ T) :
    FinSystem.dimOf (M := N) (S.fn169 T) = FinSystem.dimOf S * FinSystem.dimOf T := by
  obtain ⟨w, rfl⟩ := (LatticeSystem.struct_range_iff_exists _ _).1 hS
  obtain ⟨w', rfl⟩ := (LatticeSystem.struct_range_iff_exists _ _).1 hT
  obtain ⟨s, hs⟩ := AbsAbs.eval_eq_eval_eq_gt.{u} Subtype.val w
  obtain ⟨t, ht⟩ := AbsAbs.eval_eq_eval_eq_gt.{u} Subtype.val w'
  obtain ⟨q, hq⟩ := AbsAbs.eval_eq_eval4.{u} s t
  rw [← hs, ← ht, ← hq]
  refine tendsto_nhds_unique (lim q) (((lim s).mul (lim t)).congr' ?_)
  filter_upwards [AbsAbs.eval_mem c (U := fun i (a : Subtype p) => U i a) (fun a => hp a a.2) w,
    AbsAbs.eval_mem c' (U := fun i (a : Subtype p') => U i a) (fun a => hp' a a.2) w'] with i hi hi'
  rw [hq, hs, ht, h i _ hi _ hi']

end CoreLib
