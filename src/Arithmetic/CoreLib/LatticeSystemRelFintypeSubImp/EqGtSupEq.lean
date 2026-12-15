module

public import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace CoreLib
universe u

namespace LatticeSystemRelFintypeSubImp
variable {R : Type} [CommRing R] (M : LatticeSystemRelFintypeSubImp.{u} R) {ι : Type} [Fintype ι]

theorem rel_le_rel_add_rel2 (A A' B B' : M.toLatticeSystem.Sub ι) : M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (M.rel_le_rel_add_rel _ (A' ⊔ B) _).trans (add_le_add (M.rel_le_rel4 _ _ _) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact M.rel_le_rel4 _ _ _

theorem rel_le_rel_add_rel3 (A A' B B' : M.toLatticeSystem.Sub ι) : M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (M.rel_le_rel_add_rel _ (A' ⊓ B) _).trans (add_le_add (M.rel_le_rel2 _ _ _) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact M.rel_le_rel2 _ _ _

theorem aux254 {A A' B B' : M.toLatticeSystem.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (M.rel_le_rel7 hA B).trans (M.rel_le_rel3 A' hB)

theorem rel_le_rel_add3 {P P' Q X : M.toLatticeSystem.Sub ι} (hX : X ≤ P ⊔ Q) (hP : P' ≤ P) :
    M.rel X P' ≤ M.rel P P' + M.rel ((X ⊔ P') ⊓ Q) P' := by
  have eqGt5 : X ⊔ P' ≤ P ⊔ Q := sup_le hX (hP.trans le_sup_left)
  refine (M.rel_le_rel7 le_sup_left P').trans
    ((M.rel_le_rel_add_rel (X ⊔ P') ((X ⊔ P') ⊓ (P' ⊔ Q)) P').trans (add_le_add ?_ ?_))
  · rw [M.fintypeSubRelEqRel]
    exact (M.rel_le_rel7 eqGt5 _).trans (M.rel_le_rel4 _ _ _)
  · rw [inf_comm, sup_inf_assoc_of_le Q le_sup_right, M.rel_eq_rel11, inf_comm]

theorem le_and_lt_and {P : ℝ → M.toLatticeSystem.Sub ι} (hP : Antitone P) {s t : ℝ} (hst : s < t)
    (hfin : M.rel (P s) (P t) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ u v, s ≤ u ∧ u < v ∧ v ≤ t ∧ M.rel (P u) (P v) ≤ ε := by
  by_contra! hcon
  set p : ℕ → ℝ := fun n => t - (t - s) / (n + 1) with hp
  have hmono : StrictMono p := strictMono_nat_of_lt_succ fun n => by
    simp only [hp]
    gcongr
    linarith
  have hp0 : p 0 = s := by simp [hp]
  have hs : ∀ n, s ≤ p n := fun n => hp0 ▸ hmono.monotone n.zero_le
  have ht : ∀ n, p n ≤ t := fun n => sub_le_self _ (div_nonneg (by linarith) (by positivity))
  have hsum : ∀ n : ℕ, n * ε ≤ M.rel (P s) (P (p n)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn := hmono n.lt_succ_self
      rw [M.rel_add (hP hn.le) (hP (hs n)), Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (hcon _ _ (hs n) hn (ht _)).le
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hfin
  exact hn.not_ge ((hsum n).trans (M.rel_le_rel3 _ (hP (ht n))))

def Eq7 {α : Type} (l : Filter α) (A B : α → M.toLatticeSystem.Sub ι) : Prop :=
  Tendsto (fun x => M.rel (A x) (B x)) l (𝓝 0)

namespace Eq7
variable {M} {α : Type} {l : Filter α} {A A' B B' C : α → M.toLatticeSystem.Sub ι}

theorem aux244 {f : α → ℝ≥0∞} (hf : Tendsto f l (𝓝 0)) (h : ∀ᶠ x in l, M.rel (A x) (B x) ≤ f x) :
    M.Eq7 l A B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf (.of_forall fun _ => zero_le) h

theorem aux217 (h : ∀ᶠ x in l, A x ≤ B x) : M.Eq7 l A B :=
  aux244 tendsto_const_nhds (h.mono fun _ hx => (M.rel2 hx).le)

theorem trans (h : M.Eq7 l A B) (h' : M.Eq7 l B C) : M.Eq7 l A C :=
  aux244 (by simpa using Tendsto.add h h') (.of_forall fun _ => M.rel_le_rel_add_rel _ _ _)

theorem mono (h : M.Eq7 l A' B') (hA : ∀ᶠ x in l, A x ≤ A' x) (hB : ∀ᶠ x in l, B' x ≤ B x) : M.Eq7 l A B :=
  ((aux217 hA).trans h).trans (aux217 hB)

theorem aux20 (h : M.Eq7 l A A') (h' : M.Eq7 l B B') : M.Eq7 l (fun x => A x ⊔ B x) fun x => A' x ⊔ B' x :=
  aux244 (by simpa using Tendsto.add h h') (.of_forall fun _ => M.rel_le_rel_add_rel2 _ _ _ _)

theorem aux41 (h : M.Eq7 l A A') (h' : M.Eq7 l B B') : M.Eq7 l (fun x => A x ⊓ B x) fun x => A' x ⊓ B' x :=
  aux244 (by simpa using Tendsto.add h h') (.of_forall fun _ => M.rel_le_rel_add_rel3 _ _ _ _)

theorem aux214 (h : M.Eq7 l A C) (h' : M.Eq7 l B C) : M.Eq7 l (fun x => A x ⊔ B x) C := by
  simpa only [sup_idem] using h.aux20 h'

theorem eq_gt7 (h : M.Eq7 l A B) (h' : M.Eq7 l A C) : M.Eq7 l A fun x => B x ⊓ C x := by
  simpa only [inf_idem] using h.aux41 h'

theorem eq_gt_sup_eq {J : Type*} {s : Finset J} {F : J → α → M.toLatticeSystem.Sub ι} (h : ∀ j ∈ s, M.Eq7 l (F j) C) :
    M.Eq7 l (fun x => s.sup fun j => F j x) C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact aux217 (.of_forall fun _ => bot_le)
  | insert j s _ ih =>
    simpa only [Finset.sup_insert] using
      (h j (Finset.mem_insert_self j s)).aux214 (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem eq_gt_inf_eq {J : Type*} {s : Finset J} {F : J → α → M.toLatticeSystem.Sub ι} (h : ∀ j ∈ s, M.Eq7 l A (F j)) :
    M.Eq7 l A fun x => s.inf fun j => F j x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact aux217 (.of_forall fun _ => le_top)
  | insert j s _ ih =>
    simpa only [Finset.inf_insert] using
      (h j (Finset.mem_insert_self j s)).eq_gt7 (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem rel_eq_zero [l.NeBot] {X Y : M.toLatticeSystem.Sub ι} (h : M.Eq7 l (fun _ => X) fun _ => Y) : M.rel X Y = 0 :=
  tendsto_nhds_unique tendsto_const_nhds h
end Eq7
end LatticeSystemRelFintypeSubImp

namespace LatticeSystemStrictFintypeSubRel
variable {R : Type} [CommRing R] (M : LatticeSystemStrictFintypeSubRel.{u} R) {ι : Type} [Fintype ι] {A B : M.toLatticeSystem.Sub ι}

theorem le127 (h : ∀ ε > (0 : ℝ≥0∞), M.rel A B ≤ ε) : A ≤ B :=
  M.strict (le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense h))

theorem le93 {α : Type} {l : Filter α} [l.NeBot] (h : M.toLatticeSystemRelFintypeSubImp.Eq7 l (fun _ => A) fun _ => B) : A ≤ B :=
  M.strict h.rel_eq_zero
end LatticeSystemStrictFintypeSubRel

end CoreLib
