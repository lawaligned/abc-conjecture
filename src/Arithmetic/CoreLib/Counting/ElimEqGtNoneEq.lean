module

public import Arithmetic.CoreLib.Counting.ProdIndicFin

@[expose] public section

namespace CoreLib.Counting.ParMemStruct
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section

variable {l a n h6 : ℕ} {𝓜 : ImpFintypeBase l} (e : ∀ k, 𝓜.fn294 k ↪ Fin (a + 1)) (cd : 𝓜.fn298 → Fin h6 → F)

lemma eqEq_zero_eq_one {cd : 𝓜.fn298 → Fin h6 → F} (h0 : ∀ k, cd k ≠ 0) (sh : Fin (a + 1) × Fin l → F)
    (u : Fin (a + 1) → Term l) : eqEq5 e cd 0 sh u = 1 :=
  prod_eq_one fun k _ => ite_eq_right (h0 k).symm

lemma eq_eqEq_eq_gt_of_exists_fin (Λ : Type) (f : (Λ → Term l) → GroupRing) :
    ∃ (f5 : Fin h6 → F) (sh : Fin (a + 1) × Fin l → F) (f6 : Fin (a + 1) → Option Λ),
      cd.Injective → 𝓜.Pred7 Λ f → ∀ w, f w = eqEq5 e cd f5 sh fun r => (f6 r).elim 0 w := by
  by_cases h : 𝓜.Pred7 Λ f
  swap
  · exact ⟨0, 0, fun _ => none, fun _ h' => absurd h' h⟩
  obtain ⟨k, arg, sh, h⟩ := h
  refine ⟨cd k, fun p => Function.extend (e k) sh 0 p.1 p.2, Function.extend (e k) arg fun _ => none,
    fun hc _ w => ?_⟩
  rw [eqEq5, Fintype.prod_eq_single k fun k' hk => ite_eq_right fun q => hk (hc q).symm, ite_eq_left rfl, h]
  simp only [(e k).injective.extend_apply]

def defDefImpImp {Λ : Type} (f : (Λ → Term l) → GroupRing) : Fin h6 → F := (eq_eqEq_eq_gt_of_exists_fin e cd Λ f).choose
def defImpTerm {Λ : Type} (f : (Λ → Term l) → GroupRing) : Fin (a + 1) × Fin l → F := (eq_eqEq_eq_gt_of_exists_fin e cd Λ f).choose_spec.choose
def lemmaImpTerm {Λ : Type} (f : (Λ → Term l) → GroupRing) : Fin (a + 1) → Option Λ :=
  (eq_eqEq_eq_gt_of_exists_fin e cd Λ f).choose_spec.choose_spec.choose
lemma eq_eqEq_defDef_defImp {Λ : Type} {f : (Λ → Term l) → GroupRing} (hc : cd.Injective) (h : 𝓜.Pred7 Λ f) (w : Λ → Term l) :
    f w = eqEq5 e cd (defDefImpImp e cd f) (defImpTerm e cd f) fun r => (lemmaImpTerm e cd f r).elim 0 w :=
  (eq_eqEq_eq_gt_of_exists_fin e cd Λ f).choose_spec.choose_spec.choose_spec hc h w

variable {Λ C T : Type} (st : Λ → Option (Option T)) (op : C → (Λ → Term l) → GroupRing)

def elimEqGtNoneEq : C ⊕ Λ → Option T := Sum.elim (fun _ => none) fun i => (st i).join
def actOn (b : Bool) (j : C ⊕ Λ) : Prop := cond b (elimEqGtNoneEq st j ≠ none) (j.elim (op · ≠ 1) (st · ≠ none))
def elimEqGtMapEq (j : C ⊕ Λ) (r : Fin (a + 1)) : Option Λ :=
  j.elim (fun c => if (lemmaImpTerm e cd (op c) r).map st = some none then none else lemmaImpTerm e cd (op c) r) some
def elimEqGtZeroElim (cn : Option Λ ↪ (Fin n → F)) (j : C ⊕ Λ) : finDefEqEq h6 l (a + 1) n → F :=
  Sum.elim (j.elim (fun c => defDefImpImp e cd (op c)) 0) (Sum.elim (j.elim (fun c => defImpTerm e cd (op c)) 0)
    fun p => cn (elimEqGtMapEq e cd st op j p.1) p.2)

lemma elimEq_ne_some {i : Λ} (hi : st i = none) {b : Bool} {j : C ⊕ Λ} (hj : actOn st op b j) (r : Fin (a + 1)) :
    elimEqGtMapEq e cd st op j r ≠ some i := by
  rcases j with c | j
  · simp only [elimEqGtMapEq, Sum.elim_inl]
    split_ifs with q
    · simp
    · intro d
      simp [d, hi] at q
  · rintro ⟨⟩
    cases b <;> simp [actOn, elimEqGtNoneEq, hi] at hj

lemma eqEq_eq_gt_elimEq {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) {c : C} (h : 𝓜.Pred7 Λ (op c)) {w : Λ → Term l}
    (hw : ∀ i, st i = none → w i = 0) :
    eqEq5 e cd (fun k => elimEqGtZeroElim e cd st op cn (.inl c) (.inl k)) (fun k => elimEqGtZeroElim e cd st op cn (.inl c) (.inr (.inl k)))
      (fun r => (elimEqGtMapEq e cd st op (.inl c) r).elim 0 w) = op c w := by
  rw [eq_eqEq_defDef_defImp e cd hc h]
  refine congrArg (eqEq5 e cd _ _) (funext fun r => ?_)
  simp only [elimEqGtMapEq, Sum.elim_inl]
  split_ifs with d
  · obtain ⟨i, hi, hs⟩ := Option.map_eq_some_iff.1 d
    rw [hi]
    exact (hw i hs).symm
  · rfl

variable {finAddOneAddOne α1 : Type} [Fintype finAddOneAddOne] [Fintype α1] (f3 : finAddOneAddOne → Option (C ⊕ Λ)) (f4 : α1 → Option (C ⊕ Λ))

def one10 : finAddOneAddOne × Fin (a + 1) ⊕ α1 → Option Λ :=
  Sum.elim (fun j => (f3 j.1).bind (elimEqGtMapEq e cd st op · j.2)) fun s => (f4 s).bind (elimEqGtMapEq e cd st op · 0)

lemma one_ne_some_iff (hi : ∀ j, actOn st op false j ↔ ∃ s, f3 s = some j) (ho : ∀ j, actOn st op true j ↔ ∃ s, f4 s = some j)
    (i : Λ) : (∀ j, one10 e cd st op f3 f4 j ≠ some i) ↔ st i = none := by
  refine ⟨fun H => by_contra fun hs => ?_, fun H => ?_⟩
  · obtain ⟨s, hs⟩ := (hi (.inr i)).1 hs
    exact H (.inl (s, 0)) (by simp [one10, hs, elimEqGtMapEq])
  · rintro (⟨s, r⟩ | s) H' <;> obtain ⟨j, hj, hn⟩ := Option.bind_eq_some_iff.1 H'
    · exact elimEq_ne_some e cd st op H ((hi j).2 ⟨_, hj⟩) _ hn
    · exact elimEq_ne_some e cd st op H ((ho j).2 ⟨_, hj⟩) _ hn

lemma prod_eqEq_eq_gt [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0)
    (h : ∀ c, op c = 1 ∨ 𝓜.Pred7 Λ (op c)) (hi : ∀ j, actOn st op false j ↔ ∃ s, f3 s = some j)
    (hu : ∀ s s' j, f3 s = some j → f3 s' = some j → s = s') {w : Λ → Term l} (hw : ∀ i, st i = none → w i = 0) :
    ∏ s, eqEq5 e cd (fun k => (f3 s).elim 0 (elimEqGtZeroElim e cd st op cn) (.inl k))
      (fun k => (f3 s).elim 0 (elimEqGtZeroElim e cd st op cn) (.inr (.inl k)))
      (fun r => (one10 e cd st op f3 f4 (.inl (s, r))).elim 0 w) = ∏ c, op c w := by
  refine (prod_congr rfl fun s _ => ?_).trans ((prod_elim_one_eq f3 (Sum.elim (op · w) 1) ?_).trans (by simp))
  · simp only [one10, Sum.elim_inl]
    rcases hs : f3 s with _ | c | i
    · exact eqEq_zero_eq_one e h0 _ _
    · exact eqEq_eq_gt_elimEq e cd st op hc ((h c).resolve_left ((hi _).2 ⟨s, hs⟩)) hw
    · exact eqEq_zero_eq_one e h0 _ _
  · rintro (c | i) hc
    · obtain ⟨s, hs⟩ := (hi (.inl c)).1 fun d => hc (congrFun d w)
      exact ⟨s, hs, fun t ht => hu _ _ _ ht hs⟩
    · exact absurd rfl hc

lemma isSaturated_iff_eq_none (ho : ∀ j, actOn st op true j ↔ ∃ s, f4 s = some j) (x : T → Term l) (w : Λ → Term l) :
    (∀ i, IsSaturated x (st i) (w i)) ↔ (∀ i, st i = none → w i = 0) ∧
      ∀ s, ((f4 s).bind (elimEqGtNoneEq st)).elim 0 x = (one10 e cd st op f3 f4 (.inr s)).elim 0 w := by
  refine ⟨fun H => ⟨fun i hi => by simpa [hi, IsSaturated] using H i, fun s => ?_⟩, fun H i => ?_⟩
  · rcases hs : f4 s with _ | c | i
    · simp [one10, hs]
    · simpa [actOn, elimEqGtNoneEq] using (ho _).2 ⟨s, hs⟩
    · have h1 := (ho _).2 ⟨s, hs⟩
      have h2 := H i
      rcases d : st i with _ | _ | _ <;> simp_all [actOn, elimEqGtNoneEq, IsSaturated, one10, elimEqGtMapEq]
  · rcases d : st i with _ | _ | u
    · exact H.1 i d
    · trivial
    · obtain ⟨s, hs⟩ := (ho (.inr i)).1 (by simp [actOn, elimEqGtNoneEq, d])
      simpa [one10, hs, elimEqGtNoneEq, d, elimEqGtMapEq, IsSaturated, eq_comm] using H.2 s

lemma indic_eq_gt_elim [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (h8 : cn none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (h : ∀ c, op c = 1 ∨ 𝓜.Pred7 Λ (op c))
    (hi : ∀ j, actOn st op false j ↔ ∃ s, f3 s = some j) (ho : ∀ j, actOn st op true j ↔ ∃ s, f4 s = some j)
    (hu : ∀ s s' j, f3 s = some j → f3 s' = some j → s = s') (x : T → Term l) :
    Indic e cd (fun s => (f3 s).elim 0 (elimEqGtZeroElim e cd st op cn))
      (fun s k => (f4 s).elim 0 (elimEqGtZeroElim e cd st op cn) (.inr (.inr (0, k)))) (fun s => ((f4 s).bind (elimEqGtNoneEq st)).elim 0 x) =
      ∑ w, indic (∀ i, IsSaturated x (st i) (w i)) * ∏ c, op c w := by
  have e1 : ∀ (o : Option (C ⊕ Λ)) r, (fun k => o.elim 0 (elimEqGtZeroElim e cd st op cn) (.inr (.inr (r, k)))) =
      cn (o.bind (elimEqGtMapEq e cd st op · r)) := by
    rintro (_ | _) _
    · exact h8.symm
    · rfl
  have e2 : Sum.elim (fun (j : finAddOneAddOne × _) k => (f3 j.1).elim 0 (elimEqGtZeroElim e cd st op cn) (.inr (.inr (j.2, k))))
      (fun s k => (f4 s).elim 0 (elimEqGtZeroElim e cd st op cn) (.inr (.inr (0, k)))) =
      fun j => cn (one10 e cd st op f3 f4 j) := by
    ext1 (_ | _) <;> exact e1 ..
  rw [Indic, e2]
  simp only [ne_some_imp_eq h8, one_ne_some_iff e cd st op f3 f4 hi ho]
  simp only [isSaturated_iff_eq_none e cd st op f3 f4 ho, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  refine (sum_indic_mul_eq (fun w j => (one10 e cd st op f3 f4 (.inl j)).elim 0 w)
    (fun w H => ⟨⟨w, H.1, fun _ => rfl, H.2⟩, prod_eqEq_eq_gt e cd st op f3 f4 hc h0 h hi hu H.1⟩)
    (fun w w' H H' d => funext fun i => ?_) fun u ⟨w, h1, h2, h3⟩ => ?_).symm
  · by_cases hs : st i = none
    · rw [H.1 i hs, H'.1 i hs]
    · obtain ⟨s, hs⟩ := (hi (.inr i)).1 hs
      simpa [one10, hs, elimEqGtMapEq] using congrFun d (s, 0)
  · cases funext h2
    exact ⟨w, ⟨h1, h3⟩, rfl⟩

end
end CoreLib.Counting.ParMemStruct
