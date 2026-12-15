module

public import Arithmetic.CoreLib.Networks.EqGtDefImpSetoid

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSFn3
open Flat (halfPerimeter)
variable {Ω P : Type} [Fintype Ω] [Fintype P] [DecidableEq P] (G : Flat) (w : Ω → ℚ) (y : P → Plane)
  {κ : P → Setoid Ω} {σ : Setoid Ω}

omit [Fintype Ω] in
private theorem out_eq {s : Setoid Ω} (h : s ≤ σ) (x : Ω) :
    Quotient.mk σ (Quotient.mk s x).out = Quotient.mk σ x :=
  Quotient.sound (h (Quotient.mk_out (s := s) x))

open Classical in
private theorem memOne_eq_gt_out {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P)
    (z : ∀ p, Quotient (κ p) × Quotient σ) :
    memOneEq2 S q (fun _ a => Quotient.mk σ a.out) (eqEq21 w fun p => Quotient.mk (κ p)) z =
      ∑ x, if ∀ p, (z p).1 = Quotient.mk (κ p) x ∧ (p = q → (z p).2 = Quotient.mk σ x) then w x else 0 := by
  simp only [memOneEq2, eqEq21]
  rw [← sum_const_zero (s := (univ : Finset Ω)), ← sum_ite_irrel]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_const_zero, ← ite_and]
  obtain ⟨o, ho⟩ := hS
  refine ite_eq_ite ⟨fun hz p => ⟨hz.2 p, ?_⟩, fun hz => ⟨fun u hu => ?_, fun p => (hz p).1⟩⟩
  · rw [(hz u).1, (hz q).2 rfl, out_eq (h u hu)]
  · rintro rfl
    rw [← hz.1 o ho, hz.2 o, out_eq (h o ho)]

omit [Fintype P] in
theorem eq_gt_eq3 {S : Finset P} (hS : S.Nonempty) : (G.g fun v : S => y v) = fn269 y S := by
  have := hS.coe_sort
  rw [G.eq_halfPerimeter, halfPerimeter_eq_gt_eq]

private theorem eqGt_le_eqGt_add_insert_sub_mul {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P) :
    eqGtDefImpSetoid G w y (fn137 κ {q} σ) ≤ eqGtDefImpSetoid G w y κ + (fn269 y (insert q S) - fn269 y S) * fn190 σ := by
  classical
  have tell := G.defSum_eq_gt_mem (eqEq21 w fun p => Quotient.mk (κ p)) y S hS (fun _ a => Quotient.mk σ a.out)
    (fun z hz u hu v fn94 => by
      obtain ⟨x, hx⟩ := eq120 hz
      rw [hx u, hx v, out_eq (h u hu), out_eq (h v fn94)]) q
  rw [eq_gt_eq3 G y hS, eq_gt_eq3 G y (insert_nonempty q S), ← Nat.card_eq_fintype_card] at tell
  refine le_trans (G.eq52 (ExistsImpEq.sub' (fun p (a : Quotient (fn137 κ {q} σ p)) =>
    (Quotient.mk (κ p) a.out, Quotient.mk σ a.out)) fun z => Eq.symm ?_) y) tell
  refine (memOne_eq_gt_out w hS h q _).trans (sum_congr rfl fun x _ => ite_eq_ite (forall_congr' fun p => ?_))
  have hz : z p = Quotient.mk _ x ↔ fn137 κ {q} σ p (z p).out x := Quotient.eq_mk_iff_out
  dsimp only
  rw [hz, Quotient.eq, Quotient.eq]
  generalize (z p).out = x'
  by_cases hp : p = q
  · rw [eq197 κ σ (mem_singleton.2 hp)]
    exact and_congr_right fun _ => imp_iff_right hp
  · rw [eq219 κ σ (notMem_singleton.2 hp)]
    simp [hp]

theorem eqGt_le_eqGt_add_union_sub_mul {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (N : Finset P) :
    eqGtDefImpSetoid G w y (fn137 κ N σ) ≤ eqGtDefImpSetoid G w y κ + (fn269 y (N ∪ S) - fn269 y S) * fn190 σ := by
  induction N using Finset.induction_on with
  | empty => simp [empty_eq]
  | insert q N _ ih =>
    have step := eqGt_le_eqGt_add_insert_sub_mul G w y (κ := fn137 κ N σ) (σ := σ) (hS.mono (subset_union_right (s₁ := N)))
      (fun u hu => (mem_union.1 hu).elim (fun hN => by simp [fn137, hN]) fun hu => (le117 ..).trans (h u hu)) q
    rw [insert_eq3, insert_union]
    linarith

variable {Γ : Type} [Group Γ] [MulAction Γ Ω]

def ImpSmulDef (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop := ∀ (g : Γ) x x', s x x' → s (g • x) (g • x')

def ExistsSmulOmit (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop := ∀ x x', ∃ g : Γ, s (g • x) x'

omit [Fintype Ω] in
theorem impSmul_top_setoid : ImpSmulDef Γ (⊤ : Setoid Ω) := fun _ _ _ _ => trivial

omit [Fintype Ω] in
theorem ImpSmulDef.aux41 {s s' : Setoid Ω} (h : ImpSmulDef Γ s) (h' : ImpSmulDef Γ s') : ImpSmulDef Γ (s ⊓ s') :=
  fun g x x' hx => ⟨h g x x' hx.1, h' g x x' hx.2⟩

omit [Fintype Ω] [Fintype P] in
theorem ImpSmulDef.fn137 (h : ∀ p, ImpSmulDef Γ (κ p)) (hσ : ImpSmulDef Γ σ) (N : Finset P) (p : P) : ImpSmulDef Γ (fn137 κ N σ p) := by
  unfold NSFn3.fn137
  split_ifs
  exacts [(h p).aux41 hσ, h p]

omit [Fintype Ω] in
theorem ExistsSmulOmit.mono {s s' : Setoid Ω} (h : ExistsSmulOmit Γ s) (hs : s ≤ s') : ExistsSmulOmit Γ s' :=
  fun x x' => (h x x').imp fun _ hg => hs hg

@[reducible] def ImpSmulDef.smulEqMap {s : Setoid Ω} (h : ImpSmulDef Γ s) : MulAction Γ (Quotient s) where
  smul g := Quotient.map (g • ·) (h g)
  one_smul a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (one_smul Γ x)
  mul_smul g g' a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (mul_smul g g' x)

def ImpSmulDef.aux21 {s : Setoid Ω} (h : ImpSmulDef Γ s) : Γ →* Equiv.Perm (Quotient s) :=
  letI := h.smulEqMap
  MulAction.toPermHom Γ (Quotient s)

omit [Fintype Ω] in
theorem ImpSmulDef.aux_eq_smul {s : Setoid Ω} (h : ImpSmulDef Γ s) (g : Γ) (x : Ω) :
    h.aux21 g (Quotient.mk s x) = Quotient.mk s (g • x) := rfl

variable {w}

private theorem eqGt_add_insert_sub (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0) (hκ : ∀ p, ImpSmulDef Γ (κ p))
    (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : ImpSmulDef Γ σ) (hσ' : ExistsSmulOmit Γ σ) {S : Finset P}
    (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ) (q : P) :
    eqGtDefImpSetoid G w y κ + (fn269 y (insert q S) - fn269 y S) * fn190 σ ≤ eqGtDefImpSetoid G w y (fn137 κ {q} σ) := by
  classical
  let := hσ.smulEqMap
  have : MulAction.IsPretransitive Γ (Quotient σ) := ⟨fun a b => Quotient.inductionOn₂ a b fun x x' =>
    (hσ' x x').imp fun _ hg => Quotient.sound hg⟩
  have key := defSum_add_halfPerimeter_insert G (I := Quotient σ) (fun p => (hκ p).aux21) (eqEq21 w fun p => Quotient.mk (κ p))
    (eqEq_ne_zero h0 fun x x' hx => hsep x x' fun p => Quotient.exact (hx p)) (fun g z => ?_) S (fun p hp z a => ?_)
    hu (fun _ a => Quotient.mk σ a.out) (fun g a => ?_) y q
  · rw [halfPerimeter_eq_gt_eq, halfPerimeter_eq_gt_eq, ← Nat.card_eq_fintype_card] at key
    refine key.trans (G.eq52 (existsImp_eqEq w _ (fun p (z : Quotient (κ p) × Quotient σ) x =>
      z.1 = Quotient.mk (κ p) x ∧ (p = q → z.2 = Quotient.mk σ x)) (fun p z x x' hx hz => ?_) fun z => ?_) y)
    · have hx' := Quotient.exact hx
      refine ⟨hz.1.trans (Quotient.sound (le117 κ {q} σ p hx')), fun hp => (hz.2 hp).trans (Quotient.sound ?_)⟩
      have hle : fn137 κ {q} σ p ≤ σ := by simp [fn137, hp]
      exact hle hx'
    · rw [memOne_eq_gt_out w (singleton_nonempty u) (by simpa using h)]
      exact sum_congr rfl fun x _ => ite_eq_ite Iff.rfl
  · rw [eqEq21, eqEq21, ← Equiv.sum_comp (MulAction.toPerm g)]
    refine sum_congr rfl fun x _ => ?_
    rw [MulAction.toPerm_apply, hw]
    exact ite_eq_ite (forall_congr' fun p => by rw [← (hκ p).aux_eq_smul, Equiv.apply_eq_iff_eq])
  · congr 1
    refine Function.update_eq_self_iff.2 (Quotient.inductionOn₂ a (z p) fun x x' => Quotient.sound ?_)
    rw [hS p hp]
    trivial
  · induction a using Quotient.inductionOn
    rw [(hκ u).aux_eq_smul, out_eq h, out_eq h]
    rfl

theorem eqGt_add_union_sub (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0) (hκ : ∀ p, ImpSmulDef Γ (κ p))
    (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : ImpSmulDef Γ σ) (hσ' : ExistsSmulOmit Γ σ) {S : Finset P}
    (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ) (N : Finset P) :
    eqGtDefImpSetoid G w y κ + (fn269 y (N ∪ S) - fn269 y S) * fn190 σ ≤ eqGtDefImpSetoid G w y (fn137 κ N σ) := by
  induction N using Finset.induction_on with
  | empty => simp [empty_eq]
  | insert q N _ ih =>
    have step := eqGt_add_insert_sub G y (κ := fn137 κ N σ) hw h0 (ImpSmulDef.fn137 hκ hσ N)
      (fun x x' hx => hsep x x' fun p => le117 κ N σ p (hx p)) hσ hσ' (S := N ∪ S)
      (fun p hp => by rw [mem_union, not_or] at hp; simp [fn137, hp.1, hS p hp.2])
      (mem_union_right _ hu) ((le117 ..).trans h) q
    rw [insert_eq3, insert_union]
    linarith

end CoreLib.Networks.NSFn3
