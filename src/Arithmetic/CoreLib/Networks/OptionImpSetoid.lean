module

public import Arithmetic.CoreLib.Networks.CatEqGtOne
public import Arithmetic.CoreLib.Networks.BoolAbbrevFinset

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace CoreLib.Networks.NSFinsetInlFalse
variable {ρ κ Ω Ω' M : Type} {E : Finset ℝ}

abbrev OptionImpSetoid (κ : Type) (E : Finset ℝ) (Ω : Type) : Type := Option (κ × E) → Setoid Ω

def absNoneEq2 : Option (κ × E) → BoolAbbrevFinset E
  | none => .inl true
  | some q => .inr q.2

def absInlFalseEqGt (R : OptionImpSetoid κ E Ω) (i : κ) : BoolAbbrevFinset E → Setoid Ω
  | .inl false => ⊥
  | .inl true => R none
  | .inr e => R (some (i, e))

def fn248 (r : ρ) (i : κ) : BoolAbbrevFinset E → κ ⊕ ρ
  | .inl true => .inr r
  | _ => .inl i

def eqGtOneAndMem (R : OptionImpSetoid κ E Ω) (S : Finset (BoolAbbrevFinset E)) (M : Type) : OptionImpSetoid κ E (Ω × M) := fun q =>
  ⟨fun a b => R q a.1 b.1 ∧ (absNoneEq2 q ∈ S → a.2 = b.2), fun _ => ⟨(R q).refl' _, fun _ => rfl⟩,
    fun h => ⟨(R q).symm' h.1, fun hq => (h.2 hq).symm⟩,
    fun h h' => ⟨(R q).trans' h.1 h'.1, fun hq => (h.2 hq).trans (h'.2 hq)⟩⟩

theorem eqGt_iff_one_and {R : OptionImpSetoid κ E Ω} {S : Finset (BoolAbbrevFinset E)} {q} {a b : Ω × M} :
    eqGtOneAndMem R S M q a b ↔ R q a.1 b.1 ∧ (absNoneEq2 q ∈ S → a.2 = b.2) := Iff.rfl

theorem absInl_eqGt_iff_absInl {R : OptionImpSetoid κ E Ω} {S : Finset (BoolAbbrevFinset E)} (ho : .inl false ∈ S) (i : κ) (p : BoolAbbrevFinset E)
    (a b : Ω × M) : absInlFalseEqGt (eqGtOneAndMem R S M) i p a b ↔ absInlFalseEqGt R i p a.1 b.1 ∧ (p ∈ S → a.2 = b.2) := by
  rcases p with (_ | _) | _
  · exact Prod.ext_iff.trans (and_congr_right fun _ => ⟨fun h _ => h, fun h => h ho⟩)
  · rfl
  · rfl

structure Struct51 (ρ κ : Type) (E : Finset ℝ) : Type 1 where
  φ : ImpFintypeImp (BoolAbbrevFinset E)
  v : Matrix ρ κ ℤ
  P : Struct28 (BoolAbbrevFinset E)
  fn135 : P.X → ℝ
  ne : (∃ r i, v r i ≠ 0) ∨ ∃ u, P.c u ≠ 0

namespace Struct51
variable (C : Struct51 ρ κ E)

def eqGt7 (R : OptionImpSetoid κ E Ω) : (ρ × κ × Ω) ⊕ C.P.U → BoolAbbrevFinset E → ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  | .inl (r, i, ω), p => .inl (fn248 r i p, {ω' | absInlFalseEqGt R i p ω ω'})
  | .inr u, p => .inr (C.P.l u p)

theorem eqGt_inl_eq_eqGt (R : OptionImpSetoid κ E Ω) (r r' : ρ) (i i' : κ) (ω ω' : Ω) (p : BoolAbbrevFinset E) :
    C.eqGt7 R (.inl (r, i, ω)) p = C.eqGt7 R (.inl (r', i', ω')) p ↔
      fn248 r i p = fn248 r' i' p ∧ absInlFalseEqGt R i p ω ω' := by
  have h6 (Y : Setoid Ω) : {a | Y ω a} = {a | Y ω' a} ↔ Y ω ω' :=
    ⟨fun h => (Set.ext_iff.1 h ω').2 (Y.refl' _),
      fun h => Set.ext fun _ => ⟨fun h' => Y.trans' (Y.symm' h) h', fun h' => Y.trans' h h'⟩⟩
  simp only [eqGt7, Sum.inl.injEq, Prod.mk.injEq]
  refine and_congr_right fun h => ?_
  have hs : absInlFalseEqGt R i' p = absInlFalseEqGt R i p := by
    rcases p with (_ | _) | _
    · rfl
    · rfl
    · rw [show i = i' from Sum.inl.inj h]
  rw [hs, h6]

theorem injective_eqGt2 (R : OptionImpSetoid κ E Ω) : Function.Injective (C.eqGt7 R) := by
  rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') h
  · obtain ⟨h1, h2⟩ := (C.eqGt_inl_eq_eqGt R ..).1 (congrFun h (.inl false))
    obtain ⟨h3, -⟩ := (C.eqGt_inl_eq_eqGt R ..).1 (congrFun h (.inl true))
    rw [show i = i' from Sum.inl.inj h1, show ω = ω' from h2, show r = r' from Sum.inr.inj h3]
  · cases congrFun h (.inl false)
  · cases congrFun h (.inl false)
  · rw [C.P.inj (funext fun p => Sum.inr.inj (congrFun h p))]

variable [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω']

def eq44 (R : OptionImpSetoid κ E Ω) : Struct28 (BoolAbbrevFinset E) where
  U := (ρ × κ × Ω) ⊕ C.P.U
  X := ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  c := Sum.elim (fun u => C.v u.1 u.2.1) C.P.c
  l := C.eqGt7 R
  inj := C.injective_eqGt2 R

def wt (R : OptionImpSetoid κ E Ω) (β : κ → ℝ) : (C.eq44 R).X → ℝ := Sum.elim (fun a => Sum.elim β 0 a.1) C.fn135

def fn247 (R : OptionImpSetoid κ E Ω) (β : κ → ℝ) : ℝ := (C.eq44 R).val C.φ (.inl false) (C.wt R β)

theorem ne_zero9 [Nonempty Ω] (R : OptionImpSetoid κ E Ω) : ∃ u, (C.eq44 R).c u ≠ 0 := by
  rcases C.ne with ⟨r, i, h⟩ | ⟨u, h⟩
  · exact ⟨.inl (r, i, Classical.arbitrary Ω), Int.cast_ne_zero.2 h⟩
  · exact ⟨.inr u, h⟩

theorem le_add15 [Nonempty Ω] (R : OptionImpSetoid κ E Ω) {β β' : κ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, β i ≤ β' i + c) :
    C.fn247 R β ≤ C.fn247 R β' + c := by
  refine Struct28.le_add11 _ _ (C.ne_zero9 R) ?_
  rintro (⟨r, i, ω⟩ | u)
  · exact h i
  · exact le_add_of_nonneg_right hc

theorem le207 [Nonempty Ω'] {R' : OptionImpSetoid κ E Ω'} {R : OptionImpSetoid κ E Ω} (e : Ω' → Ω) (he : Function.Injective e)
    (h : ∀ q a b, R q (e a) (e b) → R' q a b) (β : κ → ℝ) : C.fn247 R' β ≤ C.fn247 R β := by
  refine Struct28.le28 (N := C.eq44 R) (N' := C.eq44 R') _ _ (Sum.map (fun u => (u.1, u.2.1, e u.2.2)) id)
    ?_ ?_ ?_ (C.ne_zero9 R') ?_
  · rintro (_ | _) <;> rfl
  · rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') p hp
    · obtain ⟨h1, h2⟩ := (C.eqGt_inl_eq_eqGt R ..).1 hp
      refine (C.eqGt_inl_eq_eqGt R' ..).2 ⟨h1, ?_⟩
      rcases p with (_ | _) | _
      exacts [he h2, h _ _ _ h2, h _ _ _ h2]
    · cases hp
    · cases hp
    · exact congrArg Sum.inr (Sum.inr.inj hp)
  · rintro (⟨r, i, ω⟩ | u) hu
    · obtain ⟨⟨r', i', ω'⟩ | u', h'⟩ := hu (.inl false)
      · obtain rfl : e ω' = ω := ((C.eqGt_inl_eq_eqGt R ..).1 h').2
        exact ⟨.inl (r, i, ω'), rfl⟩
      · cases h'
    · exact ⟨.inr u, rfl⟩
  · rintro (_ | _) <;> exact le_rfl

theorem eq248 [Nonempty Ω'] {R' : OptionImpSetoid κ E Ω'} {R : OptionImpSetoid κ E Ω} (e : Ω' ≃ Ω)
    (h : ∀ q a b, R q (e a) (e b) ↔ R' q a b) (β : κ → ℝ) : C.fn247 R' β = C.fn247 R β :=
  have : Nonempty Ω := ⟨e (Classical.arbitrary Ω')⟩
  le_antisymm (C.le207 e e.injective (fun q a b => (h q a b).1) β)
    (C.le207 e.symm e.symm.injective (fun q a b h' => by simpa using (h q _ _).2 h') β)

theorem eqGt_eq_gt_add_mul_log_card [Nonempty Ω] [Fintype M] [Nonempty M] (R : OptionImpSetoid κ E Ω) {S : Finset (BoolAbbrevFinset E)} (ho : .inl false ∈ S)
    (β : κ → ℝ) : C.fn247 (eqGtOneAndMem R S M) β = C.fn247 R fun i => β i + C.φ.g S * Real.log (Fintype.card M) := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have h1 := Struct28.cat_eq_gt_one (N := C.eq44 R) (b := Sum.isLeft) C.φ ho m₀ (by rintro (_ | _) _ <;> rfl) (C.ne_zero9 R)
    (C.wt R β)
  refine Eq.trans ?_ (h1.trans (le_antisymm ?_ ?_))
  · refine Struct28.eq105 (N := (C.eq44 R).cat Sum.isLeft ho m₀) (N' := C.eq44 (eqGtOneAndMem R S M)) _ _
      (Sum.elim (fun u => ⟨(.inl (u.1, u.2.1, u.2.2.1), u.2.2.2), .inl rfl⟩) fun u => ⟨(.inr u, m₀), .inr rfl⟩)
      ?_ ?_ ?_ (C.ne_zero9 _) ?_
    · rintro ⟨⟨⟨r, i, ω⟩ | u, m⟩, h⟩
      · exact ⟨.inl (r, i, ω, m), rfl⟩
      · obtain rfl : m = m₀ := h.resolve_left Bool.false_ne_true
        exact ⟨.inr u, rfl⟩
    · rintro (_ | _) <;> rfl
    · rintro (⟨r, i, ω, m⟩ | u) (⟨r', i', ω', m'⟩ | u') p
      · refine Prod.ext_iff.trans (((C.eqGt_inl_eq_eqGt R ..).and Iff.rfl).trans
          (Iff.trans ?_ (C.eqGt_inl_eq_eqGt (eqGtOneAndMem R S M) ..).symm))
        rw [absInl_eqGt_iff_absInl ho, and_assoc]
        by_cases hp : p ∈ S <;> simp [Struct28.cat, hp]
      · exact ⟨fun h => (by cases congrArg Prod.fst h), fun h => by cases h⟩
      · exact ⟨fun h => (by cases congrArg Prod.fst h), fun h => by cases h⟩
      · exact ⟨fun h => congrArg Sum.inr (Sum.inr.inj (congrArg Prod.fst h)),
          fun h => Prod.ext (congrArg Sum.inr (Sum.inr.inj h)) rfl⟩
    · rintro (_ | _) <;> rfl
  all_goals
    refine (Struct28.le_add11 _ _ (C.ne_zero9 R) (c := 0) ?_).trans_eq (add_zero _)
    rintro (_ | _) <;> simp [eq44, wt, eqGt7, fn248]

theorem eq_gt_add_sum [Nonempty Ω] (R : OptionImpSetoid κ E Ω) {q : ℕ} (n : Fin q → ℕ) (hn : ∀ k, 0 < n k)
    (S : Fin q → Finset (BoolAbbrevFinset E)) (ho : ∀ k, .inl false ∈ S k) {R' : OptionImpSetoid κ E (Ω × ∀ k, Fin (n k))}
    (h : ∀ p a b, R' p a b ↔ R p a.1 b.1 ∧ ∀ k, absNoneEq2 p ∈ S k → a.2 k = b.2 k) (β : κ → ℝ) :
    C.fn247 R' β = C.fn247 R fun i => β i + ∑ k, C.φ.g (S k) * Real.log (n k) := by
  induction q generalizing Ω β with
  | zero =>
    simp only [univ_eq_empty, sum_empty, add_zero]
    exact C.eq248 (Equiv.prodUnique _ _) (fun p a b => by simp [h]) β
  | succ q ih =>
    have h0 : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    have hq : Nonempty (∀ k : Fin q, Fin (n k.succ)) := ⟨fun k => ⟨0, hn _⟩⟩
    let e : (Ω × Fin (n 0)) × (∀ k : Fin q, Fin (n k.succ)) ≃ Ω × ∀ k, Fin (n k) :=
      (Equiv.prodAssoc ..).trans ((Equiv.refl Ω).prodCongr (Fin.consEquiv fun k => Fin (n k)))
    rw [← C.eq248 (R' := fun p => (R' p).comap e) e (fun _ _ _ => Iff.rfl),
      ih (eqGtOneAndMem R (S 0) (Fin (n 0))) (fun k => n k.succ) (fun k => hn _) (fun k => S k.succ) (fun k => ho _)
        fun p a b => (h p _ _).trans (by simp [e, eqGt_iff_one_and, Fin.forall_fin_succ, and_assoc]),
      C.eqGt_eq_gt_add_mul_log_card R (ho 0)]
    congr 1
    funext i
    rw [Fin.sum_univ_succ, Fintype.card_fin]
    ring

end Struct51
end CoreLib.Networks.NSFinsetInlFalse
