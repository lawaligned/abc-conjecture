module

public import Arithmetic.CoreLib.Networks.ExtRecEqEq
public import Arithmetic.CoreLib.Networks.ExistsFintypeImpFintypeImp

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSEqImpEq

variable {A B ι κ : Type}

def EqPropDecidableEq (e : LabelledNetwork A) (ψ : A → ∀ l, e.X l) : Prop :=
  ∀ ω z, e.T ω z = haveI := Classical.propDecidable (z = ψ ω); if z = ψ ω then 1 else 0

theorem eqProp {e : LabelledNetwork A} {ψ : A → ∀ l, e.X l} (h1 : ∀ ω, e.T ω (ψ ω) = 1) (h0 : ∀ ω z, e.T ω z ≠ 0 → z = ψ ω) :
    EqPropDecidableEq e ψ := fun ω z => by
  split_ifs with h
  · rw [h, h1]
  · exact not_not.1 fun h6 => h (h0 ω z h6)

theorem EqPropDecidableEq.one_one {e : LabelledNetwork A} {ψ : A → ∀ l, e.X l} (h : EqPropDecidableEq e ψ) (ω : A) : e.T ω (ψ ω) = 1 :=
  (h ω _).trans (ite_eq_left rfl)

theorem EqPropDecidableEq.eq {e : LabelledNetwork A} {ψ : A → ∀ l, e.X l} (h : EqPropDecidableEq e ψ) {ω : A} {z} (hz : e.T ω z ≠ 0) : z = ψ ω :=
  not_not.1 fun h6 => hz ((h ω z).trans (ite_eq_right h6))

section tell
variable {e : LabelledNetwork A} {ψ : A → ∀ l, e.X l} {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)]
  (fn225 : ∀ p, A → M p) (q : Q → Plane)

def recEqGtTheoremEqProp (ψ : A → ∀ l, e.X l) (ω : A) : ∀ l, (e.eq18 M fn225 q).X l := Sum.rec (ψ ω) fun p => fn225 p ω

theorem EqPropDecidableEq.eq18 (h : EqPropDecidableEq e ψ) : EqPropDecidableEq (e.eq18 M fn225 q) (recEqGtTheoremEqProp M fn225 q ψ) := by
  refine eqProp (fun ω => (ite_eq_left fun _ => rfl).trans (h.one_one ω)) fun ω z hz => ?_
  have h1 : ∀ p, z (.inr p) = fn225 p ω := not_not.1 fun h6 => hz (ite_eq_right h6)
  have h2 := h.eq fun h0 => hz ((ite_eq_left h1).trans h0)
  funext l
  rcases l with l | p
  exacts [congrFun h2 l, h1 p]

theorem eq403 (ω : A) : (e.eq18 M fn225 q).fn149 (recEqGtTheoremEqProp M fn225 q ψ ω) = e.fn149 (ψ ω) :=
  congrArg (· + e.field7) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)
end tell

section fn170
variable [Fintype ι] {a : ι → LabelledNetwork A} {ψ : ∀ i, A → ∀ l, (a i).X l}

open Classical in
def recOneEq (a : ι → LabelledNetwork A) (ψ : ∀ i, A → ∀ l, (a i).X l) (s : ι × A) : ∀ l, (LabelledNetwork.fn170 a).X l :=
  Option.rec s.1 fun p => if p.1 = s.1 then some (ψ p.1 s.2 p.2) else none

theorem recOne_some_eq_some (i : ι) (ω : A) (l : (a i).L) : recOneEq a ψ (i, ω) (some ⟨i, l⟩) = some (ψ i ω l) :=
  ite_eq_left rfl

theorem recOne_some_eq_none {i j : ι} (h : j ≠ i) (ω : A) (l : (a j).L) : recOneEq a ψ (i, ω) (some ⟨j, l⟩) = none :=
  ite_eq_right h

theorem eqProp_recOne (h : ∀ i, EqPropDecidableEq (a i) (ψ i)) : EqPropDecidableEq (LabelledNetwork.fn170 a) (recOneEq a ψ) := by
  classical
  refine eqProp (fun ⟨i, ω⟩ => ?_) fun ⟨i, ω⟩ z hz => ?_
  · refine (ite_eq_left rfl).trans ((ite_eq_left fun j l hj => recOne_some_eq_none hj ω l).trans ?_)
    refine (sum_eq_single (ψ i ω) (fun x _ h6 => ?_) (by simp)).trans
      ((ite_eq_left fun l => recOne_some_eq_some i ω l).trans ((h i).one_one ω))
    exact ite_eq_right fun hx => h6 (funext fun l => Option.some.inj ((hx l).symm.trans (recOne_some_eq_some i ω l)))
  · have h1 : z none = i := not_not.1 fun h6 => hz (ite_eq_right h6)
    have x2 := fun h0 => hz ((ite_eq_left h1).trans h0)
    have h2 : ∀ j l, j ≠ i → z (some ⟨j, l⟩) = none := not_not.1 fun h6 => x2 (ite_eq_right h6)
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero fun h0 => x2 ((ite_eq_left h2).trans h0)
    have h3 : ∀ l, z (some ⟨i, l⟩) = some (x l) := not_not.1 fun h6 => hx (ite_eq_right h6)
    obtain rfl := (h i).eq fun h0 => hx ((ite_eq_left h3).trans h0)
    funext l
    rcases l with _ | ⟨j, l⟩
    · exact h1
    · by_cases hj : j = i
      · subst hj
        exact (h3 l).trans (recOne_some_eq_some j ω l).symm
      · exact (h2 j l hj).trans (recOne_some_eq_none hj ω l).symm

theorem recOne_eq (i : ι) (ω : A) : (LabelledNetwork.fn170 a).fn149 (recOneEq a ψ (i, ω)) = (a i).fn149 (ψ i ω) := by
  classical
  refine (add_zero _).trans ((Fintype.sum_option _).trans ((add_comm _ _).trans (congrArg (· + (a i).field7) ?_)))
  rw [Fintype.sum_sigma, sum_eq_single i (fun j _ hj => sum_eq_zero fun l _ => ?_) (by simp)]
  · exact sum_congr rfl fun l _ => congrArg (fun o : Option _ => o.elim 0 ((a i).wt l)) (recOne_some_eq_some i ω l)
  · exact congrArg (fun o : Option _ => o.elim 0 ((a j).wt l)) (recOne_some_eq_none hj ω l)

theorem eq_one_and_eq {i : ι} {ω : A} {s' : ι × A} {l : (a i).L}
    (h : recOneEq a ψ (i, ω) (some ⟨i, l⟩) = recOneEq a ψ s' (some ⟨i, l⟩)) : i = s'.1 ∧ ψ i ω l = ψ i s'.2 l := by
  obtain ⟨j, ω'⟩ := s'
  obtain rfl : i = j := not_not.1 fun h6 => by
    cases ((recOne_some_eq_some i ω l).symm.trans h).trans (recOne_some_eq_none h6 ω' l)
  exact ⟨rfl, Option.some.inj (((recOne_some_eq_some i ω l).symm.trans h).trans (recOne_some_eq_some i ω' l))⟩

theorem recOne_some_eq_recOne {a' : ι → LabelledNetwork A} {ψ' : ∀ i, A → ∀ l, (a' i).X l} {j : ι} {l : (a j).L} {l' : (a' j).L}
    (hl : ∀ ω ω', ψ' j ω l' = ψ' j ω' l' → ψ j ω l = ψ j ω' l) {s s' : ι × A}
    (h : recOneEq a' ψ' s (some ⟨j, l'⟩) = recOneEq a' ψ' s' (some ⟨j, l'⟩)) :
    recOneEq a ψ s (some ⟨j, l⟩) = recOneEq a ψ s' (some ⟨j, l⟩) := by
  obtain ⟨i, ω⟩ := s
  obtain ⟨i', ω'⟩ := s'
  by_cases hi : j = i
  · subst hi
    obtain ⟨rfl, h2⟩ : j = i' ∧ _ := eq_one_and_eq h
    exact (recOne_some_eq_some j ω l).trans ((congrArg some (hl _ _ h2)).trans (recOne_some_eq_some j ω' l).symm)
  · have hi' : j ≠ i' := by
      rintro rfl
      exact hi (eq_one_and_eq h.symm).1
    exact (recOne_some_eq_none hi ω l).trans (recOne_some_eq_none hi' ω' l).symm
end fn170

section link
variable [Fintype A] [Fintype B] (s : ℝ) {t : LabelledNetwork B} {u : LabelledNetwork A} {χ : B → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

def recOneTheorem (k : B → A → ℚ) (χ : B → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (σ : B × A) : ∀ v, (eqEqEq s t u k).X v :=
  Sum.rec (χ σ.1) (ψ σ.2)

theorem eqSum_eqEq_eq_gt (k : B → A → ℚ) (ht : EqPropDecidableEq t χ) (hu : EqPropDecidableEq u ψ) :
    EqSumEq (eqEqEq s t u k) (fun σ => k σ.1 σ.2) (recOneTheorem s k χ ψ) := fun z => by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun β _ => sum_congr rfl fun α _ => ?_
  split_ifs with h
  · subst h
    exact (congrArg₂ (k β α * · * ·) (ht.one_one β) (hu.one_one α)).trans (by ring)
  · by_contra h6
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h6
    refine h (funext ?_)
    rintro (v | v)
    exacts [congrFun (ht.eq (right_ne_zero_of_mul h1)) v, congrFun (hu.eq h2) v]

theorem eqEq_eq_add_eq (k : B → A → ℚ) (σ : B × A) :
    (eqEqEq s t u k).fn149 (recOneTheorem s k χ ψ σ) = t.fn149 (χ σ.1) + u.fn149 (ψ σ.2) :=
  (congrArg (· + (t.field7 + u.field7)) (Fintype.sum_sum_type _)).trans (add_add_add_comm _ _ _ _)
end link

section pair
variable [Fintype A] (s : ℝ) {t u : LabelledNetwork A} {χ : A → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

def recTheoremEqProp (χ : A → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (ω : A) : ∀ v, (paired s t u).X v := Sum.rec (χ ω) (ψ ω)

theorem eqSum_paired_eq_gt (ht : EqPropDecidableEq t χ) (hu : EqPropDecidableEq u ψ) : EqSumEq (paired s t u) (fun _ => 1) (recTheoremEqProp s χ ψ) := by
  classical
  have h := (eqSum_eqEq_eq_gt s (fun β α => if β = α then 1 else 0) ht hu).fn40 (f := fun ω : A => (ω, ω))
    (fun _ _ h => congrArg Prod.fst h) fun σ hσ => ite_eq_right fun h => hσ ⟨σ.1, Prod.ext rfl h⟩
  have hμ : ((fun σ : A × A => if σ.1 = σ.2 then (1 : ℚ) else 0) ∘ fun ω : A => (ω, ω)) = fun _ => 1 :=
    funext fun _ => ite_eq_left rfl
  rw [hμ] at h
  exact h

theorem paired_recTheorem_eq_add (ω : A) :
    (paired s t u).fn149 (recTheoremEqProp s χ ψ ω) = t.fn149 (χ ω) + u.fn149 (ψ ω) - s * Real.log (Fintype.card A) :=
  (eq_add4 _ _ _).trans (congrArg (· + _) (eqEq_eq_add_eq s _ (ω, ω)))
end pair

section eqGt20
variable [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) {b : κ → LabelledNetwork A} {a : ι → LabelledNetwork A} (m : Matrix κ ι ℚ)
  {χ : ∀ k, A → ∀ l, (b k).X l} {ψ : ∀ i, A → ∀ l, (a i).X l}

def recRecOneOne (χ : ∀ k, A → ∀ l, (b k).X l) (ψ : ∀ i, A → ∀ l, (a i).X l) (σ : (κ × ι) × A) :
    ∀ v, (eqGt20 s b a m).X v := Sum.rec (recOneEq b χ (σ.1.1, σ.2)) (recOneEq a ψ (σ.1.2, σ.2))

theorem eqSum_eqGt_eq_gt (hb : ∀ k, EqPropDecidableEq (b k) (χ k)) (ha : ∀ i, EqPropDecidableEq (a i) (ψ i)) :
    EqSumEq (eqGt20 s b a m) (fun σ => m σ.1.1 σ.1.2) (recRecOneOne s m χ ψ) := by
  classical
  have h := (eqSum_eqEq_eq_gt s (fun β α => if β.2 = α.2 then m β.1 α.1 else 0) (eqProp_recOne hb) (eqProp_recOne ha)).fn40
    (f := fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2)))
    (fun _ _ h => by simp only [Prod.ext_iff] at h ⊢; exact ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩)
    fun σ hσ => ite_eq_right fun h => hσ ⟨((σ.1.1, σ.2.1), σ.1.2), Prod.ext rfl (Prod.ext rfl h)⟩
  have hμ : ((fun σ : (κ × A) × ι × A => if σ.1.2 = σ.2.2 then m σ.1.1 σ.2.1 else 0) ∘
      fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2))) = fun σ => m σ.1.1 σ.1.2 :=
    funext fun _ => ite_eq_left rfl
  rw [hμ] at h
  exact h

theorem eqGt_eq_add_eq (σ : (κ × ι) × A) : (eqGt20 s b a m).fn149 (recRecOneOne s m χ ψ σ) =
    (b σ.1.1).fn149 (χ _ σ.2) + (a σ.1.2).fn149 (ψ _ σ.2) - s * Real.log (Fintype.card A) := by
  rw [← recOne_eq (ψ := χ), ← recOne_eq (ψ := ψ)]
  exact (eq_add4 _ _ _).trans (congrArg (· + _) (eqEq_eq_add_eq s _ ((σ.1.1, σ.2), (σ.1.2, σ.2))))

theorem eqImp_eqGt_recRec_eq {M : Type} {fn225 : A → M} {p : Plane}
    (h : ∀ i, ∃ l, (a i).d l = p ∧ ∀ ω ω', ψ i ω l = ψ i ω' l → fn225 ω = fn225 ω') :
    EqImpEq2 (eqGt20 s b a m) (recRecOneOne s m χ ψ) p fun σ => (σ.1.2, fn225 σ.2) := fun σ σ' hσ => by
  obtain ⟨l, hl, h8⟩ := h σ.1.2
  obtain ⟨h1, h2⟩ := eq_one_and_eq (hσ (.inr (some ⟨σ.1.2, l⟩)) hl)
  exact Prod.ext h1 (h8 _ _ h2)

theorem eqImp_eqGt_recRec_add {M : Type} {fn225 : A → M} {p : Plane}
    (h : ∀ k, ∃ l, (b k).d l = p ∧ ∀ ω ω', χ k ω l = χ k ω' l → fn225 ω = fn225 ω') :
    EqImpEq2 (eqGt20 s b a m) (recRecOneOne s m χ ψ) (p + !₂[0, s]) fun σ => (σ.1.1, fn225 σ.2) := fun σ σ' hσ => by
  obtain ⟨l, hl, h8⟩ := h σ.1.1
  obtain ⟨h1, h2⟩ := eq_one_and_eq (hσ (.inl (some ⟨σ.1.1, l⟩)) (congrArg (· + _) hl))
  exact Prod.ext h1 (h8 _ _ h2)
end eqGt20

end CoreLib.Networks.NSEqImpEq
