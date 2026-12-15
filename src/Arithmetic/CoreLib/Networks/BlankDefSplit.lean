module

public import Arithmetic.CoreLib.Networks.Lemmas11

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NS

section tot
variable (a : Network) {M : Type} [Fintype M] (v₀ : a.V)

theorem eq395 {Q : Type} [Fintype Q] [DecidableEq Q] (c : a.X v₀ → M) (q : Q → Plane) (z) :
    (a.eq60 v₀ c q).fn149 z = a.fn149 fun v => z (.inl v) := by
  have : (a.eq60 v₀ c q).fn149 z = (∑ v, a.wt v (z (.inl v)) + ∑ _p : Q, 0) + a.field7 :=
    congrArg (· + a.field7) (Fintype.sum_sum_type _)
  simpa [Network.fn149] using this

theorem eqGt_eq_add (g : a.X v₀ → ℝ) (x) : (a.eqGtAddEqZero v₀ g).fn149 x = a.fn149 x + g (x v₀) := by
  have : (a.eqGtAddEqZero v₀ g).fn149 x = ∑ v : a.V, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.field7 := by
    congr!
  rw [this, sum_add_distrib, Finset.sum_dite_eq']
  simp only [mem_univ, ite_true, Network.fn149]
  ring

theorem eqRec_eq_gt_inl_add_inl_field (c : a.X v₀ → M) (Y : M → Network) (z) : (a.eqRecEq v₀ c Y).fn149 z =
    a.fn149 (fun v => z (.inl v)) + (Y (c (z (.inl v₀)))).field7 +
      ∑ m, ∑ v, Option.elim (z (.inr ⟨m, v⟩)) 0 ((Y m).wt v) := by
  have : (a.eqRecEq v₀ c Y).fn149 z =
      (∑ v : a.V, (a.wt v (z (.inl v)) + if h : v = v₀ then (Y (c (h ▸ z (.inl v)))).field7 else 0) +
        ∑ p : Σ m, (Y m).V, Option.elim (z (.inr p)) 0 ((Y p.1).wt p.2)) + a.field7 := by
    refine (congrArg (· + a.field7) (Fintype.sum_sum_type _)).trans ?_
    congr!
  rw [this, sum_add_distrib, Finset.sum_dite_eq', Fintype.sum_sigma]
  simp only [mem_univ, ite_true, Network.fn149]
  ring
end tot

def triv : Network := Network.twistBy (V := Empty) Unit Empty.elim

theorem eq_one8 (x) : triv.T x = 1 := by simp [triv, Network.twistBy]

theorem ne_zero8 : triv.T ≠ 0 := fun h => one_ne_zero ((eq_one8 fun u : Empty => u.elim).symm.trans (congrFun h _))

namespace Struct50
variable {H : ImpImp} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def eqGt17 (H : ImpImp) (K : Type) [Fintype K] : Struct50 H K where
  O := Unit
  Z := K
  T _ b k x := if b = k ∧ x = H.blank then 1 else 0
  w _ := 0

variable (P : Struct50 H K') (Z : Struct50 H K) (h s : ℝ)

def eq35 : Bool → Network := Bool.rec triv (P.eqRecEqZ h h)

def eqGt18 : Network := ((eqGt17 H K ⊞ Z).eqRecEqZ h s).eqRecEq .o (fn225 (eqGt17 H K) Z h s .o) (eq35 P h)

def eqEqDefRecRec : Network := ((P.eqEq7 K ⊞ Z).eqRecEqZ h s).eq60 .o (fn225 (P.eqEq7 K) Z h s .o) H.d

def recRecDefDef (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (k : K) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, (eqEqDefRecRec P Z h s).X v := Sum.rec (NS3.recDefEqGt a b k x) β

def recRecDefEq (a : Unit ⊕ Z.O) (b : K ⊕ Z.Z) (k : K) (x : ∀ l, H.X l) (y : ∀ v, Option ((P.eqRecEqZ h h).X v)) :
    ∀ v, (eqGt18 P Z h s).X v :=
  Sum.rec (NS3.recDefEqGt a b k x) fun p => match p with
    | ⟨false, e⟩ => e.elim
    | ⟨true, v⟩ => y v

theorem eq_recRec3 (x : ∀ v, (eqEqDefRecRec P Z h s).X v) : ∃ a b k y β, x = recRecDefDef P Z h s a b k y β :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.fn99 l)), fun l => x (.inr l), by
    funext v; rcases v with (_ | _ | _ | _) | _ <;> rfl⟩

theorem eq_recRec (x : ∀ v, (eqGt18 P Z h s).X v) : ∃ a b k x' y, x = recRecDefEq P Z h s a b k x' y :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.fn99 l)), fun v => x (.inr ⟨true, v⟩), by
    funext v
    rcases v with (_ | _ | _ | _) | ⟨_ | _, v⟩
    exacts [rfl, rfl, rfl, rfl, v.elim, rfl]⟩

def recGetLeft?Map (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, Option ((P.eqRecEqZ h h).X v) :=
  NS3.rec a.getLeft? (b.getLeft?.map (·.1.1)) (b.getLeft?.map (·.1.2)) fun l => if β l then some (x l) else none

def blankDefSplit (x : ∀ l, H.X l) (β : H.L → Bool) : ∀ l, H.X l := fun l => if β l then H.blank l else x l

def split (x : ∀ v, (eqEqDefRecRec P Z h s).X v) : ∀ v, (eqGt18 P Z h s).X v :=
  recRecDefEq P Z h s (Sum.map (fun _ => ()) id (x (.inl .o))) (Sum.map (·.2) id (x (.inl .z))) (x (.inl .t))
    (blankDefSplit (fun l => x (.inl (.fn99 l))) fun l => x (.inr l))
    (recGetLeft?Map P Z h (x (.inl .o)) (x (.inl .z)) (fun l => x (.inl (.fn99 l))) fun l => x (.inr l))

theorem split_recRec_eq_recRec (a b k x β) : split P Z h s (recRecDefDef P Z h s a b k x β) =
    recRecDefEq P Z h s (a.map (fun _ => ()) id) (b.map (·.2) id) k (blankDefSplit x β) (recGetLeft?Map P Z h a b x β) := rfl

theorem loc_eqEq_eqGt_split : Loc (eqEqDefRecRec P Z h s) (eqGt18 P Z h s) (split P Z h s) := by
  rintro ((_ | _ | _ | l) | ⟨_ | _, v⟩) x₁ x₂ e
  · exact congrArg (Sum.map (fun _ => ()) id) (e (.inl .o) rfl)
  · exact congrArg (Sum.map Prod.snd id) (e (.inl .z) rfl)
  · exact e (.inl .t) rfl
  · exact congrArg₂ (fun (β : Bool) (x : H.X l) => if β then H.blank l else x) (e (.inr l) rfl)
      (e (.inl (.fn99 l)) rfl)
  · exact v.elim
  · rcases v with _ | _ | _ | l
    · exact congrArg Sum.getLeft? (e (.inl .o) rfl)
    · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.1)) (e (.inl .z) rfl)
    · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.2)) (e (.inl .z) rfl)
    · exact congrArg₂ (fun (β : Bool) (x : H.X l) => if β then some x else none) (e (.inr l) rfl)
        (e (.inl (.fn99 l)) rfl)

theorem injective_split : Function.Injective (split P Z h s) := by
  intro x x' e
  obtain ⟨a, b, k, x, β, rfl⟩ := eq_recRec3 P Z h s x
  obtain ⟨a', b', k', x', β', rfl⟩ := eq_recRec3 P Z h s x'
  have a1 : a.map (fun _ => ()) id = a'.map (fun _ => ()) id := congrFun e (.inl .o)
  have a2 : a.getLeft? = a'.getLeft? := congrFun e (.inr ⟨true, .o⟩)
  have mulPowLe2 : b.map (·.2) id = b'.map (·.2) id := congrFun e (.inl .z)
  have mulPow2 : b.getLeft?.map (·.1.1) = b'.getLeft?.map (·.1.1) := congrFun e (.inr ⟨true, .z⟩)
  have cardFinPowLePow : b.getLeft?.map (·.1.2) = b'.getLeft?.map (·.1.2) := congrFun e (.inr ⟨true, .t⟩)
  have h6 : k = k' := congrFun e (.inl .t)
  have x1 : ∀ l, β l = β' l ∧ x l = x' l := fun l => by
    have e1 : (if β l then H.blank l else x l) = if β' l then H.blank l else x' l := congrFun e (.inl (.fn99 l))
    have e2 : (if β l then some (x l) else none) = if β' l then some (x' l) else none :=
      congrFun e (.inr ⟨true, .fn99 l⟩)
    cases h1 : β l <;> cases h2 : β' l <;> simp_all
  obtain rfl : a = a' := by rcases a with a | a <;> rcases a' with a' | a' <;> simp_all
  obtain rfl : b = b' := by
    rcases b with ⟨⟨_, _⟩, _⟩ | b <;> rcases b' with ⟨⟨_, _⟩, _⟩ | b' <;> simp_all
  obtain rfl : β = β' := funext fun l => (x1 l).1
  obtain rfl : x = x' := funext fun l => (x1 l).2
  rw [h6]

open Classical in
theorem eqEq_recRec_eq_isLeft (a b k x β) : (eqEqDefRecRec P Z h s).T (recRecDefDef P Z h s a b k x β) =
    if ∀ l, β l = a.isLeft then (P.eqEq7 K ⊞ Z).T a b k x else 0 := by
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl

theorem impEq_eq_gt_true {a b k x y a' b' k' x'} (hy : ∀ v, y v = some (NS3.recDefEqGt a' b' k' x' v)) :
    Network.impEqNoneSum (X := fun m => (eq35 P h m).X) true (eq35 P h true).T (fun p => recRecDefEq P Z h s a b k x y (.inr p)) =
      P.T a' b' k' x' :=
  impEq_eq_eq (X := fun m => (eq35 P h m).X) (i := true) (x := NS3.recDefEqGt a' b' k' x')
    (by rintro (_ | _) l hj; exacts [l.elim, absurd rfl hj]) hy

theorem impEq_eq_gt_false {a b k x y} (hy : ∀ v, y v = none) :
    Network.impEqNoneSum (X := fun m => (eq35 P h m).X) false (eq35 P h false).T (fun p => recRecDefEq P Z h s a b k x y (.inr p)) = 1 :=
  (impEq_eq_eq (x := fun e : Empty => e.elim) (by rintro (_ | _) l hj; exacts [absurd rfl hj, hy l])
    fun e : Empty => e.elim).trans (eq_one8 _)

theorem eqGt_recRec_eq_eqGt_mul_impEq_eq (a b k x y) : (eqGt18 P Z h s).T (recRecDefEq P Z h s a b k x y) = (eqGt17 H K ⊞ Z).T a b k x *
    Network.impEqNoneSum (X := fun m => (eq35 P h m).X) a.isLeft (eq35 P h a.isLeft).T fun p => recRecDefEq P Z h s a b k x y (.inr p) :=
  rfl

theorem eq_inl_and_eq {a b k x y} (hx : (eqGt18 P Z h s).T (recRecDefEq P Z h s a b k x y) ≠ 0) :
    (a = .inl () ∧ b = .inl k ∧ x = H.blank ∧ ∃ a' b' k' x', ∀ v, y v = some (NS3.recDefEqGt a' b' k' x' v)) ∨
      (∃ a' b', a = .inr a' ∧ b = .inr b' ∧ ∀ v, y v = none) := by
  classical
  rw [eqGt_recRec_eq_eqGt_mul_impEq_eq] at hx
  have h1 := left_ne_zero_of_mul hx
  have h2 := ne_imp_eq_none (right_ne_zero_of_mul hx)
  rcases a with a | a <;> rcases b with b | b
  · obtain ⟨rfl, rfl⟩ := (ite_ne_right_iff.1 h1).1
    obtain ⟨-, y', hy, -⟩ := h2
    obtain ⟨a', b', k', x', rfl⟩ := NS3.eq_recDef y'
    exact .inl ⟨rfl, rfl, rfl, a', b', k', x', hy⟩
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact .inr ⟨a, b, rfl, rfl, fun v => h2.1 true v (by simp)⟩

theorem split_recRec_inl_eq (a b k' k x) : split P Z h s (recRecDefDef P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
    recRecDefEq P Z h s (.inl ()) (.inl k) k H.blank fun v => some (NS3.recDefEqGt a b k' x v) := by
  rw [split_recRec_eq_recRec]
  congr 1
  funext v
  cases v <;> rfl

theorem split_recRec_inr_eq (a b k x) : split P Z h s (recRecDefDef P Z h s (.inr a) (.inr b) k x fun _ => false) =
    recRecDefEq P Z h s (.inr a) (.inr b) k x fun _ => none := by
  rw [split_recRec_eq_recRec]
  congr 1
  funext v
  cases v <;> rfl

theorem exists_eq_split_recRec (x) (hx : (eqGt18 P Z h s).T x ≠ 0) : (∃ a b k' k y,
    x = split P Z h s (recRecDefDef P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true)) ∨
      ∃ a b k y, x = split P Z h s (recRecDefDef P Z h s (.inr a) (.inr b) k y fun _ => false) := by
  obtain ⟨a, b, k, x, y, rfl⟩ := eq_recRec P Z h s x
  rcases eq_inl_and_eq P Z h s hx with ⟨rfl, rfl, rfl, a', b', k', x', hy⟩ | ⟨a', b', rfl, rfl, hy⟩
  · exact .inl ⟨a', b', k', k, x', by rw [split_recRec_inl_eq, funext hy]⟩
  · exact .inr ⟨a', b', k, x, by rw [split_recRec_inr_eq, funext hy]⟩

theorem exists_eq_recRec_inl (x) (hx : (eqEqDefRecRec P Z h s).T x ≠ 0) :
    (∃ a b k' k y, x = recRecDefDef P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true) ∨
      ∃ a b k y, x = recRecDefDef P Z h s (.inr a) (.inr b) k y fun _ => false := by
  classical
  obtain ⟨a, b, k, x, β, rfl⟩ := eq_recRec3 P Z h s x
  rw [eqEq_recRec_eq_isLeft] at hx
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hx
  obtain rfl : β = fun _ => a.isLeft := funext h1
  rcases a with a | a <;> rcases b with ⟨⟨b, k'⟩, k''⟩ | b
  · obtain rfl : k'' = k := (ite_ne_right_iff.1 h2).1
    exact .inl ⟨_, _, _, _, _, rfl⟩
  · exact absurd rfl h2
  · exact absurd rfl h2
  · exact .inr ⟨_, _, _, _, rfl⟩

theorem eqEq_recRec_inl_eq (a b k' k x) : (eqEqDefRecRec P Z h s).T (recRecDefDef P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
    (eqGt18 P Z h s).T (split P Z h s (recRecDefDef P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true)) := by
  rw [split_recRec_inl_eq, eqGt_recRec_eq_eqGt_mul_impEq_eq, eqEq_recRec_eq_isLeft]
  exact Eq.trans (by simp) (congrArg _ (impEq_eq_gt_true P Z h s fun _ => rfl).symm)

theorem eqEq_recRec_inr_eq (a b k x) : (eqEqDefRecRec P Z h s).T (recRecDefDef P Z h s (.inr a) (.inr b) k x fun _ => false) =
    (eqGt18 P Z h s).T (split P Z h s (recRecDefDef P Z h s (.inr a) (.inr b) k x fun _ => false)) := by
  rw [split_recRec_inr_eq, eqGt_recRec_eq_eqGt_mul_impEq_eq, eqEq_recRec_eq_isLeft]
  exact Eq.trans (by simp) (congrArg _ (impEq_eq_gt_false P Z h s fun _ => rfl).symm)

theorem eqEq_eq_eqGt_split (x) : (eqEqDefRecRec P Z h s).T x = (eqGt18 P Z h s).T (split P Z h s x) := by
  by_cases h1 : (eqEqDefRecRec P Z h s).T x = 0
  · by_contra h6
    rcases exists_eq_split_recRec P Z h s _ fun h2 => h6 (h1.trans h2.symm) with ⟨a, b, k', k, y, e⟩ | ⟨a, b, k, y, e⟩
    · exact h6 (injective_split P Z h s e ▸ eqEq_recRec_inl_eq P Z h s a b k' k y)
    · exact h6 (injective_split P Z h s e ▸ eqEq_recRec_inr_eq P Z h s a b k y)
  · rcases exists_eq_recRec_inl P Z h s x h1 with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
    exacts [eqEq_recRec_inl_eq P Z h s a b k' k y, eqEq_recRec_inr_eq P Z h s a b k y]

theorem eqGt_recRec_eq_eqGt (a b k x y) : (eqGt18 P Z h s).fn149 (recRecDefEq P Z h s a b k x y) =
    (eqGt17 H K ⊞ Z).w a + ∑ l, H.wt l (x l) + ∑ v, (y v).elim 0 ((P.eqRecEqZ h h).wt v) := by
  have h0 : ∀ m, (eq35 P h m).field7 = 0 := by rintro (_ | _) <;> rfl
  refine (eqRec_eq_gt_inl_add_inl_field _ _ _ _ _).trans ?_
  rw [h0, add_zero, Fintype.sum_bool, ← eqRec_recDef_eq_add (eqGt17 H K ⊞ Z) h s a b k x]
  congr 1
  exact add_eq_left.2 (Fintype.sum_empty (ι := Empty) _)

theorem eqEq_eq_eqGt_split2 (x) (hx : (eqEqDefRecRec P Z h s).T x ≠ 0) : (eqEqDefRecRec P Z h s).fn149 x = (eqGt18 P Z h s).fn149 (split P Z h s x) := by
  refine (eq395 _ _ _ _ _).trans ?_
  rcases exists_eq_recRec_inl P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  · rw [split_recRec_inl_eq, eqGt_recRec_eq_eqGt]
    refine (eqRec_recDef_eq_add (P.eqEq7 K ⊞ Z) h s _ _ _ _).trans ?_
    have := eqRec_recDef_eq_add P h h a b k' y
    simp only [Network.fn149, add_zero] at this
    simp [H.blankEqZero, this]
  · rw [split_recRec_inr_eq, eqGt_recRec_eq_eqGt]
    refine (eqRec_recDef_eq_add (P.eqEq7 K ⊞ Z) h s _ _ _ _).trans ?_
    simp

theorem eqEq_eqGt_and_eqGt : (eqEqDefRecRec P Z h s).Eq16 (eqGt18 P Z h s) ∧ (eqGt18 P Z h s).Eq16 (eqEqDefRecRec P Z h s) :=
  and7 (split P Z h s) (loc_eqEq_eqGt_split P Z h s) (injective_split P Z h s) (eqEq_eq_eqGt_split P Z h s)
    (fun x hx => by rcases exists_eq_split_recRec P Z h s x hx with ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ <;> exact ⟨_, e.symm⟩)
    (eqEq_eq_eqGt_split2 P Z h s)

end Struct50
end CoreLib.Networks.NS
