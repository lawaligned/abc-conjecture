module

public import Arithmetic.CoreLib.Counting.ElimOneEq

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary)
open Fintype (card)
noncomputable section

lemma EqSomeImpLeOne.eq_gt_eq_gt {p : FrameDefFintype} {k : ℕ} {X X' R : Type} [Fintype X] [Fintype X'] [Fintype R] {f : X → GroupRing}
    {fn225 : R → Option (ℕ × Bool)} {V : (R → F) → X → GroupRing} (H : EqSomeImpLeOne p k f fn225 V) (e : X' ≃ X) :
    EqSomeImpLeOne p k (fun x => f (e x)) fn225 fun κ x => V κ (e x) := by
  refine ⟨H.1, fun Q _ hQ L hL hn => ?_⟩
  let E : (Q → X') ≃ (Q → X) := Equiv.piCongrRight fun _ => e
  have key := H.2 Q hQ (fun x => L (E.symm x)) (fun x => hL _) (by rwa [E.symm.sum_comp fun x => nrm p.Struct60.D (L x)])
  rw [← E.sum_comp, ← E.sum_comp] at key
  simp only [Equiv.symm_apply_apply] at key
  exact key

namespace NSDeduction
variable {fn286 optionBoolOption S α1 arg46 : Type} {l : ℕ}

abbrev boolBoolCubeDef (S fn286 : Type) (l : ℕ) := Bool × S × BoolCube l ⊕ fn286 × BoolCube l

def name (nm : S → Option (fn286 ⊕ optionBoolOption)) : boolBoolCubeDef S fn286 l → Option (fn286 ⊕ optionBoolOption) × BoolCube l :=
  Sum.elim (fun a => (cond a.1 (nm a.2.1) none, a.2.2)) fun a => (some (.inl a.1), a.2)

def one7 (v : S → Term l) (x : fn286 → Term l) : boolBoolCubeDef S fn286 l → F :=
  Sum.elim (fun a => cond a.1 (v a.2.1 a.2.2) 0) fun a => x a.1 a.2

def Deduction (nm : S → Option (fn286 ⊕ optionBoolOption)) (v : S → Term l) (x : fn286 → Term l) : Prop :=
  ∀ a b : boolBoolCubeDef S fn286 l, name nm a = name nm b → one7 v x a = one7 v x b

lemma deduction_eq_gt_elim (nm : S → Option (fn286 ⊕ optionBoolOption)) (x : fn286 → Term l) (y : optionBoolOption → Term l) :
    Deduction nm (fun s => (nm s).elim 0 (Sum.elim x y)) x := by
  have key : ∀ a : boolBoolCubeDef S fn286 l, one7 (fun s => (nm s).elim 0 (Sum.elim x y)) x a =
      (name nm a).1.elim 0 (Sum.elim x y) (name nm a).2 := by
    rintro (⟨_ | _, s, p⟩ | ⟨o, p⟩) <;> rfl
  intro a b h
  rw [key, key, h]

lemma Deduction.eq34 {nm : S → Option (fn286 ⊕ optionBoolOption)} {v : S → Term l} {x : fn286 → Term l} (h : Deduction nm v x) :
    ∃ y : optionBoolOption → Term l, (∀ t, (∀ s, nm s ≠ some (.inr t)) → y t = 0) ∧ ∀ s, v s = (nm s).elim 0 (Sum.elim x y) := by
  refine ⟨fun t => if ht : ∃ s, nm s = some (.inr t) then v ht.choose else 0,
    fun t ht => dite_eq_right (not_exists.2 ht), fun s => funext fun p => ?_⟩
  rcases hs : nm s with _ | o | t
  · exact h (.inl (true, s, p)) (.inl (false, s, p)) (Prod.ext hs rfl)
  · exact h (.inl (true, s, p)) (.inr (o, p)) (Prod.ext hs rfl)
  · have ht : ∃ s, nm s = some (.inr t) := ⟨s, hs⟩
    simp only [Option.elim_some, Sum.elim_inr, dite_eq_left ht]
    exact h (.inl (true, s, p)) (.inl (true, ht.choose, p)) (Prod.ext (hs.trans ht.choose_spec.symm) rfl)

def eqEq10 (f3 : Option fn286 → α1 → F) (f4 : Option optionBoolOption → arg46 → F) (n : Option (fn286 ⊕ optionBoolOption) × BoolCube l) :
    (α1 ⊕ arg46) ⊕ Fin l → F :=
  Sum.elim (Sum.elim (f3 (n.1.bind Sum.getLeft?)) (f4 (n.1.bind Sum.getRight?))) n.2

lemma injective_eqEq_eq (f3 : Option fn286 ↪ (α1 → F)) (f4 : Option optionBoolOption ↪ (arg46 → F)) :
    (eqEq10 (l := l) f3 f4).Injective := by
  rintro ⟨n, p⟩ ⟨n', p'⟩ h
  have h1 := f3.injective (funext fun k => congrFun h (.inl (.inl k)))
  have h2 := f4.injective (funext fun k => congrFun h (.inl (.inr k)))
  refine Prod.ext ?_ (funext fun k => congrFun h (.inr k))
  rcases n with _ | _ | _ <;> rcases n' with _ | _ | _ <;> simp_all

variable {boolCubeFinAdd field48 fn290 : Type}

def oneMapLemma (tg : boolCubeFinAdd → fn290 → Option (fn286 ⊕ optionBoolOption × Bool)) (s : boolCubeFinAdd × fn290) : Option (fn286 ⊕ optionBoolOption) :=
  (tg s.1 s.2).map (Sum.map id Prod.fst)

lemma oneMap_ne_some_inr {tg : boolCubeFinAdd → fn290 → Option (fn286 ⊕ optionBoolOption × Bool)} {t : optionBoolOption} :
    (∀ s, oneMapLemma tg s ≠ some (.inr t)) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := by
  refine ⟨fun h b j s e => h (j, s) (by simp [oneMapLemma, e]), fun h ⟨j, s⟩ e => ?_⟩
  rcases hs : tg j s with _ | o | ⟨t', b⟩ <;> simp [oneMapLemma, hs] at e
  exact h b j s (e ▸ hs)

lemma oneMap_elim_zero_elim (tg : boolCubeFinAdd → fn290 → Option (fn286 ⊕ optionBoolOption × Bool)) (x : fn286 → Term l) (y : optionBoolOption → Term l) (j : boolCubeFinAdd) (s : fn290) :
    (oneMapLemma tg (j, s)).elim 0 (Sum.elim x y) = (tg j s).elim 0 (Sum.elim x fun t => y t.1) := by
  unfold oneMapLemma
  rcases tg j s with _ | _ | _ <;> rfl

def fn142 (w : boolCubeFinAdd × (field48 ⊕ fn290 × BoolCube l) → F) (s : boolCubeFinAdd × fn290) : Term l := fun p => w (s.1, .inr (s.2, p))

def Eq19 (boolCubeImpField : boolCubeFinAdd → field48 → F) (tg : boolCubeFinAdd → fn290 → Option (fn286 ⊕ optionBoolOption × Bool)) (x : fn286 → Term l)
    (w : boolCubeFinAdd × (field48 ⊕ fn290 × BoolCube l) → F) : Prop :=
  (∀ k : boolCubeFinAdd × field48, w (k.1, .inl k.2) = boolCubeImpField k.1 k.2) ∧ Deduction (oneMapLemma tg) (fn142 w) x

lemma eq_sum_indic_boolCube [Fintype optionBoolOption] [Fintype boolCubeFinAdd] [Fintype field48] [Fintype fn290] {E : (field48 ⊕ fn290 × BoolCube l → F) → GroupRing}
    {boolCubeImpField : boolCubeFinAdd → field48 → F} {tg : boolCubeFinAdd → fn290 → Option (fn286 ⊕ optionBoolOption × Bool)} {v : (fn286 → Term l) → GroupRing} (h : ExistsOneEq E boolCubeImpField tg v)
    (x : fn286 → Term l) : v x = ∑ w, indic (Eq19 boolCubeImpField tg x w) * ∏ j, E fun i => w (j, i) := by
  rw [h.2.2]
  simp only [← oneMap_ne_some_inr, ← oneMap_elim_zero_elim]
  refine sum_indic_mul_eq (fun y k => Sum.elim (boolCubeImpField k.1) (fun p => (oneMapLemma tg (k.1, p.1)).elim 0 (Sum.elim x y) p.2) k.2)
    (fun y _ => ⟨⟨fun _ => rfl, deduction_eq_gt_elim _ x y⟩, rfl⟩) (fun y y' hy hy' e => funext fun t => ?_) fun w hw => ?_
  · by_cases ht : ∀ s, oneMapLemma tg s ≠ some (.inr t)
    · rw [hy t ht, hy' t ht]
    · push Not at ht
      obtain ⟨⟨j, s⟩, ht⟩ := ht
      funext p
      simpa [ht] using congrFun e (j, .inr (s, p))
  · obtain ⟨y, hy, fn94⟩ := hw.2.eq34
    refine ⟨y, hy, funext ?_⟩
    rintro ⟨j, i | ⟨s, p⟩⟩
    exacts [(hw.1 (j, i)).symm, (congrFun (fn94 (j, s)) p).symm]

abbrev Pred44 (boolCubeFinAdd field48 fn290 α1 arg46 : Type) := boolCubeFinAdd × (field48 ⊕ fn290 × (α1 ⊕ arg46 ⊕ Unit))

def eqGt14 (f3 : Option fn286 → α1 → F) (c : Pred44 boolCubeFinAdd field48 fn290 α1 arg46 → F) : boolBoolCubeDef (boolCubeFinAdd × fn290) fn286 l → (α1 ⊕ arg46) ⊕ Fin l → F :=
  Sum.elim (fun a => Sum.elim (fun k => cond a.1 (c (a.2.1.1, .inr (a.2.1.2, k.map id .inl))) 0) a.2.2)
    fun a => Sum.elim (Sum.elim (f3 (some a.1)) 0) a.2

lemma eqGt_elimOne_boolCube_eq {f3 : Option fn286 → α1 → F} {f4 : Option optionBoolOption → arg46 → F} (h0 : f3 none = 0) (h6 : f4 none = 0)
    (boolCubeImpField : boolCubeFinAdd → field48 → F) (tg : boolCubeFinAdd → fn290 → Option (fn286 ⊕ optionBoolOption × Bool)) (a : boolBoolCubeDef (boolCubeFinAdd × fn290) fn286 l) :
    eqGt14 f3 (elimOneEq f3 f4 boolCubeImpField tg) a = eqEq10 f3 f4 (name (oneMapLemma tg) a) := by
  funext k
  rcases a with ⟨_ | _, ⟨j, s⟩, p⟩ | ⟨o, p⟩ <;> rcases k with (k | k) | k <;>
    simp [eqGt14, eqEq10, name, oneMapLemma, elimOneEq, h0, h6]
  all_goals rcases tg j s with _ | _ | _ <;> rfl

def OneInlEq (f3 : Option fn286 → α1 → F) (c : Pred44 boolCubeFinAdd field48 fn290 α1 arg46 → F) (x : fn286 → Term l)
    (w : boolCubeFinAdd × (field48 ⊕ fn290 × BoolCube l) → F) : Prop :=
  (∀ k : boolCubeFinAdd × field48, w (k.1, .inl k.2) = c (k.1, .inl k.2)) ∧
    ∀ a b : boolBoolCubeDef (boolCubeFinAdd × fn290) fn286 l, eqGt14 f3 c a = eqGt14 f3 c b → one7 (fn142 w) x a = one7 (fn142 w) x b

lemma oneInl_elimOne_boolCube_iff {f3 : Option fn286 ↪ (α1 → F)} {f4 : Option optionBoolOption ↪ (arg46 → F)} (h0 : f3 none = 0) (h6 : f4 none = 0)
    (boolCubeImpField : boolCubeFinAdd → field48 → F) (tg : boolCubeFinAdd → fn290 → Option (fn286 ⊕ optionBoolOption × Bool)) (x : fn286 → Term l)
    (w : boolCubeFinAdd × (field48 ⊕ fn290 × BoolCube l) → F) : OneInlEq f3 (elimOneEq f3 f4 boolCubeImpField tg) x w ↔ Eq19 boolCubeImpField tg x w := by
  simp only [OneInlEq, eqGt_elimOne_boolCube_eq h0 h6, (injective_eqEq_eq f3 f4).eq_iff]
  rfl

lemma eq_gt_indic_oneInl [Fintype fn286] [Fintype boolCubeFinAdd] [Fintype field48] [Fintype fn290] [Fintype α1] [Fintype arg46] {ι : Type} {σ : ℕ}
    (f3 : Option fn286 → α1 → F) (rc : Pred44 boolCubeFinAdd field48 fn290 α1 arg46 → ι) (f5 : fn286 × BoolCube l → ι)
    (rw : boolCubeFinAdd × (field48 ⊕ fn290 × BoolCube l) → ι) (hσ : card (boolBoolCubeDef (boolCubeFinAdd × fn290) fn286 l) ≤ 2 ^ σ) :
    DefStructImp (card (boolCubeFinAdd × field48) + 1000 * card (boolBoolCubeDef (boolCubeFinAdd × fn290) fn286 l) * (card α1 + card arg46 + l + 2) * (σ + 1) ^ 2)
      fun z : ι → F => indic (OneInlEq f3 (fun k => z (rc k)) (fun o p => z (f5 (o, p))) fun k => z (rw k)) := by
  let := Val.fn283
  have cons := fintypeTag2 ι (boolBoolCubeDef (boolCubeFinAdd × fn290) fn286 l) ((α1 ⊕ arg46) ⊕ Fin l) Unit σ (fun z => eqGt14 f3 fun k => z (rc k))
    (fun z a _ => one7 (fn142 fun k => z (rw k)) (fun o p => z (f5 (o, p))) a) hσ ?_ ?_
  · refine aux524 (aux523 (add_eq_gt_indic (card_mul_eq_gt fun k : boolCubeFinAdd × field48 => one_eq_gt_indic (Unary.aux45 (rw (k.1, .inl k.2)))
      (Unary.aux45 (rc (k.1, .inl k.2))) (Unary.aux45 (rc (k.1, .inl k.2))) fun a b _ => a = b) cons) (by simp))
      fun z => indic_eq_indic ?_
    simp only [OneInlEq, funext_iff (α := Unit), forall_const]
  · rintro (⟨b, s, p⟩ | ⟨o, p⟩) k
    · have : Nonempty ι := ⟨rw (s.1, .inr (s.2, p))⟩
      rcases b with _ | _ <;> rcases k with k | k
      exacts [Unary.const _, Unary.const _, Unary.aux45 _, Unary.const _]
    · have : Nonempty ι := ⟨f5 (o, p)⟩
      exact Unary.const _
  · rintro (⟨b, s, p⟩ | ⟨o, p⟩) _
    · have : Nonempty ι := ⟨rw (s.1, .inr (s.2, p))⟩
      rcases b with _ | _
      exacts [Unary.const _, Unary.aux45 _]
    · exact Unary.aux45 _

lemma card_boolBool_boolCube_le [Fintype fn286] [Fintype boolCubeFinAdd] [Fintype field48] [Fintype fn290] :
    card (boolBoolCubeDef (boolCubeFinAdd × fn290) fn286 l) ≤ 2 * (card boolCubeFinAdd * card (field48 ⊕ fn290 × BoolCube l) + card (fn286 × BoolCube l)) := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, mul_add, mul_assoc]
  omega

lemma card_pred_boolCube_field [Fintype boolCubeFinAdd] [Fintype field48] [Fintype fn290] (Λ : ℕ) :
    card (Pred44 boolCubeFinAdd field48 fn290 (Fin Λ) (Fin Λ)) ≤ card boolCubeFinAdd * card (field48 ⊕ fn290 × BoolCube l) * (2 * Λ + 1) := by
  have hS : card fn290 ≤ card fn290 * card (BoolCube l) := Nat.le_mul_of_pos_right _ Fintype.card_pos
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  rw [mul_assoc, add_mul]
  exact Nat.mul_le_mul_left _ (add_le_add (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul hS (by omega)))

lemma mul_pow_add_pow_add_pow [Fintype fn286] [Fintype boolCubeFinAdd] [Fintype field48] [Fintype fn290] (Λ : ℕ) :
    card (Pred44 boolCubeFinAdd field48 fn290 (Fin Λ) (Fin Λ)) + (card (boolCubeFinAdd × field48) +
      1000 * card (boolBoolCubeDef (boolCubeFinAdd × fn290) fn286 l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2) ≤
      10 ^ 6 * (card boolCubeFinAdd * card (field48 ⊕ fn290 × BoolCube l) + card (fn286 × BoolCube l) + 1) * (Λ + l + 1) ^ 3 := by
  obtain ⟨n, hn⟩ : ∃ n, n = card boolCubeFinAdd * card (field48 ⊕ fn290 × BoolCube l) + card (fn286 × BoolCube l) + 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Λ + l + 1 := ⟨_, rfl⟩
  have h8 : m ≤ m ^ 3 := Nat.le_self_pow (by omega) _
  have h1 : card (Pred44 boolCubeFinAdd field48 fn290 (Fin Λ) (Fin Λ)) ≤ n * (2 * m ^ 3) :=
    (card_pred_boolCube_field (l := l) Λ).trans (Nat.mul_le_mul (by omega) (by omega))
  have h2 : card (boolCubeFinAdd × field48) ≤ n * m ^ 3 := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by omega))
    rw [hn, Fintype.card_prod, Fintype.card_sum, mul_add]
    omega
  have h3 : 1000 * card (boolBoolCubeDef (boolCubeFinAdd × fn290) fn286 l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2 ≤ 1000 * (2 * n) * (2 * m) * m ^ 2 := by
    have := card_boolBool_boolCube_le (fn286 := fn286) (boolCubeFinAdd := boolCubeFinAdd) (field48 := field48) (fn290 := fn290) (l := l)
    gcongr <;> omega
  rw [← hn, ← hm]
  calc _ ≤ n * (2 * m ^ 3) + (n * m ^ 3 + 1000 * (2 * n) * (2 * m) * m ^ 2) := add_le_add h1 (add_le_add h2 h3)
    _ = 4003 * (n * m ^ 3) := by ring
    _ ≤ 10 ^ 6 * (n * m ^ 3) := Nat.mul_le_mul_right _ (by norm_num)
    _ = _ := by ring

lemma eq44 [Fintype fn286] [Fintype optionBoolOption] [Fintype boolCubeFinAdd] [Fintype field48] [Fintype fn290] {R X : Type} {Λ s : ℕ}
    (e : X ≃ fn286 × BoolCube l) {f3 : Option fn286 ↪ (Fin Λ → F)} {f4 : Option optionBoolOption ↪ (Fin Λ → F)} (h0 : f3 none = 0)
    (h6 : f4 none = 0) {boolCubeImpField : (R → F) → boolCubeFinAdd → field48 → F} {tg : (R → F) → boolCubeFinAdd → fn290 → Option (fn286 ⊕ optionBoolOption × Bool)}
    (hF : Struct69 s fun κ => elimOneEq f3 f4 (boolCubeImpField κ) (tg κ)) (hΛ : card (boolBoolCubeDef (boolCubeFinAdd × fn290) fn286 l) ≤ 2 ^ Λ) :
    DefStructImp (s + 10 ^ 6 * (card boolCubeFinAdd * card (field48 ⊕ fn290 × BoolCube l) + card (fn286 × BoolCube l) + 1) * (Λ + l + 1) ^ 3)
      fun z : (R ⊕ X) ⊕ boolCubeFinAdd × (field48 ⊕ fn290 × BoolCube l) → F => indic (Eq19 (boolCubeImpField fun r => z (.inl (.inl r)))
        (tg fun r => z (.inl (.inl r))) (fun o p => z (.inl (.inr (e.symm (o, p))))) fun k => z (.inr k)) := by
  let := Val.fn283
  have key := Struct69.use (hF.eq_gt_eq_gt2 (R := (R ⊕ X) ⊕ boolCubeFinAdd × (field48 ⊕ fn290 × BoolCube l)) fun r => .inl (.inl r))
    (eq_gt_indic_oneInl f3 .inr (fun o => .inl (.inl (.inr (e.symm o)))) (fun k => .inl (.inr k)) hΛ)
  refine aux524 (aux523 key ?_) fun z => indic_eq_indic (oneInl_elimOne_boolCube_iff h0 h6 ..).symm
  have := mul_pow_add_pow_add_pow (fn286 := fn286) (boolCubeFinAdd := boolCubeFinAdd) (field48 := field48) (fn290 := fn290) (l := l) Λ
  simp only [Fintype.card_fin]
  rw [add_left_comm]
  exact Nat.add_le_add_left this _

end NSDeduction
end
end CoreLib.Counting
