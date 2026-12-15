module

public import Arithmetic.CoreLib.Counting.InlFalseDef
public import Arithmetic.CoreLib.Counting.IndicTrueEq

@[expose] public section

namespace CoreLib.Counting.NSEqGtElim3
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.fn283

variable {ι I J S N T V R α1 finAbbrevEq α2 : Type}

def elimEqGtCondOne (fa OneLtOne : N → F) (tg : N → T → F) (fn255 : N → V → F) (p : N × ((Bool ⊕ T) ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => cond b (fa p.1) (OneLtOne p.1)) (tg p.1)) (fn255 p.1)
lemma eqGt_elimEq_oneLt_eq (fa OneLtOne : N → F) (tg : N → T → F) (fn255 : N → V → F) :
    eqGt12 (elimEqGtCondOne fa OneLtOne tg fn255) = indic (ImpExistsAnd (fun n => fa n = 1) OneLtOne tg fn255) := eq218 _
lemma unary_eq_gt_elimEq_oneLt {fa OneLtOne : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {fn255 : (ι → F) → N → V → F}
    (h1 : ∀ n, Unary (fa · n)) (h2 : ∀ n, Unary (OneLtOne · n)) (h3 : ∀ n k, Unary (tg · n k)) (h4 : ∀ n k, Unary (fn255 · n k)) (p) :
    Unary fun x => elimEqGtCondOne (fa x) (OneLtOne x) (tg x) (fn255 x) p := by
  rcases p with ⟨n, ((_ | _) | k) | k⟩
  exacts [h2 n, h1 n, h3 n k, h4 n k]

variable [Fintype I] [Fintype J] [Fintype S] [Fintype N] [Fintype T] [Fintype V] [Fintype R] [Fintype α1] [Fintype finAbbrevEq]
  [Fintype α2] {M k b : ℕ}

lemma mul_pow_eq_gt_indic_impExists_eq {fa OneLtOne : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {fn255 : (ι → F) → N → V → F}
    (h1 : ∀ n, Unary (fa · n)) (h2 : ∀ n, Unary (OneLtOne · n)) (h3 : ∀ n k, Unary (tg · n k)) (h4 : ∀ n k, Unary (fn255 · n k))
    (hN : card N ≤ M) (hM : M ≤ 2 ^ k) (hb : card T + card V + 2 * k + 4 ≤ b) :
    fn163 (1002 * (M * b ^ 3)) fun x => indic (ImpExistsAnd (fun n => fa x n = 1) (OneLtOne x) (tg x) (fn255 x)) := by
  refine ((mul_add_one_pow_eqGt_eq_finAbbrev hN hM hb).comp (unary_eq_gt_elimEq_oneLt h1 h2 h3 h4)).mono ?_ fun x => eqGt_elimEq_oneLt_eq ..
  have : (k + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 1002 * (M * b * (k + 1) ^ 2) ≤ 1002 * (M * b * b ^ 2) := by gcongr
    _ = _ := by ring

lemma card_mul_le_mul (h1 : card N ≤ M) {a : ℕ} (h : a ≤ b) : card N * a ≤ M * b ^ 3 :=
  Nat.mul_le_mul h1 (h.trans (Nat.le_self_pow (by omega) b))

def elimOneDef (v : R → F) (o : Option R) : F := o.elim 1 v

def EqGtElim (act : I → F) (ν : I → S) (val : I → R → F) (nm : S → α1 → F) (out : S → Option R → F) : Prop :=
  ImpExistsAnd (fun n => Sum.elim act (fun s => out s none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
    (Sum.elim (fun i => nm (ν i)) nm) (Sum.elim val fun s r => out s (some r)) ∧
  ∀ s r, out s none ≠ 1 → out s (some r) = 0

lemma eqGt_iff_eq_eqEq {act : I → F} {ν : I → S} {val : I → R → F} {nm : S → α1 → F} {out : S → Option R → F}
    (hn : nm.Injective) (hν : ∀ i j, act i = 1 → act j = 1 → ν i = ν j → i = j) :
    EqGtElim act ν val nm out ↔ out = eqEq9 (act · = 1) ν fun i => elimOneDef (val i) := by
  have h6 := fun hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s =>
    eq_of_impExists_eq (G := Unit) (ac := (act · = 1)) (fun _ => ()) id ν (fa := fun _ => act) (fb := fun _ s => out s none)
      (ta := fun _ i => nm (ν i)) (tb := fun _ => nm) (va := fun _ => val) (vb := fun _ s r => out s (some r))
      (by simp) (by simpa using hb) (fun _ _ => rfl) fun i j a b _ e => hν i j a b (hn e)
  constructor
  · rintro ⟨H, Z⟩
    have hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s := fun s => by
      constructor
      · intro a
        obtain ⟨i | s', b, e, r, -⟩ := H (.inr s) a
        exacts [⟨i, b, hn e.symm⟩, absurd rfl r]
      · rintro ⟨i, a, rfl⟩
        obtain ⟨i' | s', b, e, r, -⟩ := H (.inl i) a
        exacts [absurd rfl r, hn e ▸ b]
    refine (eq_zero_of_eq_eqEq hν).2 ⟨fun i a => funext ?_, fun s a => funext ?_⟩
    · rintro (_ | r)
      exacts [(hb _).2 ⟨i, a, rfl⟩, (congrFun ((h6 hb).1 (fun _ => H) i a) r).symm]
    · rintro (_ | r)
      exacts [(eq_zero_or_eq_one _).resolve_right (a ∘ (hb s).1), Z s r (a ∘ (hb s).1)]
  · intro e
    have hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s := fun s => e ▸ eqEq_eq_one_iff (r := none) (fun _ => rfl) s
    obtain ⟨e1, e2⟩ := (eq_zero_of_eq_eqEq hν).1 e
    exact ⟨(h6 hb).2 (fun i a => funext fun r => (congrFun (e1 i a) (some r)).symm) (),
      fun s r a => congrFun (e2 s (a ∘ (hb s).2)) _⟩

lemma mul_pow_eq_gt_indic_eqGt [Nonempty ι] {act : (ι → F) → I → F} {ν : (ι → F) → I → S} {val : (ι → F) → I → R → F}
    (nm : S → α1 → F) {out : (ι → F) → S → Option R → F} (h1 : ∀ i, Unary (act · i))
    (h2 : ∀ i t, Unary fun x => nm (ν x i) t) (h3 : ∀ i r, Unary (val · i r)) (h4 : ∀ s o, Unary (out · s o))
    (hN : card I + card S ≤ M) (hM : M ≤ 2 ^ k) (hb : card α1 + card R + 2 * k + 4 ≤ b) :
    fn163 (1003 * (M * b ^ 3)) fun x => indic (EqGtElim (act x) (ν x) (val x) nm (out x)) := by
  refine aux523 (add_eq_gt_indic (mul_pow_eq_gt_indic_impExists_eq (fa := fun x => Sum.elim (act x) fun s => out x s none) ?_ ?_ ?_ ?_ (by simpa) hM hb)
    (card_mul_eq_gt fun s => card_mul_eq_gt fun r => one_eq_gt_indic (h4 s none) (h4 s (some r)) (h4 s none) fun a b _ => a ≠ 1 → b = 0)) ?_
  · rintro (i | s)
    exacts [h1 i, h4 s none]
  · rintro (i | s) <;> exact .const _
  · rintro (i | s) t
    exacts [h2 i t, .const _]
  · rintro (i | s) r
    exacts [h3 i r, h4 s _]
  · have := card_mul_le_mul (N := S) (M := M) (b := b) (a := card R * 1) (by omega) (by omega)
    omega

def ImpExistsSysActionEq (c : J → Bool ⊕ finAbbrevEq → F) (fn225 w : J → α2 → F) : Prop :=
  ImpExistsAnd (SysAction c) (inlFalseDef c) (fun j k => c j (.inr k)) w ∧
    ∀ j t, (¬ SysAction c j → w j t = 0) ∧ (SysAction c j → (inlFalseDef c j = 0 → w j t = fn225 j t))

lemma impExists_iff_eq_lead {c : J → Bool ⊕ finAbbrevEq → F} {fn225 w : J → α2 → F} : ImpExistsSysActionEq c fn225 w ↔ w = lead c fn225 ∧ one8 c := by
  rw [ImpExistsSysActionEq, eq_defImp]
  constructor
  · rintro ⟨⟨h, H⟩, Z⟩
    refine ⟨funext₂ fun j t => ?_, h⟩
    by_cases a : SysAction c j
    · rw [lead, ite_eq_left a, ← (Z _ t).2 (sysAction_mul h a) (inlFalse_mul_eq_zero h a)]
      rcases mul_eq_or_mul (c := c) j with e | e <;> rw [e]
      exact congrFun (H j a) t
    · rw [lead, ite_eq_right a]
      exact (Z j t).1 a
  · rintro ⟨rfl, h⟩
    refine ⟨⟨h, fun i a => ?_⟩, fun j t => ⟨fun a => ?_, fun a r => ?_⟩⟩
    · simp only [lead, ite_eq_left a, ite_eq_left (sysAction_defImp h a), mul_defImp_eq_mul h a]
    · simp only [lead, ite_eq_right a, Pi.zero_apply]
    · simp only [lead, ite_eq_left a, mul10, ite_eq_left r]

lemma mul_pow_eq_gt_indic_impExists {c : (ι → F) → J → Bool ⊕ finAbbrevEq → F} {fn225 w : (ι → F) → J → α2 → F} (h1 : ∀ j t, Unary (c · j t))
    (h2 : ∀ j t, Unary (fn225 · j t)) (h3 : ∀ j t, Unary (w · j t)) (hN : card J ≤ M) (hM : M ≤ 2 ^ k)
    (hb : card finAbbrevEq + card α2 + 2 * k + 4 ≤ b) :
    fn163 (1131 * (M * b ^ 3)) fun x => indic (ImpExistsSysActionEq (c x) (fn225 x) (w x)) := by
  refine aux523 (add_eq_gt_indic (mul_pow_eq_gt_indic_impExists_eq (fun j => h1 j _) (fun j => h1 j _) (fun j t => h1 j _) h3 hN hM hb)
    (card_mul_eq_gt fun j => card_mul_eq_gt fun t => add_eq_gt_indic
      (one_eq_gt_indic (h1 j (.inl true)) (h3 j t) (h3 j t) fun a b _ => ¬ a = 1 → b = 0)
      (eq_gt_indic (h1 j (.inl true)) (h1 j (.inl false)) (h3 j t) (h2 j t) fun a r p q => a = 1 → (r = 0 → p = q)))) ?_
  have := card_mul_le_mul (N := J) (M := M) (b := b) (a := card α2) hN (by omega)
  rw [← mul_assoc (card J)]
  omega

def FintypeCardLePowImp : Prop := ∀ (J finAbbrevEq Kg : Type) [Fintype J] [Fintype finAbbrevEq] [Fintype Kg] (σ η : ℕ), card J ≤ 2 ^ σ → η ≤ σ →
    ∃ col : (J × ((Bool ⊕ finAbbrevEq) ⊕ Kg) → F) → J × Fin η → F,
      Struct69 (10 ^ 12 * card J * (card finAbbrevEq + card Kg + σ + 1) ^ 5) col ∧ ∀ c, one8 (fun j k => c (j, .inl k)) →
        (∀ i j, InlTrueEqOneAnd (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
          2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η

def Struct22 {A B : Type} (c : J → Bool ⊕ finAbbrevEq → F) (γ : J → A) (nm : J → B) : Prop :=
  ∀ i j, SysAction c i → SysAction c j → γ i = γ j → inlFalseDef c i = inlFalseDef c j → nm i = nm j → i = j

lemma eq567 {η : ℕ} {A B : Finset J} (nm : J → BoolCube η) (h : 2 ^ η * #A < #B + 2 ^ η)
    (hn : ∀ i ∈ B, ∀ j ∈ B, nm i = nm j → i = j) {i j : J} (hi : i ∈ A) (hj : j ∈ A) : i = j := by
  have k : #B ≤ 2 ^ η := (card_le_card_of_injOn nm (fun _ _ => mem_univ _) hn).trans (by simp)
  have := Nat.lt_of_mul_lt_mul_left (h.trans_le (show _ ≤ 2 ^ η * 2 by omega))
  exact card_le_one.1 (Nat.le_of_lt_succ this) i hi j hj

lemma struct_col (hc : FintypeCardLePowImp) (J finAbbrevEq Kg : Type) [Fintype J] [Fintype finAbbrevEq] [Fintype Kg] {σ η : ℕ}
    (tendstoAtTop : card J ≤ 2 ^ σ) (hη : η ≤ σ) : ∃ col : (J → Bool ⊕ finAbbrevEq → F) → (J → Kg → F) → J → BoolCube η,
      (∀ (ι : Type) (c : (ι → F) → J → Bool ⊕ finAbbrevEq → F) (γ : (ι → F) → J → Kg → F) (o : (ι → F) → J → BoolCube η),
        (∀ j t, Unary (c · j t)) → (∀ j t, Unary (γ · j t)) → (∀ j t, Unary (o · j t)) →
        fn163 (10 ^ 12 * card J * (card finAbbrevEq + card Kg + σ + 1) ^ 5) fun x => indic (o x = col (c x) (γ x))) ∧
      ∀ c γ, one8 c → (∀ i, SysAction c i → col c γ (defImp c i) = col c γ i) ∧
        ∀ nm : J → BoolCube η, Struct22 c γ nm → Struct22 c γ (col c γ) := by
  obtain ⟨col, h1, h2⟩ := hc J finAbbrevEq Kg σ η tendstoAtTop hη
  refine ⟨fun c γ j t => col (fun p => p.2.elim (c p.1) (γ p.1)) (j, t), fun ι c γ o l1 field51 addOneMulAddField => ?_, fun c γ h => ?_⟩
  · refine (fn163.comp h1 (g := fun x => Sum.elim (fun p => p.2.elim (c x p.1) (γ x p.1)) fun p => o x p.1 p.2) ?_).mono
      le_rfl fun x => indic_eq_indic ?_
    · rintro (⟨j, t | t⟩ | ⟨j, t⟩)
      exacts [l1 j t, field51 j t, addOneMulAddField j t]
    · simp only [Sum.elim_inl, Sum.elim_inr, funext_iff, Prod.forall]
  · obtain ⟨x2, x3⟩ := h2 (fun p => p.2.elim (c p.1) (γ p.1)) h
    refine ⟨fun i a => funext fun t => (x2 i _ (inlTrue_defImp h a) t).symm, fun nm hn i j a b e r m => ?_⟩
    refine eq567 nm (x3 (γ i) (fun t => col (fun p => p.2.elim (c p.1) (γ p.1)) (i, t)) (inlFalseDef c i))
      (fun p hp q hq e => ?_) (mem_filter.2 ⟨mem_univ _, ⟨a, rfl, fun _ => rfl⟩, fun _ => rfl⟩)
      (mem_filter.2 ⟨mem_univ _, ⟨b, r.symm, fun t => (congrFun e t).symm⟩, fun t => (congrFun m t).symm⟩)
    obtain ⟨-, p1, p2, x4⟩ := mem_filter.1 hp
    obtain ⟨-, h6, h8, x5⟩ := mem_filter.1 hq
    exact hn p q p1 h6 (funext fun t => (x4 t).trans (x5 t).symm) (p2.trans h8.symm) e

def elimOneElim {a η : ℕ} (s : BoolCube a × F × BoolCube η) : Fin a ⊕ Unit ⊕ Fin η → F :=
  Sum.elim s.1 (Sum.elim (fun _ => s.2.1) s.2.2)
lemma injective_elimOne_eq {a η : ℕ} : Function.Injective (elimOneElim (a := a) (η := η)) := fun s s' e =>
  Prod.ext (funext fun t => congrFun e (.inl t))
    (Prod.ext (congrFun e (.inr (.inl ()))) (funext fun t => congrFun e (.inr (.inr t))))
lemma unary_eq_gt_elimOne {a η : ℕ} {g : (ι → F) → BoolCube a} {r : (ι → F) → F} {m : (ι → F) → BoolCube η} (hg : ∀ t, Unary (g · t))
    (hr : Unary r) (hm : ∀ t, Unary (m · t)) (t) : Unary fun x => elimOneElim (g x, r x, m x) t := by
  rcases t with t | t | t
  exacts [hg t, hr, hm t]

def condOneLemma {η : ℕ} (nm w : BoolCube η) (r : Bool × Fin η) : F := cond r.1 (w r.2) (nm r.2)
lemma unary_eq_gt_condOne {η : ℕ} {nm w : (ι → F) → BoolCube η} (hn : ∀ t, Unary (nm · t)) (hw : ∀ t, Unary (w · t)) (r) :
    Unary fun x => condOneLemma (nm x) (w x) r := by
  rcases r with ⟨_ | _, t⟩
  exacts [hn t, hw t]

end
end CoreLib.Counting.NSEqGtElim3
