module

public import Arithmetic.CoreLib.Counting.ExistsMidBoolCube
public import Arithmetic.CoreLib.Counting.PermAbsMemNotMem

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace NSEqGtElim2
variable [Val] {J J' finAbbrevEq P Y W₀ W₁ : Type} [Fintype J] [Fintype J']

def equivFinLemmaLt (j : J') : ℕ := Fintype.equivFin J' j

lemma equivFin_lt_card (j : J') : equivFinLemmaLt j < card J' := (Fintype.equivFin J' j).2
lemma eq582 {i j : J'} (h : equivFinLemmaLt i = equivFinLemmaLt j) : i = j := (Fintype.equivFin J').injective (Fin.ext h)
lemma equivFin_eq {n : ℕ} (h : n < card J') : ∃ j : J', equivFinLemmaLt j = n :=
  ⟨(Fintype.equivFin J').symm ⟨n, h⟩, by simp [equivFinLemmaLt]⟩

def elimEqGtCondIndic (cd : ℕ → finAbbrevEq → F) (S : J → Prop) (j : J) : Bool ⊕ finAbbrevEq → F :=
  Sum.elim (fun b => cond b (indic (S j)) 0) (cd (fn262 S j))
def elimEqGt21 (cd : ℕ → finAbbrevEq → F) (S : J → Prop) (j : J') : Bool ⊕ finAbbrevEq → F :=
  Sum.elim (fun b => cond b (indic (equivFinLemmaLt j < fn50 S)) 1) (cd (equivFinLemmaLt j))
def Pred44 (cd : ℕ → finAbbrevEq → F) (c : J → Bool ⊕ finAbbrevEq → F) (c' : J' → Bool ⊕ finAbbrevEq → F) : Prop :=
  c = elimEqGtCondIndic cd (fun j => c j (.inl true) = 1) ∧ c' = elimEqGt21 cd fun j => c j (.inl true) = 1
def EqGtElimInlTrue (c : J → Bool ⊕ finAbbrevEq → F) (c' : J' → Bool ⊕ finAbbrevEq → F) (v : J → Y) (v' : J' → Y) : Prop :=
  ImpExistsAnd (fun i => Sum.elim c c' i (.inl true) = 1) (fun i => Sum.elim c c' i (.inl false))
    (fun i k => Sum.elim c c' i (.inr k)) (Sum.elim v v')

variable {cd : ℕ → finAbbrevEq → F} {S : J → Prop}

lemma pred_and_inl_true (c : J → Bool ⊕ finAbbrevEq → F) (c' : J' → Bool ⊕ finAbbrevEq → F) :
    Pred44 cd c c' ∧ (∀ j, c j (.inl true) = 1 ↔ S j) ↔ c = elimEqGtCondIndic cd S ∧ c' = elimEqGt21 cd S := by
  constructor
  · rintro ⟨h, e⟩
    rwa [Pred44, funext fun j => propext (e j)] at h
  · rintro ⟨rfl, rfl⟩
    have e : ∀ j, elimEqGtCondIndic cd S j (.inl true) = 1 ↔ S j := fun j => indic_eq_one_iff
    exact ⟨by rw [Pred44, funext fun j => propext (e j)]; exact ⟨rfl, rfl⟩, e⟩

lemma eq_of_eqGt_elimEq (hS : fn50 S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b) (v : J → Y)
    (v' : J' → Y) : EqGtElimInlTrue (elimEqGtCondIndic cd S) (elimEqGt21 cd S) v v' ↔ ∀ j j', S j → fn262 S j = equivFinLemmaLt j' → v j = v' j' := by
  have lt : ∀ j, S j → fn262 S j < card J' := fun j h => (lt_abs h).trans_le hS
  simp only [EqGtElimInlTrue, ImpExistsAnd, Sum.forall, Sum.exists, Sum.elim_inl, Sum.elim_inr, elimEqGtCondIndic, elimEqGt21, cond, indic_eq_one_iff]
  constructor
  · rintro ⟨H, -⟩ j j' a e
    obtain ⟨m, -, -, r, -⟩ | ⟨m, -, -, -, q, -, u⟩ := H j a
    · exact absurd rfl r
    · obtain h | h := u j' (e ▸ lt_abs a) (by rw [e])
      · exact absurd h (by simp)
      · rw [q, Sum.inr.inj h]
  · intro H
    refine ⟨fun j a => ?_, fun j' a => ?_⟩
    · obtain ⟨j', e⟩ := equivFin_eq (lt j a)
      refine .inr ⟨j', e ▸ lt_abs a, by rw [e], zero_ne_one, H j j' a e.symm, fun i b t => ?_, fun i b t => ?_⟩
      · exact .inl (congrArg _ (aux54 b a (hcd _ (lt j a) _ (lt i b) t).symm))
      · exact .inr (congrArg _ (eq582 ((hcd _ (lt j a) _ (equivFin_lt_card i) t).symm.trans e.symm)))
    · obtain ⟨j, b, e⟩ := and_eq4 a
      refine .inl ⟨j, b, by rw [e], one_ne_zero, (H j j' b e).symm, fun i b' t => ?_, fun i b' t => ?_⟩
      · exact .inr (congrArg _ (aux54 b' b ((hcd _ (equivFin_lt_card j') _ (lt i b') t).symm.trans e.symm)))
      · exact .inl (congrArg _ (eq582 (hcd _ (equivFin_lt_card j') _ (equivFin_lt_card i) t).symm))

lemma indic_imp_eq_equivFin [Fintype Y] [Zero Y] (hS : fn50 S ≤ card J') (p : J → Y) (V : Y → GroupRing) :
    ∑ y : J' → Y, indic (∀ j j', S j → fn262 S j = equivFinLemmaLt j' → p j = y j') *
      ∏ j', (if equivFinLemmaLt j' < fn50 S then V (y j') else indic (y j' = 0)) = ∏ j, if S j then V (p j) else 1 := by
  have one : ∀ j' : J', ∑ v : Y, indic (∀ j, S j → fn262 S j = equivFinLemmaLt j' → p j = v) *
      (if equivFinLemmaLt j' < fn50 S then V v else indic (v = 0)) =
      (existsAndEq S (equivFinLemmaLt j')).elim 1 fun j => if S j then V (p j) else 1 := fun j' => by
    rcases e : existsAndEq S (equivFinLemmaLt j') with _ | j
    · have h := existsAnd_eq_none_iff.1 e
      have : ∀ v, ∀ j, S j → fn262 S j = equivFinLemmaLt j' → p j = v := fun v j a b => absurd (lt_abs a) (b ▸ h.not_gt)
      simpa [indic_eq_one (this _), h.not_gt] using sum_indic_eq_mul_eq2 (K := GroupRing) (0 : Y) fun _ => 1
    · obtain ⟨a, b⟩ := existsAnd_eq_some_iff.1 e
      have : ∀ v, (∀ i, S i → fn262 S i = equivFinLemmaLt j' → p i = v) ↔ p j = v := fun v =>
        ⟨fun h => h j a b, fun h i a' b' => by rwa [aux54 a' a (b'.trans b.symm)]⟩
      have l : equivFinLemmaLt j' < fn50 S := b ▸ lt_abs a
      simp [this, l, a]
  rw [← prod_elim_one_eq (fun j' : J' => existsAndEq S (equivFinLemmaLt j')) _ fun j h => ?_]
  · simp only [← one, ← sum_prod_eq_prod]
    refine sum_congr rfl fun y _ => ?_
    rw [prod_mul_distrib, prod_indic_eq_indic, indic_eq_indic forall_comm]
  · have a : S j := by_contra fun a => h (by simp [a])
    obtain ⟨j', e⟩ := equivFin_eq ((lt_abs a).trans_le hS)
    exact ⟨j', existsAnd_eq_some_iff.2 ⟨a, e.symm⟩, fun i q => eq582 ((existsAnd_eq_some_iff.1 q).2.symm.trans e.symm)⟩

def eqOneIndic (f3 : (P ⊕ W₀ → F) → GroupRing) (a : F) (p : P → F) (w : W₀ → F) : GroupRing :=
  if a = 1 then indic (w = 0) else f3 (Sum.elim p w)
def eqOneElim (f3 : (P ⊕ W₀ → F) → GroupRing) (a : F) (p : P → F) (w : W₀ → F) : GroupRing :=
  if a = 1 then f3 (Sum.elim p w) else indic (p = 0 ∧ w = 0)

variable [Fintype P] [Fintype W₀] [Fintype W₁] [Fintype finAbbrevEq]

lemma sum_eqOne_indic_mul (f3 : (P ⊕ W₀ → F) → GroupRing) {E : (W₀ → F) → GroupRing} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, eqOneIndic f3 (indic s) p w * E w = if s then 1 else ∑ w, f3 (Sum.elim p w) * E w := by
  by_cases a : s <;> simp [eqOneIndic, a, h]
lemma sum_eqOne_indic_mul_eq_sum_elim (f3 : (P ⊕ W₀ → F) → GroupRing) {E : (W₀ → F) → GroupRing} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, eqOneElim f3 (indic s) p w * E w = if s then ∑ w, f3 (Sum.elim p w) * E w else indic (p = 0) := by
  by_cases a : s
  · simp [eqOneElim, a]
  · by_cases b : p = 0 <;> simp [eqOneElim, a, b, h]

def eq44 (cd : ℕ → finAbbrevEq → F) (R₀ : (P ⊕ W₀ → F) → GroupRing) (R₁ : (P ⊕ W₁ → F) → GroupRing) (S : J → Prop) (p : J → P → F)
    (c : J → Bool ⊕ finAbbrevEq → F) (c' : J' → Bool ⊕ finAbbrevEq → F) (y : J' → P → F) (w : J → W₀ → F) (w' : J' → W₁ → F) : GroupRing :=
  indic (Pred44 cd c c') * ((∏ j, indic (c j (.inl true) = 1 ↔ S j) * eqOneIndic R₀ (c j (.inl true)) (p j) (w j)) *
    ∏ j', eqOneElim R₁ (c' j' (.inl true)) (y j') (w' j'))

theorem sum_mul_indic_eqGt (hS : fn50 S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b)
    (R₀ : (P ⊕ W₀ → F) → GroupRing) (R₁ : (P ⊕ W₁ → F) → GroupRing) {E₀ : (W₀ → F) → GroupRing} {E₁ : (W₁ → F) → GroupRing} (h₀ : E₀ 0 = 1)
    (h₁ : E₁ 0 = 1) {elimEqGt5 : (P → F) → Y} (hp : elimEqGt5.Injective) (p : J → P → F) :
    ∑ c, ∑ c' : J' → Bool ⊕ finAbbrevEq → F, ∑ y, ∑ w, ∑ w', eq44 cd R₀ R₁ S p c c' y w w' *
      (indic (EqGtElimInlTrue c c' (fun j => elimEqGt5 (p j)) fun j => elimEqGt5 (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      ∏ j, if S j then ∑ w, R₁ (Sum.elim (p j) w) * E₁ w else ∑ w, R₀ (Sum.elim (p j) w) * E₀ w := by
  have split : ∀ c (c' : J' → Bool ⊕ finAbbrevEq → F) y w w', eq44 cd R₀ R₁ S p c c' y w w' *
      (indic (EqGtElimInlTrue c c' (fun j => elimEqGt5 (p j)) fun j => elimEqGt5 (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      indic (c = elimEqGtCondIndic cd S) * (indic (c' = elimEqGt21 cd S) * (indic (EqGtElimInlTrue c c' (fun j => elimEqGt5 (p j)) fun j => elimEqGt5 (y j)) *
        ((∏ j, eqOneIndic R₀ (c j (.inl true)) (p j) (w j) * E₀ (w j)) *
          ∏ j, eqOneElim R₁ (c' j (.inl true)) (y j) (w' j) * E₁ (w' j)))) := fun c c' y w w' => by
    rw [← mul_assoc (indic (c = _)), indic_mul_indic_eq_indic_and, ← indic_eq_indic (pred_and_inl_true c c'), ← indic_mul_indic_eq_indic_and]
    simp only [eq44, prod_mul_distrib, prod_indic_eq_indic]
    ring
  simp only [split, ← mul_sum, ← sum_mul, sum_indic_eq_mul_eq2]
  rw [sum_prod_eq_prod fun j w => eqOneIndic R₀ (elimEqGtCondIndic cd S j (.inl true)) (p j) w * E₀ w]
  simp only [fun y : J' → P → F => sum_prod_eq_prod fun j w => eqOneElim R₁ (elimEqGt21 cd S j (.inl true)) (y j) w * E₁ w]
  simp only [eq_of_eqGt_elimEq hS hcd, hp.eq_iff, elimEqGtCondIndic, elimEqGt21, Sum.elim_inl, cond, sum_eqOne_indic_mul _ h₀, sum_eqOne_indic_mul_eq_sum_elim _ h₁,
    mul_left_comm (indic _), ← mul_sum]
  rw [indic_imp_eq_equivFin hS p fun v => ∑ w, R₁ (Sum.elim v w) * E₁ w, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by split_ifs <;> simp

end NSEqGtElim2
end
end CoreLib.Counting
