module

public import Arithmetic.CoreLib.Counting.ElimEqGtNoneEq
public import Arithmetic.CoreLib.Counting.StructMulPowBool

@[expose] public section

namespace CoreLib.Counting.ParMemStruct
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section

variable {l a h6 : ℕ} {𝓜 : ImpFintypeBase l} (e : ∀ k, 𝓜.fn294 k ↪ Fin (a + 1)) (cd : 𝓜.fn298 → Fin h6 → F)
variable {X Λ C T boolCubeFinAdd : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype boolCubeFinAdd] {J M : ℕ} (γ : ℕ)
variable (st : X → Λ → Option (Option T)) (op : X → C → (Λ → Term l) → GroupRing)

abbrev Factor (boolCubeFinAdd : Type) (J M : ℕ) (j : Fin (J + 1)) : Type := boolCubeFinAdd × Fin (2 ^ (M - j))
def ActOnDefExistsAnd (v : X) : Bool → C ⊕ Λ → Prop := actOn (st v) (op v)
def existsAndFactorOne (j : boolCubeFinAdd) (p : finAddOneFinPow J M) : Option X := existsAndAndOne γ (ActOnDefExistsAnd st op) (Factor boolCubeFinAdd J M) ⟨p.1, j, p.2⟩
def oneBindEq (j : boolCubeFinAdd) (s : finPowOne J M) : Option T :=
  (existsAndFactorOne γ st op j s.1).bind fun v => (existsAndEq (ActOnDefExistsAnd st op v true) s.2).bind (elimEqGtNoneEq (st v))
def oneElimZero (cl : Option Λ ↪ (Fin J → F)) (j : boolCubeFinAdd) (y : Pred67 J M γ h6 l (a + 1)) : F :=
  (existsAndFactorOne γ st op j y.1).elim 0 fun v => (existsAndEq (ActOnDefExistsAnd st op v y.2.1) y.2.2.1).elim 0 (elimEqGtZeroElim e cd (st v) (op v) cl) y.2.2.2
def ExistsOneEqSomeVariable (boolCubeFinAdd : Type) [Fintype boolCubeFinAdd] (J M : ℕ) : Prop := ∀ v, ∃! p : boolCubeFinAdd × finAddOneFinPow J M, existsAndFactorOne γ st op p.1 p.2 = some v

variable {γ st op}

lemma card_factor_boolCube_mul (h : J ≤ M) (j : Fin (J + 1)) : card (Factor boolCubeFinAdd J M j) * 2 ^ j.1 = card boolCubeFinAdd * 2 ^ M := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

lemma existsOne_boolCube (hγ : 1 ≤ γ) (hM : J ≤ M) (h1 : card (C ⊕ Λ) ≤ 2 ^ J)
    (h : 2 * ∑ v, (γ * (1 + fn50 (ActOnDefExistsAnd st op v true)) + fn50 (ActOnDefExistsAnd st op v false)) ≤ card boolCubeFinAdd * (2 ^ M * γ)) :
    ExistsOneEqSomeVariable γ st op boolCubeFinAdd J M := fun v => by
  obtain ⟨⟨c, j, p⟩, hp, hu⟩ := existsAnd_eq_some (Pl := Factor boolCubeFinAdd J M) hγ h1
    (fun j => by rwa [← mul_assoc, card_factor_boolCube_mul hM, mul_assoc]) v
  exact ⟨(j, ⟨c, p⟩), hp, fun ⟨j', c', p'⟩ h => by cases hu ⟨c', j', p'⟩ h; rfl⟩

lemma actOn_le_pow_one {j : boolCubeFinAdd} {p : finAddOneFinPow J M} {v : X} (h : existsAndFactorOne γ st op j p = some v) (b : Bool) :
    fn50 (ActOnDefExistsAnd st op v b) ≤ 2 ^ p.1.1 * cond b 1 γ := le_pow_one_mul h b

lemma oneBind_eq_some_iff {j : boolCubeFinAdd} {s : finPowOne J M} {t : T} : oneBindEq γ st op j s = some t ↔ ∃ v i, existsAndFactorOne γ st op j s.1 = some v ∧
    existsAndEq (ActOnDefExistsAnd st op v true) s.2 = some (.inr i) ∧ st v i = some (some t) := by
  simp [oneBindEq, Option.bind_eq_some_iff, elimEqGtNoneEq, Option.join_eq_some_iff]

lemma eq575 (h : ExistsOneEqSomeVariable γ st op boolCubeFinAdd J M) {s s' : boolCubeFinAdd × finPowOne J M} {v : X} {i : C ⊕ Λ}
    (c : existsAndFactorOne γ st op s.1 s.2.1 = some v) (d : existsAndEq (ActOnDefExistsAnd st op v true) s.2.2 = some i)
    (c' : existsAndFactorOne γ st op s'.1 s'.2.1 = some v) (d' : existsAndEq (ActOnDefExistsAnd st op v true) s'.2.2 = some i) : s = s' := by
  obtain ⟨j, p, s⟩ := s
  obtain ⟨j', p', s'⟩ := s'
  cases (h v).unique (y₁ := (j, p)) (y₂ := (j', p')) c c'
  rw [show s = s' from Fin.ext (eq591 d d')]

lemma exists_boolCube_finPow_oneBind (h : ExistsOneEqSomeVariable γ st op boolCubeFinAdd J M) (t : T) :
    (∃ (j : boolCubeFinAdd) (s : finPowOne J M), oneBindEq γ st op j s = some t) ↔ ∃ v i, st v i = some (some t) := by
  refine ⟨fun ⟨j, s, h⟩ => let ⟨v, i, h⟩ := oneBind_eq_some_iff.1 h; ⟨v, i, h.2.2⟩, fun ⟨v, i, hi⟩ => ?_⟩
  obtain ⟨⟨j, p⟩, hp, -⟩ := h v
  obtain ⟨s, hs⟩ := (iff_exists_fin_existsAnd (actOn_le_pow_one hp true) (.inr i)).1 (by simp [ActOnDefExistsAnd, actOn, elimEqGtNoneEq, hi])
  exact ⟨j, ⟨p, s⟩, oneBind_eq_some_iff.2 ⟨v, i, hp, hs, hi⟩⟩

lemma boolCube_finPow_oneBind_ne (h : ExistsOneEqSomeVariable γ st op boolCubeFinAdd J M) (t : T) :
    (∀ (j : boolCubeFinAdd) (s : finPowOne J M), oneBindEq γ st op j s ≠ some t) ↔ ∀ v i, st v i ≠ some (some t) := by
  simp only [ne_eq, ← not_exists, exists_boolCube_finPow_oneBind h]

lemma oneBind_one_eq_some (h : ExistsOneEqSomeVariable γ st op boolCubeFinAdd J M) {t : T} (ht : ∃! p : X × Λ, st p.1 p.2 = some (some t)) :
    ∃! s : boolCubeFinAdd × finPowOne J M, oneBindEq γ st op s.1 s.2 = some t := by
  obtain ⟨p, hp, hu⟩ := ht
  obtain ⟨j, s, hs⟩ := (exists_boolCube_finPow_oneBind h t).2 ⟨_, _, hp⟩
  refine ⟨(j, s), hs, fun s' hs' => ?_⟩
  obtain ⟨v, i, c1, c2, x2⟩ := oneBind_eq_some_iff.1 hs
  obtain ⟨v', i', d1, d2, d3⟩ := oneBind_eq_some_iff.1 hs'
  cases (hu (v, i) x2).trans (hu (v', i') d3).symm
  exact eq575 h d1 d2 c1 c2

lemma boolCube_finPow_abs_exists (h : ExistsOneEqSomeVariable γ st op boolCubeFinAdd J M) {A : Type} (S : A → T) :
    #{s : boolCubeFinAdd × finPowOne J M | ∃ t, oneBindEq γ st op s.1 s.2 = some (S t)} ≤
      #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (S t))} := by
  refine card_le_card_of_forall_subsingleton' (fun (p : X × Λ) (s : boolCubeFinAdd × finPowOne J M) => existsAndFactorOne γ st op s.1 s.2.1 = some p.1 ∧
    existsAndEq (ActOnDefExistsAnd st op p.1 true) s.2.2 = some (.inr p.2)) (fun s hs => ?_) fun p _ s hs s' hs' => ?_
  · obtain ⟨t, ht⟩ := (mem_filter.1 hs).2
    obtain ⟨v, i, c1, c2, x2⟩ := oneBind_eq_some_iff.1 ht
    exact ⟨(v, i), mem_filter.2 ⟨mem_univ _, t, x2⟩, c1, c2⟩
  · exact eq575 h hs.2.1 hs.2.2 hs'.2.1 hs'.2.2

lemma ofNat_pow_mul_add (hγ : 1 ≤ γ) (j : Fin (J + 1)) (b : Bool) (s : Fin (2 ^ j.1 * cond b 1 γ)) :
    (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s :=
  Nat.mod_eq_of_lt (s.2.trans (Nat.lt_succ_of_le (Nat.mul_le_mul (pow_le_pow12 (by omega)) (by cases b <;> simp [hγ]))))

def sumImpTerm (st : X → Λ → Option (Option T)) (op : X → C → (Λ → Term l) → GroupRing) (x : T → Term l) (v : X) : GroupRing :=
  ∑ w : Λ → Term l, indic (∀ i, IsSaturated x (st v i) (w i)) * ∏ c, op v c w

lemma prodIndic_elim_oneElim_eq {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    (h8 : ∀ v c, op v c = 1 ∨ 𝓜.Pred7 Λ (op v c)) (x : T → Term l) (j : boolCubeFinAdd) :
    prodIndicFin e cd J M γ (Sum.elim (oneElimZero e cd γ st op cl j) fun p => (oneBindEq γ st op j p.1).elim 0 x p.2) =
      ∏ p : finAddOneFinPow J M, (existsAndFactorOne γ st op j p).elim 1 (sumImpTerm st op x) := by
  simp only [prodIndicFin, Sum.elim_inl, Sum.elim_inr, oneElimZero, oneBindEq, ofNat_pow_mul_add hγ _ true, ofNat_pow_mul_add hγ _ false]
  refine prod_congr rfl fun p _ => ?_
  rcases hp : existsAndFactorOne γ st op j p with _ | v
  · refine (indic_eq_gt_elim e cd (C := C) (fun _ => none) (fun _ => 1) (fun _ => none) (fun _ => none) hl hc h0
      (fun _ => .inl rfl) (by rintro (_ | _) <;> simp [actOn]) (by rintro (_ | _) <;> simp [actOn, elimEqGtNoneEq]) (by simp)
      x).trans ?_
    simpa [IsSaturated, funext_iff] using sum_indic_eq_mul_eq2 (K := GroupRing) (0 : Λ → Term l) fun _ => 1
  · simp only [Option.elim_some, Option.bind_some]
    exact indic_eq_gt_elim e cd (st v) (op v) (fun s : Fin (2 ^ p.1.1 * γ) => existsAndEq (ActOnDefExistsAnd st op v false) s)
      (fun s : Fin (2 ^ p.1.1 * 1) => existsAndEq (ActOnDefExistsAnd st op v true) s) hl hc h0 (h8 v) (iff_exists_fin_existsAnd (actOn_le_pow_one hp false))
      (iff_exists_fin_existsAnd (actOn_le_pow_one hp true)) (fun _ _ _ p q => Fin.ext (eq591 p q)) x

lemma prod_boolCube_prodIndic_elim (h : ExistsOneEqSomeVariable γ st op boolCubeFinAdd J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ) (h8 : ∀ v c, op v c = 1 ∨ 𝓜.Pred7 Λ (op v c)) (x : T → Term l) :
    ∏ j : boolCubeFinAdd, prodIndicFin e cd J M γ (Sum.elim (oneElimZero e cd γ st op cl j) fun p => (oneBindEq γ st op j p.1).elim 0 x p.2) =
      ∏ v, sumImpTerm st op x v := by
  simp only [prodIndic_elim_oneElim_eq e cd hl hc h0 hγ h8]
  rw [← Fintype.prod_prod_type']
  exact prod_elim_one_eq (fun q : boolCubeFinAdd × finAddOneFinPow J M => existsAndFactorOne γ st op q.1 q.2) _ fun v _ => h v

lemma sum_actOn_false_eq : ∑ v, fn50 (ActOnDefExistsAnd st op v false) =
    #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} := by
  simp only [fn50, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, sum_add_distrib]
  rw [add_comm]
  congr!

lemma sum_actOn_true_eq : ∑ v, fn50 (ActOnDefExistsAnd st op v true) = #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} := by
  simp only [fn50, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  simp [ActOnDefExistsAnd, actOn, elimEqGtNoneEq, Option.ne_none_iff_exists', Option.join_eq_some_iff]

lemma abs_exists_one_eq {fn286 optionBoolOption : Type} [Fintype fn286] {st : X → Λ → Option (Option (fn286 ⊕ optionBoolOption))}
    (h : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o))) :
    #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} ≤
      card fn286 + #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} := by
  refine le_trans (card_le_card fun p hp => ?_) ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_image_le (s := univ) (f := fun o => (h o).choose)) _))
  obtain ⟨o | t, ht⟩ := (mem_filter.1 hp).2
  · exact mem_union_left _ (mem_image.2 ⟨o, mem_univ _, ((h o).choose_spec.2 p ht).symm⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, t, ht⟩)

lemma sum_mul_one_add {Z : ℕ} (hγ : 1 ≤ γ) (eqGt5 : 1 ≤ Z) (h : card (C ⊕ Λ) ≤ 2 * Z) :
    ∑ v, (γ * (1 + fn50 (ActOnDefExistsAnd st op v true)) + fn50 (ActOnDefExistsAnd st op v false)) ≤ card X * (5 * Z * γ) := by
  refine sum_le_card_nsmul univ _ _ fun v _ => ?_
  have h1 : fn50 (ActOnDefExistsAnd st op v true) ≤ 2 * Z := (card_le_univ _).trans h
  have h2 : fn50 (ActOnDefExistsAnd st op v false) ≤ 2 * Z := (card_le_univ _).trans h
  nlinarith [Nat.mul_le_mul_left γ h1, Nat.mul_le_mul_right Z hγ, Nat.mul_le_mul_left γ eqGt5]

end
end CoreLib.Counting.ParMemStruct
