module

public import Arithmetic.CoreLib.Counting.ExistsTermImpBool
public import Arithmetic.CoreLib.Counting.NrmLeNrm

@[expose] public section

namespace CoreLib.Counting.NSAux
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {l : ℕ} {Λ Λ' : Type}

def prodEqGtDefImpFintype (V : Val) (φ : @finImpSignType V) (u : @fn294 V → Term l) : GroupRing := ∏ p, @finImpSignType.ev V φ fun r => u r p

def PredProdEqLemma (𝓜 : ImpFintypeBase l) (V : Val) : Prop := ∀ φ : @finImpSignType V, 𝓜.Pred7 (@fn294 V) (prodEqGtDefImpFintype V φ)

lemma pred_eq_gt_eq_gt_elim_zero {𝓜 : ImpFintypeBase l} {f : (Λ → Term l) → GroupRing} (h : 𝓜.Pred7 Λ f) (r : Λ → Option Λ') (t : Λ → BoolCube l) :
    𝓜.Pred7 Λ' fun a => f fun i p => (r i).elim 0 a (p + t i) := by
  obtain ⟨k, arg, sh, h⟩ := h
  refine ⟨k, fun i => (arg i).bind r, fun i => sh i + (arg i).elim 0 t, fun a => (h _).trans ?_⟩
  congr 1
  funext i p
  dsimp only
  cases arg i with
  | none => rfl
  | some j => simp [add_assoc]

lemma pred_base (𝓜 : ImpFintypeBase l) (k : 𝓜.fn298) : 𝓜.Pred7 (𝓜.fn294 k) (𝓜.base k) := ⟨k, some, fun _ => 0, fun a => by simp⟩

lemma boolCube_pow_prodEq (V : Val) (φ : @finImpSignType V) : @BoolCubeImpEqGtEq V _ l (2 ^ l) (prodEqGtDefImpFintype V φ) := by
  refine ⟨Empty, BoolCube l, inferInstance, inferInstance, fun p r => .inl (r, p), fun _ => φ, by simp, by simp,
    fun x => ?_⟩
  simp [prodEqGtDefImpFintype]

lemma PredProdEqLemma.one_one2 {𝓜 : ImpFintypeBase l} {V : Val} (h : PredProdEqLemma 𝓜 V) (q : F → F → Prop) (i j : Option Λ) :
    𝓜.Pred7 Λ fun a => indic (∀ p, q (i.elim 0 a p) (j.elim 0 a p)) := by
  have := pred_eq_gt_eq_gt_elim_zero (h (.inl fun w => if q (w 0) (w 1) then 1 else 0)) (Sum.elim ![i, j, none] fun _ => none) 0
  convert this using 2 with a
  simp only [prodEqGtDefImpFintype, finImpSignType.ev, ← prod_indic_eq_indic, Sum.elim_inl, Pi.zero_apply, add_zero]
  refine prod_congr rfl fun p _ => ?_
  by_cases e : q (i.elim 0 a p) (j.elim 0 a p) <;> simp [e]

def EqOneOr (𝓜 : ImpFintypeBase l) (D field53 i : ℕ) (Λ : Type) (f : (Λ → Term l) → GroupRing) : Prop :=
  (f = 1 ∨ 𝓜.Pred7 Λ f) ∧ (∀ a, SupportedBetween 0 i (f a)) ∧ ∀ a, nrm D (f a) ≤ 2 ^ field53

section
variable {𝓜 : ImpFintypeBase l} {D field53 i : ℕ} {V : Val}
lemma EqOneOr.eq_gt_eq_gt2 {f : (Λ → Term l) → GroupRing} (h : EqOneOr 𝓜 D field53 i Λ f) (r : Λ → Option Λ') :
    EqOneOr 𝓜 D field53 i Λ' fun a => f fun j => (r j).elim 0 a := by
  refine ⟨h.1.imp (fun e => by rw [e]; rfl) fun h => ?_, fun a => h.2.1 _, fun a => h.2.2 _⟩
  simpa using pred_eq_gt_eq_gt_elim_zero h r 0
lemma EqOneOr.aux519 {f : (Λ → Term l) → GroupRing} (h : f = 1 ∨ 𝓜.Pred7 Λ f) (hs : ∀ a, ExistsSignTypeEq (f a)) : EqOneOr 𝓜 D field53 i Λ f :=
  ⟨h, fun a => (hs a).f670928, fun a => (hs a).nrm_le2.trans (one_le_pow₀ one_le_two)⟩
lemma EqOneOr.one_one : EqOneOr 𝓜 D field53 i Λ 1 := .aux519 (.inl rfl) fun _ => .one_one
lemma EqOneOr.eq (h : PredProdEqLemma 𝓜 V) (j k : Λ) : EqOneOr 𝓜 D field53 i Λ fun a => indic (a j = a k) :=
  .aux519 (.inr (by simpa [funext_iff] using h.one_one2 Eq (some j) (some k))) fun _ => .indic _
lemma EqOneOr.fn274 (h : PredProdEqLemma 𝓜 V) (c : GroupRing) (hc : c = 0 ∨ c = 1) : EqOneOr 𝓜 D field53 i Λ fun _ => c := by
  rcases hc with rfl | rfl
  · exact .aux519 (.inr (by simpa using h.one_one2 (fun _ _ => False) none none)) fun _ => .trivObj
  · exact .one_one
lemma EqOneOr.mono {i'} {f : (Λ → Term l) → GroupRing} (e : i ≤ i') (h : EqOneOr 𝓜 D field53 i Λ f) : EqOneOr 𝓜 D field53 i' Λ f :=
  ⟨h.1, fun a => (h.2.1 a).mono le_rfl e, h.2.2⟩
lemma EqOneOr.eq35 (h : PredProdEqLemma 𝓜 V) (hV : V.IsValid D 0 i) (hm : 2 * 2 ^ l ≤ field53) (φ : @finImpSignType V) (r : @fn294 V → Λ)
    (t : @fn294 V → BoolCube l) : EqOneOr 𝓜 D field53 i Λ fun a => prodEqGtDefImpFintype V φ fun j p => a (r j) (p + t j) :=
  ⟨.inr (pred_eq_gt_eq_gt_elim_zero (h φ) (fun j => some (r j)) t),
    fun a => fn163.f670928 (boolCube_pow_prodEq V φ) hV fun q => a (r q.1) (q.2 + t q.1),
    fun a => (fn163.nrm_le2 (boolCube_pow_prodEq V φ) hV fun q => a (r q.1) (q.2 + t q.1)).trans
      (pow_le_pow_right₀ one_le_two hm)⟩
lemma card_term_le_pow : card (Term l) ≤ 2 ^ 2 ^ l := by simp
end

abbrev eqTermPred {𝓜 : ImpFintypeBase l} {V : Val} (h : PredProdEqLemma 𝓜 V) (D field53 : ℕ) : FintypeZeroPred where
  W := Term l
  Pred7 := EqOneOr 𝓜 D field53
  eq_gt_eq_gt2 := EqOneOr.eq_gt_eq_gt2
  eq := EqOneOr.eq h
  fn274 := EqOneOr.fn274 h
  mono := EqOneOr.mono
  D := D
  field53 := field53
  lw := 2 ^ l
  f670928 h := h.2.1
  nrm h := h.2.2
  card := card_term_le_pow

section
variable {H G : Type} [Fintype H] [Fintype G] {β ld : ℕ}
abbrev boolTriDef (H : Type) := (Bool × (Bool ⊕ Bool) × Bool) ⊕ H × Tri × H
def fn85 (H G : Type) [Fintype H] (β ld : ℕ) : boolTriDef H → Type
  | .inl k => Bool × Fin 4 ⊕ Fin (elimEqGtEqCond k.1 k.2.1)
  | .inr k => Bool × Fin β ⊕ (Bool × G) × Fin (elimAddOne (card H) β ld k.2.1)
instance : ∀ k, Fintype (fn85 H G β ld k)
  | .inl _ => inferInstanceAs (Fintype (_ ⊕ _))
  | .inr _ => inferInstanceAs (Fintype (_ ⊕ _))
def absInlEq14 (A : rowBoolImp (Term l)) (B : H → triImpBool (Term l) H G β ld) : ∀ k, (fn85 H G β ld k → Term l) → GroupRing
  | .inl k => A k.1 k.2.1 k.2.2
  | .inr k => B k.1 k.2.1 k.2.2
lemma card_le_add_mul (k : boolTriDef H) : card (fn85 H G β ld k) ≤ 16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)) := by
  rcases k with ⟨x, y, w⟩ | ⟨q, s, v⟩
  · show card (Bool × Fin 4 ⊕ Fin (elimEqGtEqCond x y)) ≤ _
    have : elimEqGtEqCond x y ≤ 8 := by revert x y; decide
    simp; omega
  · show card (Bool × Fin β ⊕ (Bool × G) × Fin (elimAddOne (card H) β ld s)) ≤ _
    have : elimAddOne (card H) β ld s ≤ ld + 1 + 2 * β * card H := by cases s <;> simp [elimAddOne]
    have := Nat.mul_le_mul_left (2 * card G) this
    simp; omega

def eqElimEqGtEq (V : Val) {J : Type} [Fintype J] (A : J → rowBoolImp (Term l)) (B : J → H → triImpBool (Term l) H G β ld) : ImpFintypeBase l where
  fn298 := @finImpSignType V ⊕ J × boolTriDef H
  fn294 := Sum.elim (fun _ => @fn294 V) fun k => fn85 H G β ld k.2
  addLePow := fun | .inl _ => inferInstanceAs (Fintype (@fn294 V)) | .inr k => inferInstanceAs (Fintype (fn85 H G β ld k.2))
  base := fun | .inl φ => prodEqGtDefImpFintype V φ | .inr k => absInlEq14 (A k.1) (B k.1) k.2
end

theorem of_exists9 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H) (β ld : ℕ)
    {h6 V : Val} {D i₀ s m : ℕ} {p : AbbrevTriEq} (hD : 0 < D) (hle : h6.Le V) (hs : 2 ^ l ≤ s)
    (hg : ∀ j, i₀ ≤ j → j < i₀ + m → @ExistsTermExistsBool V D j p l s ∧ @ExistsTermImpBool V D j p l s _ _ _ _ _ fl β ld) :
    ∃ (𝓜 : ImpFintypeBase l) (h : PredProdEqLemma 𝓜 h6), card 𝓜.fn298 ≤ card (@finImpSignType h6) + m * (16 + 3 * card H ^ 2) ∧
      (∀ k, card (𝓜.fn294 k) ≤ h6.a + (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)))) ∧
      (∀ k, @BoolCubeImpEqGtEq V _ _ s (𝓜.base k)) ∧
      ∀ D' ≥ D, ∀ j, i₀ ≤ j → j < i₀ + m → ExistsExistsBoolAnd (eqTermPred h D' (2 * s)) p j ∧ ExistsImpBoolAdd (eqTermPred h D' (2 * s)) p j fl β ld := by
  have hg' := fun j : Fin m => hg (i₀ + j) (Nat.le_add_right ..) (by omega)
  choose A a1 a2 using fun j => (hg' j).1
  choose B mulPowLe2 mulPow2 using fun j => (hg' j).2
  refine ⟨eqElimEqGtEq h6 A B, fun φ => pred_base (eqElimEqGtEq h6 A B) (.inl φ), ?_, ?_, ?_, fun D' hD' j h1 h2 => ?_⟩
  · refine Fintype.card_sum.trans_le (Nat.add_le_add_left ?_ _)
    simp [Tri, sq, mul_comm, mul_assoc]
  · rintro (φ | k)
    · show card (Fin 3 ⊕ Fin h6.a) ≤ _
      simp; omega
    · exact (card_le_add_mul k.2).trans (Nat.le_add_left ..)
  · rintro (φ | ⟨j, k | k⟩)
    exacts [@aux523 V _ _ _ _ (fn163.lift' hle (boolCube_pow_prodEq h6 φ)) hs, (a2 j ..).1, (mulPow2 j ..).1]
  · obtain ⟨j, rfl⟩ : ∃ j' : Fin m, j = i₀ + j' := ⟨⟨j - i₀, by omega⟩, by simp; omega⟩
    have key : ∀ k : boolTriDef H, (∀ a, SupportedBetween (i₀ + j) (i₀ + j + 1) (absInlEq14 (A j) (B j) k a) ∧
        nrm D (absInlEq14 (A j) (B j) k a) ≤ 2 ^ (2 * s)) → EqOneOr (eqElimEqGtEq h6 A B) D' (2 * s) (i₀ + j + 1) _ (absInlEq14 (A j) (B j) k) :=
      fun k h => ⟨.inr (pred_base (eqElimEqGtEq h6 A B) (.inr (j, k))), fun a => (h a).1.mono zero_le le_rfl,
        fun a => (nrm_le_nrm3 hD hD' _).trans (h a).2⟩
    exact ⟨⟨A j, (a1 j).imp fun ψ h => ⟨fun x => (h.1 x).aux139 hD hD', h.2⟩,
        fun row st side => key (.inl (row, st, side)) (a2 j row st side).2⟩,
      fun q => ⟨B j q, fun x => (mulPowLe2 j q x).aux139 hD hD', fun st v => key (.inr (q, st, v)) (mulPow2 j q st v).2⟩⟩

end
end CoreLib.Counting.NSAux
