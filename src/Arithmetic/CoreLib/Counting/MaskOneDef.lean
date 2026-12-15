module

public import Arithmetic.CoreLib.Counting.CardAddCardAdd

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

namespace NSAnd2

def ElimTrueEq (ch : Option Bool) (v v' : Fin 4) : Prop := ch.elim True fun b => condZeroOne v b = condZeroOne v' b
def Pred29 {E : Type} (m : Option Bool → E → F) (d : Fin 4 → E → F) : Prop :=
  ∀ ch e, m ch e = 1 → ∀ v v', ElimTrueEq ch v v' → d v e = d v' e

structure ImpImp4 (St E fn298 Y : Type) where
  mask : St → Option Bool → E → F
  flag : St → fn298 → F
  τ : Fin 4 → St → (Y → F) → (E → F) → SignType × ℤ

namespace ImpImp4
variable {St α1 E fn298 Y α2 eqGtOneSubWindowInd ι : Type} [Fintype E] [Fintype α2] [Fintype fn298] (S : ImpImp4 St E fn298 Y)

def term (i : ℕ) (st : St) (x : Fin 4 → Y → F) : GroupRing :=
  ∑ d : Fin 4 → E → F, indic (Pred29 (S.mask st) d) * ∏ v, mono i (S.τ v st (x v) (d v))
def EqGtFlag (Q : fn298 → ℕ → Prop) (st : α2 → St) : Prop := ∀ k, Q k (wt fun b => S.flag (st b) k)
def fn212 [Fintype St] (i : ℕ) (Q : fn298 → ℕ → Prop) (x : α2 → Fin 4 → Y → F) : GroupRing :=
  ∑ st : α2 → St, indic (S.EqGtFlag Q st) * ∏ b, S.term i (st b) (x b)
def maskOneDef (st : α2 → St) (ch : Option Bool) (p : α2 × E) : F := S.mask (st p.1) ch p.2
def eq16 (i : ℕ) (v : Fin 4) (st : α2 → St) (x : α2 → Y → F) (d : α2 × E → F) : GroupRing :=
  ∏ b, mono i (S.τ v (st b) (x b) fun e => d (b, e))

lemma maskOne_eq_sum_mask (st : α2 → St) (ch) : wt (S.maskOneDef st ch) = ∑ b, wt (S.mask (st b) ch) := by
  rw [wt, card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun b _ => (card_filter ..).symm

lemma indic_pred_maskOne_mul (i : ℕ) (st : α2 → St) (x : α2 → Fin 4 → Y → F) : ∏ b, S.term i (st b) (x b) =
    ∑ d : Fin 4 → α2 × E → F, indic (Pred29 (S.maskOneDef st) d) * ∏ v, S.eq16 i v st (x · v) (d v) := by
  simp only [term, ← sum_prod_eq_prod]
  refine Fintype.sum_equiv ⟨fun a v p => a p.1 v p.2, fun d b v e => d v (b, e), fun _ => rfl, fun _ => rfl⟩ _ _
    fun a => ?_
  rw [prod_mul_distrib, prod_indic_eq_indic, prod_comm]
  refine congrArg₂ _ (indic_eq_indic ?_) rfl
  exact ⟨fun h ch p => h p.1 ch p.2, fun h b ch e => h ch (b, e)⟩

def eqEq10 (enc : St → α1) (dec : α1 → St) : ImpImp4 α1 E fn298 Y where
  mask c := S.mask (dec c)
  flag c := S.flag (dec c)
  τ v c x d := if enc (dec c) = c then S.τ v (dec c) x d else (0, 0)

lemma eqEq_eq11 [Fintype St] [Fintype α1] {enc : St → α1} {dec : α1 → St} (h : ∀ st, dec (enc st) = st) (i Q)
    (x : α2 → Fin 4 → Y → F) : (S.eqEq10 enc dec).fn212 i Q x = S.fn212 i Q x := by
  refine (Fintype.sum_of_injective (fun st b => enc (st b)) (fun a a' e => funext fun b => ?_) _ _
    (fun c hc => ?_) fun st => ?_).symm
  · rw [← h (a b), ← h (a' b)]; exact congrArg dec (congrFun e b)
  · obtain ⟨b, hb⟩ : ∃ b, enc (dec (c b)) ≠ c b := by
      by_contra hh
      exact hc ⟨fun b => dec (c b), funext fun b => by_contra fun k => hh ⟨b, k⟩⟩
    rw [prod_eq_zero (mem_univ b), mul_zero]
    simp [term, eqEq10, hb, mono_zero_eq_zero]
  · simp only [EqGtFlag, term, eqEq10, h, if_true]

def fn133 (S : ImpImp4 (eqGtOneSubWindowInd → F) E fn298 Y) (v : Fin 4) (y : eqGtOneSubWindowInd ⊕ Y ⊕ E → F) : SignType × ℤ :=
  S.τ v (fun k => y (.inl k)) (fun k => y (.inr (.inl k))) fun k => y (.inr (.inr k))
structure Struct59 (S : ImpImp4 (eqGtOneSubWindowInd → F) E fn298 Y) (V : Val) (i : ℕ) : Prop where
  mask : ∀ ch, ImpImp3 V i (fn106 fun c => S.mask c ch)
  flag : ImpImp3 V i (fn106 S.flag)
  τ : ∀ v, ImpImp3 V i (S.fn133 v)

lemma struct_of_exists_fin [Fintype eqGtOneSubWindowInd] [Fintype Y] (S : ImpImp4 (eqGtOneSubWindowInd → F) E fn298 Y) {a R : ℕ} (h1 : card eqGtOneSubWindowInd + card fn298 ≤ a)
    (h2 : card eqGtOneSubWindowInd + (card Y + card E) ≤ a) (hR : ∀ v c x d, |(S.τ v c x d).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧ ∀ V i, V.Struct57 i φ → S.Struct59 V i := by
  obtain ⟨φ, h6, x2⟩ := of_exists9 (M := Option Bool ⊕ Unit ⊕ Fin 4) (by simp)
    (Sum.elim (fun ch => ⟨_, fn106 fun c => S.mask c ch⟩) (Sum.elim (fun _ => ⟨_, fn106 S.flag⟩) fun v => ⟨_, S.fn133 v⟩))
    (a := a) (R := R) (by
      rintro (m | m | m)
      · exact (Fintype.card_sum.trans_le (by omega) : card (eqGtOneSubWindowInd ⊕ E) ≤ a)
      · exact (Fintype.card_sum.trans_le h1 : card (eqGtOneSubWindowInd ⊕ fn298) ≤ a)
      · exact (by simpa using h2 : card (eqGtOneSubWindowInd ⊕ Y ⊕ E) ≤ a)) (by
      rintro (m | m | m) y
      · exact (congrArg abs (eq_zero118 _ y)).trans_le (by simp)
      · exact (congrArg abs (eq_zero118 _ y)).trans_le (by simp)
      · exact hR ..)
  exact ⟨φ, h6, fun V i h => ⟨fun ch => x2 V i h (.inl ch), x2 V i h (.inr (.inl ())),
    fun v => x2 V i h (.inr (.inr v))⟩⟩

section Sec65
variable [V : Val] {S : ImpImp4 (eqGtOneSubWindowInd → F) E fn298 Y} {i : ℕ} [Nonempty ι] {cd : (ι → F) → α2 → eqGtOneSubWindowInd → F}

lemma mul_card_add_one_mul_card_add (hS : S.Struct59 V i) (hc : ∀ b k, Unary (cd · b k)) (Q : fn298 → ℕ → Prop) :
    fn163 (5000 * (card fn298 + 1) * (card α2 + 1)) fun x => indic (S.EqGtFlag Q (cd x)) := by
  refine aux523 (card_add_card_add hS.flag hc (card_mul_eq_gt fun k : fn298 => mul_card_add_one (a := fun x b => x (.inr (b, k)))
    (fun b => Unary.aux45 _) (Q k))) ?_
  rw [Fintype.card_prod]
  nlinarith [Nat.zero_le (card α2 * card fn298)]

lemma card_eq_gt (hS : S.Struct59 V i) (hc : ∀ b k, Unary (cd · b k)) (v : Fin 4) {y : (ι → F) → α2 → Y → F}
    (hy : ∀ b k, Unary (y · b k)) {d : (ι → F) → α2 × E → F} (hd : ∀ p, Unary (d · p)) :
    fn163 (card α2) fun x => S.eq16 i v (cd x) (y x) (d x) :=
  aux523 (card_mul_eq_gt_prod fun b => hS.τ v ι (fun x => Sum.elim (cd x b) (Sum.elim (y x b) fun e => d x (b, e)))
    (by rintro (k | k | k); exacts [hc _ _, hy _ _, hd _])) (by simp)

lemma mul_card_add_mul_card_eq_gt (hS : S.Struct59 V i) (hc : ∀ b k, Unary (cd · b k)) {d : (ι → F) → Fin 4 → α2 × E → F}
    (hd : ∀ v p, Unary (d · v p)) : fn163 (3 * card α2 + 51 * card (α2 × E)) fun x => indic (Pred29 (S.maskOneDef (cd x)) (d x)) := by
  have := card_mul_eq_gt fun ch : Option Bool => card_add_card_add (hS.mask ch) hc (card_mul_eq_gt fun p : α2 × E =>
    card_mul_eq_gt fun v : Fin 4 => card_mul_eq_gt fun v' : Fin 4 => one_eq_gt_indic (Unary.aux45 (.inr p)) ((hd v p).eq_gt_eq_gt2 Sum.inl)
      ((hd v' p).eq_gt_eq_gt2 Sum.inl) fun m a b => m = 1 → ElimTrueEq ch v v' → a = b)
  refine aux524 (aux523 this (by simp only [Fintype.card_option, Fintype.card_bool, Fintype.card_fin]; omega))
    fun x => indic_eq_indic ⟨fun h ch p v v' hm => h ch p hm v v', fun h ch p hm v v' => h ch p v v' hm⟩

lemma card_eqGt_add_mul [Fintype eqGtOneSubWindowInd] (hS : S.Struct59 V i) (Q : fn298 → ℕ → Prop) {y : (ι → F) → α2 → Fin 4 → Y → F}
    (hy : ∀ b v k, Unary (y · b v k)) : fn163 (card (α2 × eqGtOneSubWindowInd) + 5000 * (card fn298 + 2) * (card α2 + 1) + 55 * card (α2 × E))
      fun x => S.fn212 i Q (y x) := by
  let A := (ι ⊕ α2 × eqGtOneSubWindowInd) ⊕ Fin 4 × α2 × E
  have h1 : fn163 _ fun x : A → F => indic (Pred29 (S.maskOneDef fun b k => x (.inl (.inr (b, k)))) fun v p => x (.inr (v, p))) *
      ∏ v, S.eq16 i v (fun b k => x (.inl (.inr (b, k)))) (fun b => y (fun j => x (.inl (.inl j))) b v)
        fun p => x (.inr (v, p)) :=
    (mul_card_add_mul_card_eq_gt hS (fun _ _ => Unary.aux45 _) fun _ _ => Unary.aux45 _).mul (card_mul_eq_gt_prod fun v => card_eq_gt hS (fun _ _ => Unary.aux45 _) v
      (fun b k => (hy b v k).eq_gt_eq_gt2 fun j => (.inl (.inl j) : A)) fun _ => Unary.aux45 _)
  have h2 := elim_of_card_add ((mul_card_add_one_mul_card_add (ι := ι ⊕ α2 × eqGtOneSubWindowInd) (cd := fun x b k => x (.inr (b, k))) hS (fun _ _ => Unary.aux45 _) Q).mul
    (elim_of_card_add h1))
  refine aux524 (aux523 h2 ?_) fun x => ?_
  · rw [Fintype.card_prod (Fin 4)]
    simp only [Fintype.card_fin]
    nlinarith
  · simp only [fn212, indic_pred_maskOne_mul, Sum.elim_inl, Sum.elim_inr]
    rw [← eq_gt_eq_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [← eq_gt_eq_sum (A := Fin 4)]
end Sec65
end ImpImp4
end NSAnd2
end
end CoreLib.Counting
