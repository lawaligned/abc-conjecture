module

public import Arithmetic.CoreLib.Counting.MaskElimNe

@[expose] public section

namespace CoreLib.Counting.HeightTransfer
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L] {k τ w D i : ℕ} {p : AbbrevTriEq}
  {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w) (e₃ : Bool ⊕ R ↪ Fin w)
  {A : Bool → (finBool (Bool ⊕ R) w ⊕ Bool × L → F) → GroupRing} {c : J → Option (Bool × Fin τ) → F}

def Fin2.OptionBoolIndic (C : Fin2 π) (α : J × fn290 (Bool ⊕ R) → F) (r : J × Bool) (μ : finBool (Bool ⊕ R) w → F) : Prop :=
  ∀ o : Option (Bool ⊕ R), indic (C.σ r.2 r.1 ≠ r.1) * o.elim 1 (fun j => μ (.inl j)) = α (r.1, .inr (r.2, o))
def Fin2.sumIndicOptionBool (C : Fin2 π) (A : Bool → (finBool (Bool ⊕ R) w ⊕ Bool × L → F) → GroupRing) (α : J × fn290 (Bool ⊕ R) → F)
    (X : J × Bool → Bool × L → F) (r : J × Bool) : GroupRing :=
  ∑ μ, (indic (C.OptionBoolIndic α r μ) * if C.eq14 r = r then 1 else indic (C.OptionBoolIndic α (C.eq14 r) μ)) * C.pointOf A X r μ
def fn224 (c : J → Option (Bool × Fin τ) → F) (l w : ℕ) (γ : ℝ) (α : J × fn290 (Bool ⊕ R) → F) (r : J × Bool) : ℝ :=
  (if c r.1 none = 1 then 1 else 0 : ℝ) * (l + 5 / 2 * w) - wt (fun o => α (r.1, .inr (r.2, o))) * w / 2 +
    γ * wt fun b => α (r.1, .inr (r.2, some (.inl b)))

lemma sum_indic_inl_true (hk : card J ≤ 2 ^ k) (h2 : ElimNeZero A) (h : Struct22 c π) (C : Fin2 π) (α : J × fn290 (Bool ⊕ R) → F) (x) :
    ∑ y, indic (∀ j, y (j, .inl (.inl true)) = α j) * (eq44 e₁ e₂ e₃ A c x y * eqGt12 y) =
      indic (∀ j b, c j none = α (j, .inl b)) * ∑ v, ∏ r : C.Struct41, C.sumIndicOptionBool A α (def4 x v) r := by
  rw [eqGt_eq_gt_rep e₁ e₂ e₃ hk h2 h C, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [Fin2.sumIndicOptionBool, ← sum_prod_eq_prod, mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [prod_mul_distrib, ← mul_assoc]
  congr 1
  have split : (∀ j, C.eqGtOneDefPointOf e₁ e₂ e₃ c (fun p => μ (C.rep p)) (j, .inl (.inl true)) = α j) ↔
      (∀ j b, c j none = α (j, .inl b)) ∧ ∀ p, C.OptionBoolIndic α p (μ (C.rep p)) := by
    simp only [Prod.forall, Sum.forall, forall_and, Fin2.eqGtOneDefPointOf, inl_true_eq_none, inr_inl_true_eq e₁ e₂ e₃ hk, Fin2.OptionBoolIndic]
  rw [indic_eq_indic split, indic_and_eq_indic_mul_indic, ← prod_indic_eq_indic fun p => C.OptionBoolIndic α p (μ (C.rep p)), prod_pair C.eq_and_eq_imp_not_oneLt_one]
  exact congrArg _ (prod_congr (by ext; simp) fun r _ => by rw [C.rep_eq_rep, C.rep_one_eq]; congr)

lemma cond_one_none_eq (h : Struct22 c π) (C : Fin2 π) {r : J × Bool} (n : C.eq14 r ≠ r) (b : Bool) :
    c (cond b (C.eq14 r) r).1 none = 1 := by
  refine by_contra fun t => n ((C.eq_iff_one_eq_one r).2 ?_)
  cases b
  exacts [C.fix _ _ (h.idle _ t), (C.fix r.2 _ (h.idle _ t)).symm.trans (C.inv ..)]

section
variable {Λ : Type} {sd : Λ → Bool} {vr : J × Bool → Bool × L → Λ} {α : J × fn290 (Bool ⊕ R) → F} {r : J × Bool}

lemma cutOutInWeight_zero_eq_gt_sumIndic_eq_gt (C : Fin2 π) {t : Bool} (h0 : ∀ q, sd (vr r q) = t) (h1 : ∀ q, sd (vr (C.eq14 r) q) = t) :
    CutOutInWeight sd 0 fun z => C.sumIndicOptionBool A α (fun p q => z (vr p q)) r := by
  refine .loc2 t fun z z' e => ?_
  have : ∀ b q, z (vr (cond b (C.eq14 r) r) q) = z' (vr (cond b (C.eq14 r) r) q) := by
    rintro (_ | _) q; exacts [e _ (h0 q), e _ (h1 q)]
  simp only [Fin2.sumIndicOptionBool, Fin2.pointOf, this, fun q => e _ (h0 q)]

lemma cutOutInWeight_card_eq_gt_sumIndic_eq_gt (h6 : 0 ≤ γ) (C : Fin2 π) (n : C.eq14 r = r)
    (h0 : ∀ q, sd (vr r q) = (decide (c r.1 none = 1) && q.1)) :
    CutOutInWeight sd (fn224 c (card L) w γ α r) fun z => C.sumIndicOptionBool A α (fun p q => z (vr p q)) r := by
  have n' := (C.eq_iff_one_eq_one r).1 n
  by_cases t : ∀ o, 0 = α (r.1, .inr (r.2, o))
  swap
  · exact CutOutInWeight.trivObj.congr fun z => by simp [Fin2.sumIndicOptionBool, Fin2.OptionBoolIndic, n', t]
  refine ((CutOutInWeight.aux5 fun i => CutOutInWeight.eqGt17 (vr r (false, i)) (vr r (true, i))).mono ?_).congr fun z => ?_
  · by_cases u : c r.1 none = 1 <;> simp [fn224, h0, ← t, wt, u]
  · simp [Fin2.sumIndicOptionBool, Fin2.OptionBoolIndic, Fin2.pointOf, n, n', ← t, indic_and_eq_indic_mul_indic, prod_indic_eq_indic]

lemma cutOutInWeight_card_add_card (h : MaskElimNe D i p γ A) (hc : Struct22 c π) (C : Fin2 π) (n : C.eq14 r ≠ r)
    (h0 : ∀ b q, sd (vr (cond b (C.eq14 r) r) q) = q.1) :
    CutOutInWeight sd (fn224 c (card L) w γ α r + fn224 c (card L) w γ α (C.eq14 r))
      fun z => C.sumIndicOptionBool A α (fun p q => z (vr p q)) r := by
  have n0 : C.σ r.2 r.1 ≠ r.1 := mt (C.eq_iff_one_eq_one r).2 n
  have n1 : C.σ (C.eq14 r).2 (C.eq14 r).1 ≠ (C.eq14 r).1 := mt (C.eq_iff_one_eq_one _).2 (by rw [C.eq596]; exact n.symm)
  let a : Bool ⊕ R → F := fun j => α (r.1, .inr (r.2, some j))
  by_cases t : (∀ o : Option _, α (r.1, .inr (r.2, o)) = o.elim 1 a) ∧
    ∀ o : Option _, α ((C.eq14 r).1, .inr ((C.eq14 r).2, o)) = o.elim 1 a
  swap
  · refine CutOutInWeight.trivObj.congr fun z => sum_eq_zero fun μ _ => mul_eq_zero_of_left (by_contra fun e => t ?_) _
    rw [if_neg n, indic_mul_indic_eq_indic_and] at e
    obtain ⟨a0, a1⟩ := aux517 e
    simp only [Fin2.OptionBoolIndic, indic_eq_one n0, indic_eq_one n1, one_mul] at a0 a1
    simp only [a, ← a0, ← a1, Option.elim_some, implies_true, and_self]
  have am : ∀ μ : finBool (Bool ⊕ R) w → F, C.OptionBoolIndic α r μ ∧ C.OptionBoolIndic α (C.eq14 r) μ ↔ (fun j => μ (.inl j)) = a := fun μ => by
    simp only [Fin2.OptionBoolIndic, indic_eq_one n0, indic_eq_one n1, one_mul, t.1, t.2, and_self, Option.forall, Option.elim, true_and,
      funext_iff]
  refine (((h.cut a).eq_gt_eq_gt2 (fun q => vr (cond q.1 (C.eq14 r) r) q.2) fun q => h0 _ _).mono (le_of_eq ?_)).congr
    fun z => ?_
  · have u0 := cond_one_none_eq hc C n false
    have u1 := cond_one_none_eq hc C n true
    have wo : wt (fun o : Option _ => o.elim 1 a) = 1 + wt a := by
      rw [wt, wt, card_filter, card_filter, Fintype.sum_option]; rfl
    simp only [Bool.cond_true, Bool.cond_false] at u0 u1
    simp only [fn224, u0, u1, t.1, t.2, wo, ite_true, Option.elim_some, fn94]
    push_cast; ring
  · simp only [Fin2.sumIndicOptionBool, Fin2.pointOf, if_neg n, indic_mul_indic_eq_indic_and, am, sum_eq_eq (U := Bool ⊕ R), Sum.elim_inl, ← mul_sum, sum_indic_eq_mul_eq2]
end

lemma cutOutInWeight_bool_eq_gt_decide_one_none (hk : card J ≤ 2 ^ k) (h6 : 0 ≤ γ) (h : MaskElimNe D i p γ A) (hc : Struct22 c π) (C : Fin2 π)
    (α : J × fn290 (Bool ⊕ R) → F) (s : Bool) :
    CutOutInWeight (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1) (∑ j, fn224 c (card L) w γ α (j, s))
      fun x => ∑ v, ∏ r : C.Struct41, C.sumIndicOptionBool A α (def4 x v) r := by
  let sd := Sum.elim (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
    fun q : J × L => decide (c q.1 none = 1) && !s
  let vr := fun (p : J × Bool) (q : Bool × L) =>
    (if q.1 = p.2 then .inl (p.1, q) else .inr (p.1, q.2) : J × Bool × L ⊕ J × L)
  let cs := fun p : J × Bool => if p.2 = s then fn224 c (card L) w γ α p else 0
  have side : ∀ p q, sd (vr p q) = (decide (c p.1 none = 1) && if p.2 = s then q.1 else p.2) := by
    rintro ⟨j, _ | _⟩ ⟨_ | _, i⟩ <;> cases s <;> simp [sd, vr]
  have h8 : ∀ r : C.Struct41, CutOutInWeight sd (cs r + if C.eq14 r = r then 0 else cs (C.eq14 r))
      fun z => C.sumIndicOptionBool A α (fun p q => z (vr p q)) r := fun ⟨r, _⟩ => by
    have h9 : (C.eq14 r).2 = r.2 := rfl
    by_cases e : r.2 = s <;> by_cases n : C.eq14 r = r <;> simp only [cs, h9, e, n, ite_true, ite_false, add_zero]
    · exact cutOutInWeight_card_eq_gt_sumIndic_eq_gt h6 C n fun q => by simp [side, e]
    · refine cutOutInWeight_card_add_card h hc C n fun b q => ?_
      rw [side, cond_one_none_eq hc C n b]; cases b <;> simp [h9, e]
    · exact cutOutInWeight_zero_eq_gt_sumIndic_eq_gt C (t := decide (c r.1 none = 1) && r.2) (fun q => by simp [side, e]) fun q => by simp [side, e, n]
    · have u0 := cond_one_none_eq hc C n false
      have u1 := cond_one_none_eq hc C n true
      simp only [Bool.cond_true, Bool.cond_false] at u0 u1
      exact cutOutInWeight_zero_eq_gt_sumIndic_eq_gt C (t := r.2) (fun q => by simp [side, e, u0]) fun q => by simp [side, e, u1, h9]
  refine ((CutOutInWeight.aux16 _ (CutOutInWeight.aux5 h8)).mono (le_of_eq ?_)).congr fun x => ?_
  · have : ∑ p, cs p = ∑ j, fn224 c (card L) w γ α (j, s) := by simp [cs, Fintype.sum_prod_type]
    rw [← this, sum_pair C.eq_and_eq_imp_not_oneLt_one cs]
    exact sum_congr (by ext; simp) fun _ _ => by congr
  · simp only [vr, apply_ite (Sum.elim x _), Sum.elim_inl, Sum.elim_inr]
    rfl

theorem cutOutInWeight_bool_eq_gt (hk : card J ≤ 2 ^ k) (h6 : 0 ≤ γ) (h : MaskElimNe D i p γ A) (hc : Struct22 c π)
    (α : J × fn290 (Bool ⊕ R) → F) :
    CutOutInWeight (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))))
      fun x => ∑ y, indic (∀ j, y (j, .inl (.inl true)) = α j) * (eq44 e₁ e₂ e₃ A c x y * eqGt12 y) := by
  obtain ⟨C⟩ := nonempty_fin π
  by_cases q : ∀ j b, c j none = α (j, .inl b)
  swap
  · exact CutOutInWeight.trivObj.congr fun x => by rw [sum_indic_inl_true e₁ e₂ e₃ hk h.mask hc C, indic_eq_zero q, zero_mul]
  have total : ∑ j, fn224 c (card L) w γ α (j, false) + ∑ j, fn224 c (card L) w γ α (j, true) =
      2 * (wt (c · none) * (card L + 3 * w) - wt α * w / 4) +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
    simp only [fn224, wt, card_filter, Fintype.sum_prod_type, Fintype.sum_sum_type, ← q, Nat.cast_sum,
      Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fintype.sum_bool, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, ← mul_sum, ← sum_div]
    ring
  have pos : 0 ≤ γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by positivity
  obtain ⟨s, hs⟩ : ∃ s, ∑ j, fn224 c (card L) w γ α (j, s) ≤ wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
      γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
    by_contra! H
    linarith [H false, H true]
  exact ((cutOutInWeight_bool_eq_gt_decide_one_none hk h6 h hc C α s).mono hs).congr fun x => by
    rw [sum_indic_inl_true e₁ e₂ e₃ hk h.mask hc C, indic_eq_one q, one_mul]

end
end CoreLib.Counting.HeightTransfer
