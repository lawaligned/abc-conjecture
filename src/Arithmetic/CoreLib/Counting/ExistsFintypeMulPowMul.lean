module

public import Arithmetic.CoreLib.Counting.FinAddFinFinOption

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
noncomputable section
attribute [local instance] Val.fn283

lemma mul_add_eq_gt_indic_eq_indic {ι : Type} {n : ℕ} {a b : (ι → F) → Fin n → F} {v o : (ι → F) → F} (ha : ∀ i, Unary (a · i))
    (hb : ∀ i, Unary (b · i)) (fn94 : Unary v) (ho : Unary o) :
    fn163 (10 * n + 5) fun x => indic (o x = indic (v x = 1 ∧ a x = b x)) := by
  have w : ∀ t, Unary fun x : ι ⊕ Bool → F => x (.inr t) := fun t => Unary.aux45 _
  have cmp := fun {ci : (ι ⊕ Bool → F) → F} (h : Unary ci) t => Counting.NS181.mul_add_one_eq4 n (fun i => (ha i).eq_gt_eq_gt2 Sum.inl)
    (fun i => (hb i).eq_gt_eq_gt2 Sum.inl) h (w t)
  refine aux523 (card_add_eq_gt (add_eq_gt_indic (add_eq_gt_indic (cmp (Unary.const 0) false) (cmp (fn94.eq_gt_eq_gt2 Sum.inl) true))
    (one_eq_gt_indic (ho.eq_gt_eq_gt2 Sum.inl) (w false) (w true) fun a b c => a = 1 ↔ b ≠ 1 ∧ c = 1))
    (fun x t => indic (encode (a x) < encode (b x) ∨ encode (a x) = encode (b x) ∧ cond t (v x) 0 = 1)) fun x u => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff (f := u), Bool.forall_bool, cond, eq_indic_iff_eq,
    ← injective_encode_eq_prj.eq_iff (a := a x)]
  refine and_congr_right fun h => ?_
  simp only [ne_eq, h.1, h.2]
  generalize encode (a x) = A, encode (b x) = B
  have : ¬ (0 : F) = 1 := zero_ne_one
  grind

namespace Struct67
variable (𝓛 : Struct67)
abbrev Fin2 := Fin 𝓛.k₀ ⊕ Fin (𝓛.H + 1) × 𝓛.boolFinAbbrevAbbrev ⊕ 𝓛.finAddOneFinAbbrev × Fin 𝓛.b ⊕ Fin 𝓛.field99
abbrev Option2 := ((𝓛.Fin2 ⊕ Option 𝓛.finAddOneOptionFin) ⊕ 𝓛.finAddFinFinOption) ⊕ Fin 𝓛.T

def EqOneAnd (y : 𝓛.Fin2 → F) (ok : F) (rw : 𝓛.finAddOneOptionFin → F) (ar : 𝓛.finAddFinFinOption → F) (ad : BoolCube 𝓛.T) : Prop :=
  ok = 1 ∧ (∀ c k, y (.inr (.inl (c, k))) =
      𝓛.elimEqGtInlOne c rw (𝓛.elimElimEqElim c rw ad ar) (fun k => y (.inr (.inl (c, k)))) k) ∧
    (∀ q t, y (.inr (.inr (.inl (q, t)))) = rw (.inr (.inl q, some t))) ∧
    ∀ r, y (.inr (.inr (.inr r))) = rw (.inr (.inr (.inl (r, false)), none))
def elimEqGt19 (rw : 𝓛.finAddOneOptionFin → F) (ar : 𝓛.finAddFinFinOption → F) (ad : BoolCube 𝓛.T) :
    𝓛.finAddOneFinAbbrev × Fin 𝓛.b ⊕ (𝓛.finAddOneFinAbbrev ⊕ 𝓛.finAddOneFinAbbrev ⊕ Fin 𝓛.field70) × 𝓛.finOptionAbbrevEqFin → F :=
  Sum.elim (fun k => rw (.inr (.inl k.1, some k.2))) fun k =>
    k.1.elim (fun q => 𝓛.elimEqGtInrEqEq rw ad (.inl q) k.2) fun a => ar (a, k.2)

section
variable {𝓛} {ι : Type} [Nonempty ι] {y : (ι → F) → 𝓛.Fin2 → F} {ok : (ι → F) → F} {rw : (ι → F) → 𝓛.finAddOneOptionFin → F}
  {ar : (ι → F) → 𝓛.finAddFinFinOption → F} {ad : (ι → F) → BoolCube 𝓛.T}

lemma unary_eq_gt_elimEq2 (hrw : ∀ k, Unary (rw · k)) (h6 : ∀ k, Unary (ad · k)) (u k) :
    Unary fun x => 𝓛.elimEqGtInrEqEq (rw x) (ad x) u k := by
  rcases k with o | t | t
  exacts [hrw _, h6 _, Unary.const (𝓛.cn u t)]
lemma unary_eq_gt_elimElim (hrw : ∀ k, Unary (rw · k)) (h8 : ∀ k, Unary (ar · k)) (h6 : ∀ k, Unary (ad · k)) (c i k) :
    Unary fun x => 𝓛.elimElimEqElim c (rw x) (ad x) (ar x) i k := by
  rcases i with s | q | r | u
  · rcases k with (_ | t) | t
    exacts [hrw _, Unary.const _, hrw _]
  exacts [h8 _, h8 _, unary_eq_gt_elimEq2 hrw h6 _ _]
lemma unary_eq_gt_elimEq3 (hrw : ∀ k, Unary (rw · k)) (h8 : ∀ k, Unary (ar · k)) (h6 : ∀ k, Unary (ad · k)) (k) :
    Unary fun x => 𝓛.elimEqGt19 (rw x) (ar x) (ad x) k := by
  rcases k with k | ⟨q | a, k⟩
  exacts [hrw _, unary_eq_gt_elimEq2 hrw h6 _ _, h8 _]

lemma mul_add_eq_gt (c) {d : (ι → F) → 𝓛.abbrev2 → 𝓛.finOptionAbbrevEqFin → F} {z : (ι → F) → 𝓛.boolFinAbbrevAbbrev → F} (hrw : ∀ k, Unary (rw · k))
    (hd : ∀ i k, Unary (d · i k)) (hz : ∀ k, Unary (z · k)) (k) :
    fn163 (10 * 𝓛.b + 5) fun x => indic (z x k = 𝓛.elimEqGtInlOne c (rw x) (d x) (z x) k) := by
  rcases k with k | ⟨i, (_ | _) | t⟩
  · exact aux523 (one_eq_gt_indic (hz _) (hrw _) (hz (.inl k)) fun a b _ => a = b) (by omega)
  · exact aux523 (one_eq_gt_indic (hz _) (hz _) (hz (.inr (i, .inl true))) fun a b _ => a = indic i.isLeft * b) (by omega)
  · exact mul_add_eq_gt_indic_eq_indic (fun t => hd i (.inl (some t))) (fun t => Unary.const (invFunEncodeLemma_prj 𝓛.b c t)) (hd _ _) (hz _)
  · exact aux523 (one_eq_gt_indic (hz _) (hz _) (hd _ _) fun a b c => a = b * c) (by omega)

lemma one_add_one_mul (hy : ∀ k, Unary (y · k)) (h10 : Unary ok) (hrw : ∀ k, Unary (rw · k)) (h8 : ∀ k, Unary (ar · k))
    (h6 : ∀ k, Unary (ad · k)) :
    fn163 (1 + ((𝓛.H + 1) * (card 𝓛.boolFinAbbrevAbbrev * (10 * 𝓛.b + 5)) + (card 𝓛.finAddOneFinAbbrev * 𝓛.b + 𝓛.field99)))
      fun x => indic (𝓛.EqOneAnd (y x) (ok x) (rw x) (ar x) (ad x)) :=
  aux523 (add_eq_gt_indic (one_eq_gt_indic h10 h10 h10 fun a _ _ => a = 1) (add_eq_gt_indic
    (card_mul_eq_gt fun c => card_mul_eq_gt fun k =>
      mul_add_eq_gt c hrw (unary_eq_gt_elimElim hrw h8 h6 c) (fun k => hy (.inr (.inl (c, k)))) k) (add_eq_gt_indic
    (card_mul_eq_gt fun q => card_mul_eq_gt fun t => one_eq_gt_indic (hy _) (hrw _) h10 fun a b _ => a = b)
    (card_mul_eq_gt fun r => one_eq_gt_indic (hy _) (hrw _) h10 fun a b _ => a = b)))) (by simp)
end
end Struct67

namespace ImpSrcImp
variable {𝓛 : Struct67} {p : ImpSrcImp 𝓛} (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (ok : p.IsValid)
include hb ok

lemma eqOne_one_eqGt_eqEq (hψ : 𝓛.FinAddOneAbsEncode) (g : BoolCube 𝓛.T) (y : 𝓛.Fin2 → F) :
    𝓛.EqOneAnd y 1 (p.eqGt24 g) (p.eqEq12 g) g ↔ (∀ c k, y (.inr (.inl (c, k))) = p.eqGt22 c g k) ∧
      (∀ q t, y (.inr (.inr (.inl (q, t)))) = p.fn68 (g, q) t) ∧
      ∀ r, y (.inr (.inr (.inr r))) = indic (p.existsSrcOne (g, .inr (.inl (r, false))) ≠ none) := by
  have tag : ∀ u, p.eqGt24 g (.inr (u, none)) = indic (p.existsSrcOne (g, u) ≠ none) := fun u => by
    simp only [eqGt24, Sum.elim_inr]
    rcases p.existsSrcOne (g, u) with _ | c <;> simp
  simp only [Struct67.EqOneAnd, true_and, eqGt_inr_inl_some ok, tag]
  exact and_congr_left' (forall_congr' fun c => p.eq_elimEq_eqGt_iff (pred_elimElim_eqGt_eqEq hb ok hψ c g) fun k => y (.inr (.inl (c, k))))

lemma eq_gt_elimEq_eqGt {Θ : (BoolCube 𝓛.T → 𝓛.finAddOneFinAbbrev × Fin 𝓛.b ⊕ (𝓛.finAddOneFinAbbrev ⊕ 𝓛.finAddOneFinAbbrev ⊕ Fin 𝓛.field70) × 𝓛.finOptionAbbrevEqFin → F) → GroupRing}
    (hΘ : ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : BoolCube 𝓛.T × 𝓛.finAddOneFinAbbrev | encode (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : BoolCube 𝓛.T × 𝓛.finAddOneFinAbbrev, encode (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = indic (∀ g p v, x g (.inr (.inr p, v)) = one3 (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)))
    (ar : BoolCube 𝓛.T → 𝓛.finAddFinFinOption → F) : Θ (fun g => 𝓛.elimEqGt19 (p.eqGt24 g) (ar g) g) = indic (ar = p.eqEq12) := by
  have key : ∀ (o : BoolCube 𝓛.T × 𝓛.finAddOneFinAbbrev) t, 𝓛.elimEqGt19 (p.eqGt24 o.1) (ar o.1) o.1 (.inl (o.2, t)) = p.fn68 o t :=
    fun o t => eqGt_inr_inl_some ok ..
  rw [hΘ _ (by simpa only [key] using abs_encode_eq_le_add hb ok) (by simpa only [key] using encode_lt_add_one hb ok)]
  simp only [key, funext_iff, Prod.forall]
  rfl
end ImpSrcImp

lemma Struct67.card_finAdd_le_add (𝓛 : Struct67) (h9 : 𝓛.b ≤ 𝓛.T) : card 𝓛.finAddOneOptionFin ≤ (𝓛.H + 1) * card 𝓛.boolFinAbbrevAbbrev := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
  generalize card 𝓛.fn293 = w, card 𝓛.field48 = l, card 𝓛.fn290 = s
  have a1 : ((𝓛.H + 1) * 𝓛.π + (𝓛.field99 * 2 + 𝓛.field65)) * (𝓛.b + 1) ≤
      (𝓛.H + 1) * (𝓛.π + (𝓛.field70 + (𝓛.field99 * 2 + 𝓛.field65))) * (2 + (𝓛.T + 𝓛.T)) :=
    Nat.mul_le_mul (by nlinarith [Nat.zero_le (𝓛.H * (𝓛.field70 + (𝓛.field99 * 2 + 𝓛.field65)))]) (by omega)
  nlinarith [Nat.zero_le ((𝓛.H + 1) * w * s)]
lemma Struct67.field_add_field_le_card_boolFin (𝓛 : Struct67) : 𝓛.field70 + 𝓛.field99 ≤ card 𝓛.boolFinAbbrevAbbrev := by
  have : card 𝓛.abbrev2 * 1 ≤ card 𝓛.abbrev2 * card (Bool ⊕ 𝓛.finAbbrevEq) := Nat.mul_le_mul_left _ Fintype.card_pos
  have : 𝓛.field70 + 𝓛.field99 ≤ card 𝓛.abbrev2 := by simp; omega
  rw [Fintype.card_sum, Fintype.card_prod 𝓛.abbrev2]; omega

lemma Struct67.card_fin_add_card {𝓛 : Struct67} {x c : ℕ} (h5 : 10 ^ 8 ≤ 𝓛.T) (h9 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.boolFinAbbrevAbbrev + 1) + (c + 1) * (card 𝓛.finAddOneFinAbbrev + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (Fin 𝓛.k₀) + card (Option 𝓛.finAddOneOptionFin) < x ∧ card 𝓛.finAddFinFinOption ≤ x ∧
      c * card 𝓛.finAddOneFinAbbrev * (card 𝓛.finOptionAbbrevEqFin + (𝓛.T + 1) ^ 4) ≤ x ∧
      1 + ((𝓛.H + 1) * (card 𝓛.boolFinAbbrevAbbrev * (10 * 𝓛.b + 5)) + (card 𝓛.finAddOneFinAbbrev * 𝓛.b + 𝓛.field99)) ≤ x := by
  have raw := 𝓛.card_finAdd_le_add h9
  have field5 : 𝓛.field70 + 𝓛.field99 ≤ (𝓛.H + 1) * card 𝓛.boolFinAbbrevAbbrev := 𝓛.field_add_field_le_card_boolFin.trans (Nat.le_mul_of_pos_left _ 𝓛.H.succ_pos)
  have rec' : card 𝓛.finOptionAbbrevEqFin ≤ 4 * 𝓛.T := by simp; omega
  have arr : card 𝓛.finAddFinFinOption = (card 𝓛.finAddOneFinAbbrev + 𝓛.field70) * card 𝓛.finOptionAbbrevEqFin := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  have h10 : (𝓛.T + 1) ^ 4 ≤ 16 * 𝓛.T ^ 4 :=
    (Nat.pow_le_pow_left (by omega : _ ≤ 2 * 𝓛.T) 4).trans (by rw [mul_pow]; rfl)
  have p1 : 𝓛.T ≤ 𝓛.T ^ 4 := Nat.le_self_pow four_ne_zero _
  have h11 : 20 * 𝓛.T ^ 4 ≤ 𝓛.T ^ 5 := by rw [pow_succ' _ 4]; exact Nat.mul_le_mul_right _ (by omega)
  have all : ∀ a e, a ≤ 𝓛.k₀ + (𝓛.H + 1) * card 𝓛.boolFinAbbrevAbbrev + c * card 𝓛.finAddOneFinAbbrev + card 𝓛.finAddOneFinAbbrev + 2 → e ≤ 20 * 𝓛.T ^ 4 → a * e ≤ x :=
    fun a e ha he => (Nat.mul_le_mul (ha.trans (by rw [mul_add, add_mul c, mul_add]; omega)) (he.trans h11)).trans h7
  rw [Fintype.card_fin, Fintype.card_option, arr, ← mul_assoc]
  refine ⟨(mul_one _).ge.trans (all _ _ (by omega) (by omega)), all _ _ (by omega) (by omega),
    all _ _ (by omega) (by omega), le_trans ?_ (all ((𝓛.H + 1) * card 𝓛.boolFinAbbrevAbbrev + card 𝓛.finAddOneFinAbbrev + 1) (10 * 𝓛.b + 6)
      (by omega) (by omega))⟩
  generalize (𝓛.H + 1) * card 𝓛.boolFinAbbrevAbbrev = n, card 𝓛.finAddOneFinAbbrev = w at *
  nlinarith [Nat.zero_le (w * 𝓛.b)]

theorem existsFintype_mul_pow_mul {𝓛 : Struct67} {x c : ℕ} (hψ : 𝓛.FinAddOneAbsEncode) (hn : 𝓛.FintypeExistsBoolCube c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (h9 : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.boolFinAbbrevAbbrev + 1) + (c + 1) * (card 𝓛.finAddOneFinAbbrev + 1)) * 𝓛.T ^ 5 ≤ x)
    (h10 : x ≤ 2 ^ 𝓛.T) : ExistsFintypeBoolCube (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : GoodBoolCubeImp 𝓛 x) (y : BoolCube 𝓛.T → 𝓛.Fin2 → F) =>
      indic (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.impImp fun g k => y g (.inl k)).eqGt22 c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.impImp fun g k => y g (.inl k)).fn68 (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          indic ((P.impImp fun g k => y g (.inl k)).existsSrcOne (g, .inr (.inl (r, false))) ≠ none)) := by
  obtain ⟨s1, s2, x2, x3⟩ := Struct67.card_fin_add_card h5 h9 h7
  obtain ⟨Θ, hΘ, x4⟩ := hn 𝓛.finOptionAbbrevEqFin
  have hrw : ∀ k, Unary fun z : 𝓛.Option2 → F => z (.inl (.inl (.inr (some k)))) := fun _ => Unary.aux45 _
  have h8 : ∀ k, Unary fun z : 𝓛.Option2 → F => z (.inl (.inr k)) := fun _ => Unary.aux45 _
  have h6 : ∀ k, Unary fun z : 𝓛.Option2 → F => z (.inr k) := fun _ => Unary.aux45 _
  have loc := ExistsFintypeBoolCube.loc2 (T := 𝓛.T) (I := GoodBoolCubeImp 𝓛 x) (aux523 (Struct67.one_add_one_mul (y := fun z k => z (.inl (.inl (.inl k))))
    (fun _ => Unary.aux45 _) (Unary.aux45 (.inl (.inl (.inr none)))) hrw h8 h6) x3)
  have psi := (ExistsFintypeBoolCube.ofData (I := GoodBoolCubeImp 𝓛 x) (fn186.mono hΘ x2)).comp _ (Struct67.unary_eq_gt_elimEq3 hrw h8 h6)
  refine (ExistsFintypeBoolCube.aux43 h5 ((psi.mul loc).existsFintype_add_card_eq fun _ g => g).aux16 Sum.inl _ (fun P => P.fn) s1 h10).mono ?_ ?_ fun P y => ?_
  · have : x * 1 ≤ x * 𝓛.T ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    rw [mul_assoc]; omega
  · have : 1 * 𝓛.T ≤ x * 𝓛.T ^ 2 := Nat.mul_le_mul (by omega) (Nat.le_self_pow two_ne_zero _)
    rw [mul_assoc, Fintype.card_fin]; omega
  simp only [Sum.elim_inl, Sum.elim_inr, prod_indic_eq_indic, Option.elim]
  by_cases hg : P.good fun g k => y g (.inl k)
  · simp only [hg, indic_true_eq_one, one_mul, ImpSrcImp.eq_gt_elimEq_eqGt hb (P.ok _ hg) x4, sum_indic_eq_mul_eq2, ImpSrcImp.eqOne_one_eqGt_eqEq hb (P.ok _ hg) hψ,
      true_and]
  · simp only [hg, indic_false_eq_zero, zero_mul, false_and]
    exact sum_eq_zero fun ar _ => by rw [indic_eq_zero fun h => zero_ne_one (h 0).1, mul_zero]

end
end CoreLib.Counting
