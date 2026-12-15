module

public import Arithmetic.CoreLib.Counting.CutOutInWeight
import Arithmetic.CoreLib.Counting.IndicEqIndic

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical NSAux21
open Fintype (card)
noncomputable section

structure Struct4 (X : Type) (J z : ℕ) where
  t : Fin J → X → ℤ
  h : Fin J → ℤ
  dg : Bool → Fin (z + 1) → X → SignType

abbrev finOptionFin (J z : ℕ) := Fin J ⊕ Option (Fin 3 × Fin (z + 1))

variable {X α1 : Type} {J z : ℕ}
def Struct4.fn67 (B : Struct4 X J z) (lo hi : ℕ) (c : Fin 3) (k : Fin (z + 1)) (x : X) : SignType × ℤ :=
  ![(B.dg false k x, (lo : ℤ) - k.1), (B.dg true k x, -((hi : ℤ) + k.1)), (-B.dg false k x, (lo : ℤ) - k.1)] c
def Struct4.term (B : Struct4 X J z) (lo hi i : ℕ) (I : X → Prop) (x : X) : finOptionFin J z → GroupRing :=
  Sum.elim (fun j => (B.t j x : GroupRing) * mono i (1, -B.h j)) fun o =>
    o.elim (indic (I x)) fun d => mono i (B.fn67 lo hi d.1 d.2 x)
def Struct4.Spec (B : Struct4 X J z) (lo hi acc : ℕ) (I : X → Prop) : Prop :=
  (∀ j, -(lo : ℤ) ≤ B.h j ∧ B.h j < hi) ∧ ∀ x, (indic (I x) : ℚ) = ∑ j, (2 : ℚ) ^ B.h j * B.t j x +
      ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) + ∑ k, ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) ∧
    |∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)| ≤ 1 / 2 ^ acc

private lemma aux506 {E : ℤ} {lo acc : ℕ} (h : |(E : ℚ) / 2 ^ lo| ≤ 1 / 2 ^ acc) (hz : lo ≤ acc + z) :
    |E| ≤ 2 ^ z := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ lo), div_le_div_iff₀ (by positivity) (by positivity),
    one_mul] at h
  have h' : |(E : ℚ)| * 2 ^ acc ≤ 2 ^ z * 2 ^ acc :=
    h.trans (by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega))
  exact_mod_cast le_of_mul_le_mul_right h' (by positivity)

theorem and_spec {I : X → Prop} {_ : DecidablePred I} {And3 : (X → ℤ) → Prop} {lo hi acc : ℕ}
    (h : ExistsFinImpFinImp (fun x => if I x then 1 else 0) And3 J lo hi acc z) (hz : lo ≤ acc + z) :
    ∃ B : Struct4 X J z, (∀ j, And3 (B.t j)) ∧ B.Spec lo hi acc I := by
  obtain ⟨t, h, E, Z, ht, hx⟩ := h
  choose oneVariableModPSystem hE using fun x => aux457 (aux506 (hx x).2.1 hz)
  choose x2 eqGt5 using fun x => aux457 (hx x).2.2
  have h6 : ∀ x, ∑ k, ((oneVariableModPSystem x k : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) = E x / 2 ^ lo := fun x => by
    rw [hE x, Int.cast_sum, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_assoc]
  have hZ' : ∀ x, ∑ k, ((x2 x k : ℤ) : ℚ) * 2 ^ (hi + k.1) = 2 ^ hi * Z x := fun x => by
    rw [eqGt5 x, Int.cast_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [pow_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_left_comm]
  refine ⟨⟨t, h, fun c k x => cond c (x2 x k) (oneVariableModPSystem x k)⟩, fun j => (ht j).1, fun j => (ht j).2, fun x => ?_⟩
  simp only [Bool.cond_true, Bool.cond_false, h6, hZ']
  refine ⟨?_, (hx x).2.1⟩
  rw [← (hx x).1, indic_eq_one_prj]
  split_ifs with hI <;> simp [hI]

def fn180 [Fintype α1] (st : α1 → finOptionFin J z) (c : Fin 3) : ℕ := #{b | ∃ k, st b = .inr (some (c, k))}
def Pred27 [Fintype α1] (κ : ℕ) (s : Tri) (st : α1 → finOptionFin J z) : Prop :=
  s.elim ((∀ b, st b ≠ .inr none) ∧ fn180 st 2 = 0 ∧ fn180 st 0 ≤ κ ∧ fn180 st 1 ≤ κ) fun c =>
    cond c ((∀ b, st b ≠ .inr none) ∧ fn180 st 2 = 0 ∧ fn180 st 0 ≤ κ ∧ κ < fn180 st 1)
      ((∀ b j, st b ≠ .inl j) ∧ fn180 st 1 = 0 ∧ κ < fn180 st 0)
def Struct4.fn212 [Fintype α1] (B : Struct4 X J z) (lo hi i κ : ℕ) (I : X → Prop) (x : α1 → X) (s : Tri) : GroupRing :=
  ∑ st : α1 → finOptionFin J z, indic (Pred27 κ s st) * ∏ b, B.term lo hi i I (x b) (st b)

private def ExistsEqInr (c : Fin 3) (s : finOptionFin J z) : Prop := ∃ k, s = .inr (some (c, k))
private def NeInlAnd (s : finOptionFin J z) : Prop := (∀ j, s ≠ .inl j) ∧ ¬ ExistsEqInr 1 s
private def NeInrNone (s : finOptionFin J z) : Prop := s ≠ .inr none ∧ ¬ ExistsEqInr 2 s

section values
variable {B : Struct4 X J z} {lo hi acc i : ℕ} {I : X → Prop}

private def Struct4.mulMul (B : Struct4 X J z) (lo : ℕ) (x : X) : ℚ := ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)

private lemma term_inl_eq_pow (x : X) (j : Fin J) : ev (B.term lo hi i I x (.inl j)) = 2 ^ B.h j * B.t j x := by
  simp [Struct4.term, mul_eq_mul3, eq109, groupRing_eq, mul_comm]
private lemma term_inr_none_eq (x : X) : ev (B.term lo hi i I x (.inr none)) = indic (I x) := indic_eq_indic3 _
private lemma term_inr_some_zero (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (0, k)))) = ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) := by
  simp [Struct4.term, Struct4.fn67, eq109]
private lemma term_inr_some_one (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (1, k)))) = ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) := by
  rw [← zpow_natCast, Nat.cast_add, ← neg_neg ((hi : ℤ) + k.1)]
  exact eq109 _
private lemma term_inr_some_eq (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (2, k)))) = -(((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := by
  simp [Struct4.term, Struct4.fn67, eq109]

private lemma sum_eq_sum_inl (f : finOptionFin J z → ℚ) : ∑ s, f s = ∑ j, f (.inl j) + (f (.inr none) +
    (∑ k, f (.inr (some (0, k))) + ∑ k, f (.inr (some (1, k))) + ∑ k, f (.inr (some (2, k))))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three]

private lemma sum_indic_eq_decide_existsEq_zero_mul (x : X) (v : Bool) :
    ∑ s, indic (v = decide (ExistsEqInr 0 s)) * (indic (NeInlAnd s) * ev (B.term lo hi i I x s)) =
      cond v (B.mulMul lo x) (indic (I x) - B.mulMul lo x) := by
  rw [sum_eq_sum_inl]
  simp only [term_inl_eq_pow, term_inr_none_eq, term_inr_some_zero, term_inr_some_one, term_inr_some_eq]
  cases v <;> simp [ExistsEqInr, NeInlAnd, Struct4.mulMul, sub_eq_add_neg]

private lemma sum_indic_eq_decide (h : B.Spec lo hi acc I) (x : X) (v : Bool) :
    ∑ s, indic (v = decide (ExistsEqInr 0 s)) * (indic (NeInrNone s) * ev (B.term lo hi i I x s)) =
      cond v (B.mulMul lo x) (indic (I x) - B.mulMul lo x) := by
  rw [sum_eq_sum_inl, (h.2 x).1, add_right_comm (∑ j, (2 : ℚ) ^ B.h j * B.t j x)]
  simp only [term_inl_eq_pow, term_inr_none_eq, term_inr_some_zero, term_inr_some_one, term_inr_some_eq]
  cases v <;> simp [ExistsEqInr, NeInrNone, Struct4.mulMul]

private lemma existsEq_term (x : X) {s : finOptionFin J z} (hs : ExistsEqInr 1 s) : ExistsEqPow hi (ev (B.term lo hi i I x s)) := by
  obtain ⟨k, rfl⟩ := hs
  exact ⟨B.dg true k x * 2 ^ k.1, by rw [term_inr_some_one, zpow_natCast, pow_add]; push_cast; ring⟩

private lemma existsEq_sub_term (h : B.Spec lo hi acc I) (x : X) (s : finOptionFin J z) :
    ExistsEqPow (-lo) (ev (B.term lo hi i I x s)) := by
  have hE : ∀ k : Fin (z + 1), ExistsEqPow (-lo) (((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := fun k =>
    existsEq3 ⟨B.dg false k x, mul_comm _ _⟩ (by omega)
  rcases s with j | _ | ⟨c, k⟩
  · exact existsEq3 ⟨_, term_inl_eq_pow x j⟩ (h.1 j).1
  · exact term_inr_none_eq (B := B) x ▸ existsEq3 (existsEq_zero_indic _) (by omega)
  · fin_cases c
    · exact term_inr_some_zero (B := B) x k ▸ hE k
    · exact existsEq3 (existsEq_term x ⟨k, rfl⟩) (by omega)
    · simpa [term_inr_some_eq] using existsEq_sub existsEq_zero (hE k)

private lemma supportedBetween_add_one_term (x : X) (s : finOptionFin J z) : SupportedBetween i (i + 1) (B.term lo hi i I x s) := by
  rcases s with j | _ | d
  · exact (SupportedBetween.aux167 _).mul (supportedBetween_mono _ le_rfl i.lt_succ_self)
  · exact (ExistsSignTypeEq.indic _).f670928
  · exact supportedBetween_mono _ le_rfl i.lt_succ_self

variable [Fintype α1] {κ : ℕ}

private lemma finOption_indic_pred_mul_of_eq_sum (x : α1 → X) (s : Tri) : ev (B.fn212 lo hi i κ I x s) =
    ∑ st : α1 → finOptionFin J z, indic (Pred27 κ s st) * ∏ b, ev (B.term lo hi i I (x b) (st b)) :=
  (sumEq_sum_mem_eq _ _).trans (sum_congr rfl fun st _ => by rw [← ev, mul_eq_mul3, indic_eq_indic3, prod_mem_eq_prod_mem])

private lemma eq_abs_existsEq (st : α1 → finOptionFin J z) (c : Fin 3) : fn180 st c = #{b | ExistsEqInr c (st b)} := by
  unfold fn180 ExistsEqInr
  congr

private lemma bool_indic_abs_eq_of_sum (w : ℕ → Prop) (L : finOptionFin J z → Prop) (g : α1 → finOptionFin J z → ℚ) :
    ∑ st : α1 → finOptionFin J z, indic ((∀ b, L (st b)) ∧ w (fn180 st 0)) * ∏ b, g b (st b) =
      ∑ S : α1 → Bool, indic (w #{b | S b = true}) *
        ∏ b, ∑ s, indic (S b = decide (ExistsEqInr 0 s)) * (indic (L s) * g b s) := by
  simp only [← sum_prod_eq_prod, prod_mul_distrib, prod_indic_eq_indic, ← funext_iff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp only [mul_left_comm (indic (w _) : ℚ), sum_indic_eq_mul_eq2, decide_eq_true_eq]
  rw [← indic_mul_indic_eq_indic_and, mul_assoc, eq_abs_existsEq]

private lemma eq_zero_iff_not {st : α1 → finOptionFin J z} {c : Fin 3} : fn180 st c = 0 ↔ ∀ b, ¬ ExistsEqInr c (st b) := by
  simp [fn180, ExistsEqInr]

private lemma bool_indic_lt_abs (x : α1 → X) : ev (B.fn212 lo hi i κ I x (some false)) =
    ∑ S : α1 → Bool, indic (κ < #{b | S b = true}) *
      ∏ b, cond (S b) (B.mulMul lo (x b)) (indic (I (x b)) - B.mulMul lo (x b)) := by
  simp only [← sum_indic_eq_decide_existsEq_zero_mul (hi := hi) (i := i)]
  rw [finOption_indic_pred_mul_of_eq_sum, ← bool_indic_abs_eq_of_sum (κ < ·) NeInlAnd fun b => fun s => ev (B.term lo hi i I (x b) s)]
  refine sum_congr rfl fun st _ => congrArg (· * _) (indic_eq_indic ?_)
  simp only [Pred27, Option.elim, Bool.cond_false, eq_zero_iff_not, NeInlAnd, forall_and, and_assoc]

private lemma bool_indic_abs_eq (h : B.Spec lo hi acc I) (x : α1 → X) :
    ev (B.fn212 lo hi i κ I x none) + ev (B.fn212 lo hi i κ I x (some true)) =
    ∑ S : α1 → Bool, indic (#{b | S b = true} ≤ κ) *
      ∏ b, cond (S b) (B.mulMul lo (x b)) (indic (I (x b)) - B.mulMul lo (x b)) := by
  simp only [← sum_indic_eq_decide (i := i) h]
  rw [finOption_indic_pred_mul_of_eq_sum, finOption_indic_pred_mul_of_eq_sum, ← bool_indic_abs_eq_of_sum (· ≤ κ) NeInrNone fun b => fun s => ev (B.term lo hi i I (x b) s),
    ← sum_add_distrib]
  refine sum_congr rfl fun st _ => ?_
  rw [← add_mul]
  congr 1
  simp only [Pred27, Option.elim, Bool.cond_true, eq_zero_iff_not, NeInrNone, forall_and, and_assoc, ← not_le]
  by_cases h1 : fn180 st 1 ≤ κ <;> simp [h1, -not_le]

private lemma sum_eq_indic (h : B.Spec lo hi acc I) (x : α1 → X) :
    ∑ s, ev (B.fn212 lo hi i κ I x s) = indic (∀ b, I (x b)) := by
  rw [sum_eq_none_add_some_true_add, ← add_assoc, bool_indic_abs_eq h, bool_indic_lt_abs, ← sum_add_distrib]
  have h6 : ∀ n : ℕ, (indic (n ≤ κ) + indic (κ < n) : ℚ) = 1 := fun n => by
    by_cases hn : n ≤ κ <;> simp [hn, ← not_le]
  simp only [← add_mul, h6, one_mul]
  rw [sum_prod_eq_prod fun b v => cond v (B.mulMul lo (x b)) (indic (I (x b)) - B.mulMul lo (x b)), ← prod_indic_eq_indic]
  simp

private lemma aux522 (h : B.Spec lo hi acc I) (x : α1 → X) :
    |ev (B.fn212 lo hi i κ I x (some false))| ≤ 2 ^ (2 * card α1) / 2 ^ (acc * κ) := by
  let g : α1 → Tri → ℚ := fun b s => s.elim (indic (I (x b)) - B.mulMul lo (x b)) fun c => cond c 0 (B.mulMul lo (x b))
  have hg : ∀ b, ∑ t, g b t = indic (I (x b)) := fun b => by simp [g]
  have hS := bool_mul_prod_cond (fun S => indic (κ < #{b | S b = true})) g
  simp only [decide_eq_true_eq, hg] at hS
  rw [bool_indic_lt_abs]
  refine (hS.symm ▸ aux511 g (fun b => ?_) fun b => (h.2 (x b)).2 :)
  rw [hg]
  by_cases hI : I (x b) <;> simp [hI]

private lemma existsEq_mul_sub_mul_card (h : B.Spec lo hi acc I) (x : α1 → X) (s : Tri) {n : ℕ}
    (hn : ∀ st : α1 → finOptionFin J z, Pred27 κ s st → n ≤ fn180 st 1) :
    ExistsEqPow (hi * n - lo * card α1) (ev (B.fn212 lo hi i κ I x s)) := by
  rw [finOption_indic_pred_mul_of_eq_sum]
  refine existsEq_sum_mem fun st _ => ?_
  by_cases hst : Pred27 κ s st
  swap
  · rw [indic_eq_zero hst, zero_mul]
    exact existsEq_zero
  have hfac : ∀ b, ExistsEqPow ((if ExistsEqInr 1 (st b) then (hi : ℤ) else 0) - lo) (ev (B.term lo hi i I (x b) (st b))) := by
    intro b
    split_ifs with hb
    · exact existsEq3 (existsEq_term _ hb) (by omega)
    · exact zero_sub (lo : ℤ) ▸ existsEq_sub_term h _ _
  rw [indic_eq_one hst, one_mul]
  refine existsEq3 (existsEq_sum_mem_prod univ hfac) ?_
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul,
    mul_comm _ (lo : ℤ), mul_comm _ (hi : ℤ)]
  gcongr
  exact eq_abs_existsEq st 1 ▸ hn st hst
end values

theorem struct51 [Fintype α1] {B : Struct4 X J z} {lo hi acc D i κ : ℕ} {I : X → Prop} (h : B.Spec lo hi acc I)
    {p : AbbrevTriEq} (h1 : p.e + 2 * card α1 ≤ acc * κ) (h2 : lo * card α1 ≤ p.b) (h3 : p.ζ + lo * card α1 ≤ hi * κ)
    (x : α1 → X) (h4 : ∀ s, nrm D (B.fn212 lo hi i κ I x s) ≤ 2 ^ p.m) :
    Struct6 D i p (∀ b, I (x b)) (B.fn212 lo hi i κ I x) where
  f670928 _ := SupportedBetween.aux16 fun _ _ => (ExistsSignTypeEq.indic _).f670928.mul (SupportedBetween.aux5 fun _ _ => supportedBetween_add_one_term _ _)
  sum := sum_eq_indic h x
  small := (aux522 h x).trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul, add_comm]
    exact pow_le_pow_right₀ one_le_two h1)
  pole := by
    have : (lo : ℤ) * card α1 ≤ p.b := by exact_mod_cast h2
    exact existsEq3 (existsEq_mul_sub_mul_card h x _ fun _ _ => Nat.zero_le _) (by push_cast; linarith)
  div := by
    have : (p.ζ : ℤ) + lo * card α1 ≤ hi * κ := by exact_mod_cast h3
    exact existsEq3 (existsEq_mul_sub_mul_card h x _ fun _ hst => hst.2.2.2.le) (by linarith)
  norm := h4

end
end CoreLib.Counting
