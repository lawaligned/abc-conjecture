module

public import Arithmetic.CoreLib.Counting.AndImpInjOnAbsEq
import Arithmetic.CoreLib.Counting.MulAlongLe
import Arithmetic.CoreLib.Counting.MulCardAddOneEqGtIndic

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
namespace NSAndImpInj

lemma card_mul_abs_col (P D : Type) [Fintype P] [Fintype D] [Nonempty D] :
    ∃ col : P → D, ∀ d, card D * #{p | col p = d} ≤ card P + card D := by
  have h0 : 0 < card D := Fintype.card_pos
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := P) (β := D × Fin (card P / card D + 1))
    (by simpa using (Nat.lt_mul_div_succ _ h0).le)
  refine ⟨fun p => (e p).1, fun d => ?_⟩
  have h : #{p | (e p).1 = d} ≤ card P / card D + 1 := by
    refine (card_le_card_of_injOn (t := univ) (fun p => (e p).2) (fun _ _ => mem_univ _)
      fun p hp q hq r => e.injective (Prod.ext ?_ r)).trans (by simp)
    exact (mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm
  have := Nat.mul_div_le (card P) (card D)
  exact (Nat.mul_le_mul_left _ h).trans (by rw [mul_add]; omega)

def fn35 (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => a * 2 ^ l + 1

lemma monotone25 (a : ℕ) : Monotone (fn35 a) := monotone_nat_of_le_succ fun l => by
  cases l with
  | zero => exact Nat.zero_le _
  | succ l => simp only [fn35, pow_succ]; nlinarith [Nat.zero_le (a * 2 ^ l)]

lemma mul_add_le_mul_add {a n l : ℕ} (h : fn35 a l ≤ n) : a * 2 ^ l ≤ 2 * n + a := by
  cases l with
  | zero => omega
  | succ l => rw [pow_succ, ← mul_assoc]; simp only [fn35] at h; omega

lemma aux112 (a j n : ℕ) : ∃ l : Fin (j + 1), n ≤ 2 ^ j * a →
    ∀ m : Fin (j + 1), fn35 a m ≤ n ∧ n < fn35 a (m + 1) ↔ l = m := by
  by_cases h : n ≤ 2 ^ j * a
  swap; · exact ⟨0, (absurd · h)⟩
  have hj : n < fn35 a (j + 1) := by rw [fn35, mul_comm]; omega
  have ex : ∃ l, n < fn35 a (l + 1) := ⟨j, hj⟩
  have h1 := Nat.find_spec ex
  have h2 : fn35 a (Nat.find ex) ≤ n := by
    rcases e : Nat.find ex with _ | l
    exacts [Nat.zero_le _, not_lt.1 (Nat.find_min ex (by omega))]
  refine ⟨⟨Nat.find ex, Nat.lt_succ_of_le (Nat.find_min' ex hj)⟩, fun _ m => ⟨fun k => Fin.ext ?_, ?_⟩⟩
  · have := (monotone25 a).reflect_lt (k.1.trans_lt h1)
    have := Nat.find_min' ex k.2
    simp only; omega
  · rintro rfl; exact ⟨h2, h1⟩

variable [Val]

lemma mul_add_mul_add_mul_card_add {ι J : Type} [Fintype J] {s s' w n : ℕ} {Φ Ψ : (ι → F) → GroupRing} (r : J → ι) (h : fn163 s Φ) (h' : fn163 s' Ψ)
    (tendstoAtTop : card J < 2 ^ w) (hn : n < 2 ^ w) :
    fn163 (10 * s + 10 * s' + 2000 * (card J + w + 1)) fun x => if wt (fun j => x (r j)) < n then Φ x else Ψ x := by
  have v : ∀ t, Unary fun x : ι ⊕ Option (Fin w) → F => x (.inr t) := fun t => Unary.aux45 _
  have hw : ∀ x : ι → F, encode (invFunEncodeLemma_prj w (wt fun j => x (r j))) = wt fun j => x (r j) := fun x =>
    encode_invFun_eq_prj ((card_le_univ _).trans_lt tendstoAtTop)
  refine aux524 (aux523 (elim_of_card_add ((add_eq_gt_indic (mul_card_add_one_eq_gt_indic (fun j => Unary.aux45 (.inl (r j))) fun i => v (some i))
    (NS181.mul_add_one_eq4 w (fun i => v (some i)) (fun i => Unary.const (invFunEncodeLemma_prj w n i)) (Unary.const 0) (v none))).mul
    (mul_add_mul_eq_gt_eq_one (v none) (eq_gt_eq_gt11 h .inl) (eq_gt_eq_gt11 h' .inl)))) (by simp; omega)) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, encode_invFun_eq_prj hn]
  have e : ∀ u : Option (Fin w) → F, ((encode fun i => u (some i)) = wt (fun j => x (r j)) ∧
      (u none = 1 ↔ (encode fun i => u (some i)) < n)) ↔
      u = fun t => t.elim (indic (wt (fun j => x (r j)) < n)) (invFunEncodeLemma_prj w (wt fun j => x (r j))) := fun u => by
    refine ⟨fun ⟨a, b⟩ => funext ?_, ?_⟩
    · rintro (_ | i)
      exacts [eq_indic_iff_eq.2 (a ▸ b), congrFun (eq_invFun a) i]
    · rintro rfl
      exact ⟨hw x, indic_eq_one_iff.trans (iff_of_eq (congrArg (· < n) (hw x).symm))⟩
  simp only [e, sum_indic_eq_mul_eq2, Option.elim_none, indic_eq_one_iff]

theorem eq48 : ∃ c, 0 < c ∧ ∀ (J Kv D : Type) [Fintype J] [Fintype Kv] [Fintype D] [Nonempty D] (j a k : ℕ),
    card J ≤ 2 ^ j * a → 2 ^ j * a ≤ 2 ^ k → card D ≤ a →
    ∃ (P : Type) (_ : Fintype P) (ν : (J → F) → J → P) (col : P → D), card P ≤ c * (j + 1) * (2 ^ j * a) ∧
      AndImpInjOnAbsEq (c * (j + 1) ^ 2 * (2 ^ j * a) * (card Kv + k + j + 1)) Kv (fun _ => True) ν ∧
      ∀ S d, card D * #{i | S i = 1 ∧ col (ν S i) = d} ≤ c * (j + 1) * (2 * wt S + a) := by
  obtain ⟨c, hc⟩ := eqEq3
  refine ⟨210 * c + 88000, by omega, fun J Kv D _ _ _ _ j a k tendstoAtTop hk hD => ?_⟩
  have a0 : 0 < a := Fintype.card_pos.trans_le hD
  have split : ∀ l : Fin (j + 1), 2 ^ (j - l) * (a * 2 ^ (l : ℕ)) = 2 ^ j * a := fun l => by
    rw [mul_comm a, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ l.2)]
  have small : ∀ l : Fin (j + 1), a * 2 ^ (l : ℕ) ≤ 2 ^ j * a := fun l =>
    split l ▸ Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  choose P _ ν hP inj eq44 using fun l : Fin (j + 1) =>
    hc J Kv (j - l) (a * 2 ^ (l : ℕ)) k (split l ▸ tendstoAtTop) ((small l).trans hk)
  replace hP : ∀ l, card (P l) ≤ c * (j + 1) * (a * 2 ^ (l : ℕ)) := fun l => (hP l).trans (by gcongr; omega)
  choose col hcol using fun l => card_mul_abs_col (P l) D
  choose sc h6 using aux112 a j
  have hw : ∀ S : J → F, wt S ≤ 2 ^ j * a := fun S => (card_le_univ _).trans tendstoAtTop
  have window : ∀ S : J → F, fn35 a (sc (wt S)) ≤ wt S ∧ wt S ≤ a * 2 ^ (sc (wt S) : ℕ) := fun S =>
    ((h6 _ (hw S) _).2 rfl).imp_right Nat.le_of_lt_succ
  refine ⟨Σ l, P l, inferInstance, fun S i => ⟨sc (wt S), ν _ S i⟩, fun p => col _ p.2, ?_,
    ⟨fun S _ i hi i' hi' e => inj _ S (window S).2 hi hi' (by simpa using e), ?_⟩, fun S d => ?_⟩
  · rw [Fintype.card_sigma]
    refine (sum_le_sum fun l _ => hP l).trans ?_
    rw [← mul_sum, ← mul_sum, Fin.sum_univ_eq_sum_range (2 ^ ·), Nat.geomSum_eq le_rfl]
    calc c * (j + 1) * (a * ((2 ^ (j + 1) - 1) / (2 - 1))) ≤ c * (j + 1) * (a * (2 ^ j * 2)) := by gcongr; omega
      _ = 2 * c * (j + 1) * (2 ^ j * a) := by ring
      _ ≤ _ := by gcongr; omega
  swap
  · have h1 : #{i | S i = 1 ∧ col _ (ν (sc (wt S)) S i) = d} ≤ #{p | col (sc (wt S)) p = d} :=
      card_le_card_of_injOn (ν _ S) (fun i hi => by simpa using (mem_filter.1 hi).2.2)
        fun i hi i' hi' e => inj _ S (window S).2 (mem_filter.1 hi).2.1 (mem_filter.1 hi').2.1 e
    refine (Nat.mul_le_mul_left _ h1).trans ((hcol _ d).trans ?_)
    have h2 := (hP _).trans (Nat.mul_le_mul_left _ (mul_add_le_mul_add (window S).1))
    have h3 : a ≤ (j + 1) * (2 * wt S + a) := by nlinarith
    nlinarith [Nat.zero_le (c * ((j + 1) * (2 * wt S + a)))]
  obtain ⟨M, hM⟩ : ∃ M, M = (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) := ⟨_, rfl⟩
  have h8 : 0 < 2 ^ j * a := by positivity
  have h9 : c * M = c * (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) := by rw [hM]; ring
  have zero : ∀ l, fn163 (c * M) fun x : J ⊕ (J ⊕ Σ l, P l) × Kv → F =>
      indic (∀ (p : P l) k, x (.inr (.inr ⟨l, p⟩, k)) = 0) := fun l =>
    aux523 (card_mul_eq_gt fun p : P l => card_mul_eq_gt fun k : Kv =>
      have v := Unary.aux45 (ι := J ⊕ (J ⊕ Σ l, P l) × Kv) (.inr (.inr ⟨l, p⟩, k))
      one_eq_gt_indic v v v fun u _ _ => u = 0)
      (h9 ▸ Nat.mul_le_mul ((hP l).trans (Nat.mul_le_mul_left _ (small l))) (by omega))
  have fill := fun l : Fin (j + 1) => aux523 (s' := c * M) (eq_gt_eq_gt11 (κ := J ⊕ (J ⊕ Σ l, P l) × Kv) (eq44 l)
    (Sum.map id (Prod.map (Sum.map id (Sigma.mk l)) id))) (by rw [split, h9]; gcongr <;> omega)
  have hk' : 2 ^ j * a + 1 < 2 ^ (k + 2) := by have := Nat.two_pow_pos k; rw [pow_add]; omega
  have ht : ∀ l : Fin (j + 1), fn35 a (l + 1) < 2 ^ (k + 2) := fun l => by have := small l; rw [fn35]; omega
  have h10 : card J + (k + 2) + 1 ≤ 4 * M := by
    have h1 : 2 ^ j * a * (k + 1) ≤ M := by
      rw [hM]; exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ j.succ_pos) (by omega)
    nlinarith [Nat.zero_le (2 ^ j * a * k), Nat.le_mul_of_pos_left k h8]
  refine aux524 (aux523 (card_mul_eq_gt_prod fun l : Fin (j + 1) => mul_add_mul_add_mul_card_add Sum.inl (mul_add_mul_add_mul_card_add Sum.inl (zero l) (fill l)
    (w := k + 2) (by omega) ((monotone25 a (Nat.le_succ _)).trans_lt (ht l))) (zero l) (by omega) (ht l)) ?_) fun x => ?_
  · rw [Fintype.card_fin]
    refine (Nat.mul_le_mul_left _ (show _ ≤ (210 * c + 88000) * M by linarith)).trans (le_of_eq ?_)
    rw [hM]; ring
  simp only [Sum.map_inl, Sum.map_inr, Prod.map_apply, id, true_and, Sigma.forall, indic_groupRing_eq_prod (J := Fin (j + 1))]
  generalize hS : (fun j => x (.inl j)) = S
  simp only [congrFun hS]
  refine prod_congr rfl fun l _ => ?_
  by_cases hl : sc (wt S) = l
  · subst hl
    have h1 : wt S < fn35 a (sc (wt S) + 1) := Nat.lt_succ_of_le (window S).2
    simp [one3, (window S).2, h1, (window S).1.not_gt]
  · have e : ∀ v (p : P l), one3 S (fun i => (⟨sc (wt S), ν _ S i⟩ : Σ l, P l)) v ⟨l, p⟩ = 0 := fun v p =>
      one_eq_zero9 fun i _ e => hl (congrArg Sigma.fst e)
    simp only [e]
    split_ifs with h1 h2
    exacts [rfl, absurd ((h6 _ (hw S) l).1 ⟨not_lt.1 h2, h1⟩) hl, rfl]

end NSAndImpInj
end
end CoreLib.Counting
