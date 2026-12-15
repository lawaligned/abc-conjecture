module

public import Arithmetic.CoreLib.Counting.IndicEqOneIff

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
noncomputable section
variable [V : Val]
namespace Pred13

lemma add_eq_gt_indic_encode_eq_encode {ι : Type} [Nonempty ι] {m n : ℕ} {a : (ι → F) → Fin m → F} {b : (ι → F) → Fin n → F}
    (ha : ∀ i, Unary (a · i)) (hb : ∀ i, Unary (b · i)) : fn163 (m + n) fun x => indic (encode (a x) = encode (b x)) := by
  refine (card_eq_gt_indic_eq (unary_eq_gt_aux (w := m + n) ha) (unary_eq_gt_aux (w := m + n) hb)).mono (by simp) fun x => indic_eq_indic ?_
  rw [← injective_encode_eq_prj.eq_iff, encode_aux_eq_encode (Nat.le_add_right m n), encode_aux_eq_encode (Nat.le_add_left n m)]

omit V in
lemma sum_mem_encode_lt {J : Type} {v n : ℕ} {S : Finset J} (h : #S ≤ 2 ^ n) (a : J → Fin v → F) :
    ∑ j ∈ S, encode (a j) < 2 ^ (v + n) := by
  have h1 : ∑ j ∈ S, encode (a j) ≤ #S * (2 ^ v - 1) :=
    sum_le_card_nsmul _ _ _ fun j _ => Nat.le_sub_one_of_lt (encode_lt_pow_prj _)
  have h2 : 2 ^ n * (2 ^ v - 1) < 2 ^ n * 2 ^ v :=
    Nat.mul_lt_mul_of_pos_left (Nat.sub_one_lt (by positivity)) (by positivity)
  have h3 := Nat.mul_le_mul_right (2 ^ v - 1) h
  rw [pow_add, mul_comm]; omega

omit V in
lemma sum_mem_eq_sum_of_exists_bool {J : Type} {m : ℕ} {S : Finset J} (h : #S ≤ 2 * m) :
    ∃ H : Bool → Finset J, (∀ b, #(H b) ≤ m) ∧ ∀ f : J → ℕ, ∑ j ∈ S, f j = ∑ j ∈ H true, f j + ∑ j ∈ H false, f j := by
  obtain ⟨A, hA, hc⟩ := exists_subset_card_eq (s := S) (n := min m #S) (min_le_right _ _)
  refine ⟨fun b => cond b (S \ A) A, ?_, fun f => (sum_sdiff hA).symm⟩
  rintro (_ | _)
  · simp [hc]
  · simp only [Bool.cond_true, card_sdiff_of_subset hA, hc]; omega

lemma eq_gt_indic_encode {J : Type} {v : ℕ} (n : ℕ) : ∃ s, s + 8 * (v + n) + 15 ≤ 2 ^ n * (15 * (v + 1)) ∧
    ∀ (S : Finset J) (ι : Type) [Nonempty ι] (a : (ι → F) → J → Fin v → F) (o : (ι → F) → Fin (v + n) → F),
      #S ≤ 2 ^ n → (∀ j i, Unary (a · j i)) → (∀ i, Unary (o · i)) →
      fn163 s fun x => indic (encode (o x) = ∑ j ∈ S, encode (a x j)) := by
  induction n with
  | zero =>
    refine ⟨2 * v, by omega, fun S ι _ a o hS ha ho => ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact (add_eq_gt_indic_encode_eq_encode (b := fun _ => (0 : Fin 0 → F)) ho nofun).mono (by omega) fun x => by simp [encode_eq_sum_mul_prj]
    · obtain rfl : S = {j} := eq_singleton_iff_unique_mem.2 ⟨hj, fun i hi => card_le_one.1 hS i hi j hj⟩
      exact (add_eq_gt_indic_encode_eq_encode ho (ha j)).mono (by omega) fun x => by simp
  | succ n ih =>
    obtain ⟨s, hs, ih⟩ := ih
    refine ⟨2 * (v + n) + (2 * s + (6 * (v + (n + 1)) + 1)), by rw [pow_succ, mul_right_comm]; omega,
      fun S ι _ a o hS ha ho => ?_⟩
    obtain ⟨H, hH, e⟩ := sum_mem_eq_sum_of_exists_bool (m := 2 ^ n) (hS.trans_eq (pow_succ' 2 n))
    have hw : v + n ≤ v + (n + 1) := by omega
    refine (card_mul_add_eq (w := v + n) (v := fun x b => ∑ j ∈ H b, encode (a x j))
      (p := fun x c => encode (o x) = c true + c false) (fun x b => sum_mem_encode_lt (hH b) _)
      (card_mul_eq_gt fun b => ih (H b) (ι ⊕ Bool × Fin (v + n)) (fun x => a fun i => x (.inl i))
        (fun x i => x (.inr (b, i))) (hH b) (fun j i => (ha j i).eq_gt_eq_gt2 Sum.inl) fun i => Unary.aux45 _)
      (aux524 (mul_add_one_eq_of_imp_fin (v + (n + 1)) (a := fun x => aux24 _ fun i => x (.inr (true, i)))
        (b := fun x => aux24 _ fun i => x (.inr (false, i))) (unary_eq_gt_aux fun _ => Unary.aux45 _) (unary_eq_gt_aux fun _ => Unary.aux45 _)
        (fun i => (ho i).eq_gt_eq_gt2 Sum.inl) (Unary.const 0)) fun x => ?_)).mono (by simp) fun x => by rw [e]
    simp only [encode_aux_eq_encode hw, ZMod.val_zero, add_zero]

omit V in
lemma and_le_and (m : ℕ) : ∃ n, m ≤ 2 ^ n ∧ 2 ^ n ≤ 2 * m + 1 := by
  refine ⟨Nat.clog 2 m, Nat.le_pow_clog one_lt_two _, ?_⟩
  rcases le_or_gt m 1 with h | h
  · simp [Nat.clog_of_right_le_one h]
  · have := Nat.pow_pred_clog_lt_self one_lt_two h
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h), pow_succ]; omega

variable {ι J : Type} [Nonempty ι] [Fintype J]

lemma mul_card_mul_add_one_add_eq {v w : ℕ} {a : (ι → F) → J → Fin v → F} {o : (ι → F) → Fin w → F} (ha : ∀ j i, Unary (a · j i))
    (ho : ∀ i, Unary (o · i)) :
    fn163 (45 * (card J * (v + 1)) + w) fun x => indic (encode (o x) = ∑ j, encode (a x j)) := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact (add_eq_gt_indic_encode_eq_encode (b := fun _ => (0 : Fin 0 → F)) ho nofun).mono (by omega) fun x => by simp [encode_eq_sum_mul_prj]
  obtain ⟨n, h1, h2⟩ := and_le_and (card J)
  obtain ⟨s, hs, ht⟩ := eq_gt_indic_encode (J := J) (v := v) n
  refine (card_mul_add_eq (G := Unit) (w := v + n) (v := fun x _ => ∑ j, encode (a x j))
    (p := fun x c => encode (o x) = c ()) (fun x _ => sum_mem_encode_lt h1 _)
    (card_mul_eq_gt fun b => ht univ (ι ⊕ Unit × Fin (v + n)) (fun x => a fun i => x (.inl i))
      (fun x i => x (.inr (b, i))) h1 (fun j i => (ha j i).eq_gt_eq_gt2 Sum.inl) fun i => Unary.aux45 _)
    (add_eq_gt_indic_encode_eq_encode (fun i => (ho i).eq_gt_eq_gt2 Sum.inl) fun i => Unary.aux45 (Sum.inr ((), i)))).mono ?_ fun x => rfl
  have h3 : 2 ^ n ≤ 3 * card J := by have : 0 < card J := Fintype.card_pos; omega
  have h4 := Nat.mul_le_mul_right (15 * (v + 1)) h3
  have h5 : 3 * card J * (15 * (v + 1)) = 45 * (card J * (v + 1)) := by ring
  simp only [Fintype.card_unit]; omega

omit [Nonempty ι] in
lemma eq_sum_eq_one (a : J → F) : wt a = ∑ j, encode fun _ : Fin 1 => a j := by
  rw [wt, card_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases eq_zero_or_eq_one (a j) with e | e <;> simp [e, encode_eq_sum_mul_prj, ZMod.val_one]

omit V [Nonempty ι] in
lemma le61 (a : J → F) : wt a ≤ card J := card_le_univ _

lemma count2 {w : ℕ} {a : (ι → F) → J → F} {o : (ι → F) → Fin w → F} (ha : ∀ j, Unary (a · j))
    (ho : ∀ i, Unary (o · i)) : fn163 (90 * card J + w) fun x => indic (encode (o x) = wt (a x)) :=
  (mul_card_mul_add_one_add_eq (a := fun x j (_ : Fin 1) => a x j) (fun j _ => ha j) ho).mono (by omega) fun x => by rw [eq_sum_eq_one]

def subOneSub_le {n : ℕ} (j : Fin n) : Fin n := ⟨j - 1, (Nat.sub_le _ _).trans_lt j.2⟩

lemma eq_indic_one_lt {n N : ℕ} (o : Fin n → F) : (∀ j, o j = indic (j.1 < N)) ↔
    (∀ j, o j = 1 → o (subOneSub_le j) = 1) ∧ wt o ≤ N ∧ (wt o < N → ∀ j, o j = 1) := by
  simp only [eq_indic_iff_eq]
  have key : (∀ j, o j = 1 → o (subOneSub_le j) = 1) → ∀ j : Fin n, j.1 < wt o ↔ o j = 1 := fun h j => by
    refine Fin.lt_card_filter_univ_iff_apply_of_imp (o · = 1) fun i k hk hi => ?_
    obtain ⟨i, hi'⟩ := i
    induction i with
    | zero => rwa [show k = ⟨0, hi'⟩ from Fin.ext (Nat.le_zero.1 hk)]
    | succ i ih =>
      rcases hk.eq_or_lt with e | l
      exacts [e ▸ hi, ih (by omega) (Nat.le_of_lt_succ l) (h _ hi)]
  have hn : wt o ≤ n := (le61 o).trans_eq (Fintype.card_fin n)
  constructor
  · intro h
    have mono : ∀ j, o j = 1 → o (subOneSub_le j) = 1 := fun j hj => (h _).2 ((Nat.sub_le _ _).trans_lt ((h j).1 hj))
    refine ⟨mono, not_lt.1 fun l => ?_, fun l j => ?_⟩
    · exact lt_irrefl N ((h ⟨N, l.trans_le hn⟩).1 ((key mono _).1 l))
    · rcases hn.eq_or_lt with e | l'
      · exact (key mono j).1 (j.2.trans_eq e.symm)
      · exact absurd ((key mono ⟨_, l'⟩).2 ((h _).2 l)) (lt_irrefl _)
  · rintro ⟨mono, h1, h2⟩ j
    rcases h1.eq_or_lt with e | l
    · rw [← key mono, e]
    · exact iff_of_true (h2 l j) (((key mono j).2 (h2 l j)).trans l)

omit [Nonempty ι] in
lemma mul_add_one_eq_gt_indic_eq {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F} (ha : ∀ i, Unary (a · i))
    (ho : ∀ i, Unary (o · i)) : fn163 (200 * (n + w + 1)) fun x => indic (∀ j, o x j = indic (j.1 < encode (a x))) := by
  have c : ∀ t, Unary fun x : ι ⊕ Option (Fin (n + w)) → F => x (.inr t) := fun t => Unary.aux45 _
  have ho' := fun j => (ho j).eq_gt_eq_gt2 (Sum.inl : ι → ι ⊕ Option (Fin (n + w)))
  have ha' := unary_eq_gt_aux (w := n + w) fun j => (ha j).eq_gt_eq_gt2 (Sum.inl : ι → ι ⊕ Option (Fin (n + w)))
  refine aux523 (card_add_eq_gt (add_eq_gt_indic (add_eq_gt_indic (count2 ho' fun i => c (some i))
    (NS181.mul_add_one_eq4 (n + w) (fun i => c (some i)) ha' (Unary.const 0) (c none)))
    (add_eq_gt_indic (card_mul_eq_gt fun j => one_eq_gt_indic (ho' j) (ho' (subOneSub_le j)) (ho' j) fun p q _ => p = 1 → q = 1)
    (add_eq_gt_indic (NS181.mul_add_one_eq4 (n + w) (fun i => c (some i)) ha' (Unary.const 1) (Unary.const 1))
      (card_mul_eq_gt fun j => one_eq_gt_indic (c none) (ho' j) (ho' j) fun p q _ => p = 1 → q = 1))))
    (fun x t => t.elim (indic (wt (o x) < encode (a x))) (invFunEncodeLemma_prj (n + w) (wt (o x)))) fun x u => ?_) (by simp; omega)
  have hlt : wt (o x) < 2 ^ (n + w) :=
    ((le61 _).trans (by simp)).trans_lt (Nat.lt_two_pow_self (n := n + w))
  simp only [Sum.elim_inl, Sum.elim_inr, encode_aux_eq_encode (Nat.le_add_left w n), zero_ne_one, and_false, or_false, and_true,
    true_iff, ← le_iff_lt_or_eq, eq_indic_one_lt]
  refine (and_congr_left' ⟨fun h => funext ?_, ?_⟩).trans (and_congr_right ?_)
  · rintro (_ | i)
    exacts [eq_indic_iff_eq.2 (h.1 ▸ h.2), congrFun (eq_invFun h.1) i]
  · rintro rfl
    simp only [Option.elim, encode_invFun_eq_prj hlt, indic_eq_one_iff, and_self]
  · rintro rfl
    simp only [Option.elim, encode_invFun_eq_prj hlt, indic_eq_one_iff, imp_forall_iff]

end Pred13
end
end CoreLib.Counting
