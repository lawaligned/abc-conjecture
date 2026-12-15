module

public import Arithmetic.CoreLib.Counting.MulCardAddOneEqGtIndic

@[expose] public section

namespace CoreLib.Counting.NSImpImp3
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι : Type} {T w n : ℕ}

lemma mul_add_one_eq3 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, Unary (a · i)) (c : ℕ) :
    fn163 (5 * w + 1) fun x => indic (encode (a x) < c) := by
  by_cases hc : c < 2 ^ w
  · refine aux524 (Counting.NS181.mul_add_one_eq4 w ha (fun i => Unary.const (invFunEncodeLemma_prj w c i)) (Unary.const 0) (Unary.const 1)) fun x => ?_
    simp [encode_invFun_eq_prj hc]
  · exact aux524 eq_gt_one2 fun x => indic_eq_one ((encode_lt_pow_prj _).trans_le (not_lt.1 hc))

lemma mul_add_one_eq_gt_indic_le [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, Unary (a · i)) (c : ℕ) :
    fn163 (5 * w + 1) fun x => indic (c ≤ encode (a x)) := by
  by_cases hc : c < 2 ^ w
  · refine aux524 (Counting.NS181.mul_add_one_eq4 w ha (fun i => Unary.const (invFunEncodeLemma_prj w c i)) (Unary.const 0) (Unary.const 0)) fun x => ?_
    simp [encode_invFun_eq_prj hc]
  · refine aux524 (aux523 (one_eq_gt_indic (Unary.const 0) (Unary.const 0) (Unary.const 0) fun _ _ _ => False) (by omega))
      fun x => indic_eq_indic (iff_false_intro fun h => hc (h.trans_lt (encode_lt_pow_prj _)))

lemma mul_add_eq_gt_indic_lt_add [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, Unary (a · i)) (h off H : ℕ) :
    fn163 (10 * w + 2) fun x => indic (off < h + encode (a x) ∧ h + encode (a x) ≤ H + off) :=
  (add_eq_gt_indic (mul_add_one_eq_gt_indic_le ha (off + 1 - h)) (mul_add_one_eq3 ha (H + off + 1 - h))).mono (by omega)
    fun x => indic_eq_indic (by omega)

omit [Val] in
lemma prod_fin_indic_one (m : ℕ) : ∑ z : Fin n → F, ∏ k : Fin n, (indic (indic (k.1 < m) = (0 : F) → z k = 0) : GroupRing) =
    2 ^ min n m := by
  have one : ∀ k : ℕ, ∑ y : F, (indic (indic (k < m) = (0 : F) → y = 0) : GroupRing) = if k < m then 2 else 1 := fun k => by
    rw [show (univ : Finset F) = {0, 1} from rfl]
    by_cases h : k < m <;> simp [h, one_add_one_eq_two]
  rw [sum_prod_eq_prod fun (k : Fin n) (y : F) => (indic (indic (k.1 < m) = (0 : F) → y = 0) : GroupRing)]
  simp only [one]
  rw [Fin.prod_univ_eq_prod_range (fun k => if k < m then (2 : GroupRing) else 1), prod_ite, prod_const_one, mul_one,
    prod_const]
  congr 1
  rw [← card_range (min n m)]
  congr 1
  ext k; simp

lemma mul_add_one_eq_gt_pow_min [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, Unary (a · i)) (n : ℕ) :
    fn163 (1003 * (n + w + 1)) fun x => 2 ^ min n (encode (a x)) := by
  have mul_add_one_eq_gt_indic_eq := mul_add_one_eq5 (ι := ι ⊕ Fin n) (o := fun x k => x (.inr k)) (fun i => (ha i).eq_gt_eq_gt2 Sum.inl)
    fun _ => Unary.aux45 _
  have free := elim_of_card_add (ι := ι ⊕ Fin n) (B := Fin n) (card_mul_eq_gt_prod fun k : Fin n =>
    one_eq_gt_indic (Unary.aux45 (.inl (.inr k))) (Unary.aux45 (.inr k)) (Unary.aux45 (.inr k)) fun m z _ => m = 0 → z = 0)
  refine (elim_of_card_add (mul_add_one_eq_gt_indic_eq.mul free)).mono (by simp; omega) fun x => ?_
  rw [← prod_fin_indic_one, ← sum_indic_eq_mul_eq2 (fun k : Fin n => (indic (k.1 < encode (a x)) : F))
    fun o => ∑ z : Fin n → F, ∏ k, (indic (o k = 0 → z k = 0) : GroupRing)]
  exact sum_congr rfl fun o _ => congrArg (· * _) (indic_eq_indic funext_iff.symm)

omit [Val] in
lemma encode_eq_gt_natAdd (z : Fin (T + w) → F) : encode (fun k => z (Fin.natAdd T k)) = encode z / 2 ^ T := by
  have e : encode z = encode (fun k => z (Fin.castAdd w k)) + 2 ^ T * encode fun k => z (Fin.natAdd T k) := by
    simp only [encode_eq_sum_mul_prj, Fin.sum_univ_add, mul_sum, Fin.val_castAdd, Fin.val_natAdd, pow_add]
    congr 1; exact sum_congr rfl fun i _ => by ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (encode_lt_pow_prj _), zero_add]

lemma eq_pow_min_sub [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, Unary (a · i))
    (hd : ∀ i, Unary (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ f : (ι → F) → GroupRing, fn163 (1100 * (n + T + w + 1)) f ∧
      ∀ x, encode (a x) ≤ off → f x = 2 ^ min n ((off - encode (a x) + encode (ad x)) / 2 ^ T) := by
  let B := Bool × Fin (T + w)
  have v : ∀ t, Unary fun x : ι ⊕ B → F => x (.inr t) := fun t => Unary.aux45 _
  have x2 := mul_add_one_eq_of_imp_fin (T + w) (ι := ι ⊕ B) (a := fun _ => invFunEncodeLemma_prj (T + w) off)
    (b := fun x => aux24 (T + w) (ad fun j => x (.inl j))) (c := fun x k => x (.inr (false, k)))
    (fun _ => Unary.const _) (unary_eq_gt_aux fun i => (hd i).eq_gt_eq_gt2 Sum.inl) (fun _ => v _) (Unary.const 0)
  have x3 := mul_add_one_eq_of_imp_fin (T + w) (ι := ι ⊕ B) (a := fun x k => x (.inr (true, k)))
    (b := fun x => aux24 (T + w) (a fun j => x (.inl j))) (c := fun x k => x (.inr (false, k)))
    (fun _ => v _) (unary_eq_gt_aux fun i => (ha i).eq_gt_eq_gt2 Sum.inl) (fun _ => v _) (Unary.const 0)
  have pow := mul_add_one_eq_gt_pow_min (ι := ι ⊕ B) (a := fun x k => x (.inr (true, Fin.natAdd T k))) (fun _ => v _) n
  refine ⟨_, aux523 (elim_of_card_add ((add_eq_gt_indic x2 x3).mul pow)) (by simp [B]; omega), fun x hx => ?_⟩
  have le24 : off + encode (ad x) < 2 ^ (T + w) := by
    have := encode_lt_pow_prj (ad x)
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos T)
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos w)
    rw [pow_add, hp, hq]; nlinarith [Nat.zero_le (p * q)]
  let b₀ : B → F := fun t => invFunEncodeLemma_prj (T + w) (cond t.1 (off - encode (a x) + encode (ad x)) (off + encode (ad x))) t.2
  have h0 : encode (fun k => b₀ (false, k)) = off + encode (ad x) := encode_invFun_eq_prj le24
  have h1 : encode (fun k => b₀ (true, k)) = off - encode (a x) + encode (ad x) :=
    encode_invFun_eq_prj (k := off - encode (a x) + encode (ad x)) (by omega)
  simp only [Sum.elim_inl, Sum.elim_inr, encode_aux_eq_encode (Nat.le_add_right T w), encode_aux_eq_encode (Nat.le_add_left w T),
    encode_invFun_eq_prj (show off < 2 ^ (T + w) by omega), ZMod.val_zero, add_zero]
  rw [← h1, ← encode_eq_gt_natAdd, ← sum_indic_eq_mul_eq2 b₀ fun b => (2 : GroupRing) ^ min n (encode fun k => b (true, Fin.natAdd T k))]
  refine sum_congr rfl fun b _ => congrArg (· * _) (indic_eq_indic ?_)
  change encode (fun k => b (false, k)) = off + encode (ad x) ∧
    encode (fun k => b (false, k)) = encode (fun k => b (true, k)) + encode (a x) ↔ _
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro ⟨_ | _, k⟩
    · exact congrFun (eq_invFun h.1) k
    · exact congrFun (eq_invFun (show encode (fun k => b (true, k)) = off - encode (a x) + encode (ad x) by omega)) k
  · rintro rfl
    omega

omit [Val] in
lemma sum_mem_range_add_div_eq {N : ℕ} (hN : 0 < N) (q : ℕ) : ∑ g ∈ range N, (q + g) / N = q := by
  induction q with
  | zero => exact sum_eq_zero fun g hg => by simpa using Or.inr (mem_range.1 hg)
  | succ q ih =>
    have h1 := sum_range_succ (fun g => (q + g) / N) N
    have h2 := sum_range_succ' (fun g => (q + g) / N) N
    simp only [Nat.add_div_right _ hN, add_zero, ih] at h1 h2
    have : ∀ g, q + 1 + g = q + (g + 1) := fun g => by omega
    simp only [this]; omega

omit [Val] in
lemma sum_add_add_div {q : ℕ} (hq : q ≤ n * 2 ^ T) : ∑ g : BoolCube T, min n ((q + encode g) / 2 ^ T) = q := by
  have h : ∀ g : BoolCube T, min n ((q + encode g) / 2 ^ T) = (q + encode g) / 2 ^ T := fun g => by
    refine min_eq_right (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).2 ?_))
    have := encode_lt_pow_prj g
    rw [Nat.succ_mul]; omega
  simp only [h]
  refine Eq.trans ?_ (sum_mem_range_add_div_eq (Nat.two_pow_pos T) q)
  rw [← Fin.sum_univ_eq_sum_range fun g => (q + g) / 2 ^ T]
  exact Fintype.sum_equiv (finFunctionFinEquiv (m := 2)) _ _ fun _ => rfl

lemma eq_pow_sub [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, Unary (a · i))
    (hd : ∀ i, Unary (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ Θ : (BoolCube T → ι → F) → GroupRing, field30 (1100 * (n + T + w + 1)) Θ ∧ ∀ x S, (∀ g, ad (x g) = g) →
      (∀ g, encode (a (x g)) = S) → S ≤ off → off ≤ S + n * 2 ^ T → Θ x = 2 ^ (off - S) := by
  obtain ⟨f, hf, e⟩ := eq_pow_min_sub ha hd n hoff
  refine ⟨_, fn186.loc hf, fun x S h1 h2 h3 h4 => ?_⟩
  rw [prod_congr rfl fun g _ => e (x g) (h2 g ▸ h3), prod_pow_eq_pow_sum]
  simp only [h1, h2]
  rw [sum_add_add_div (by omega)]

end
end CoreLib.Counting.NSImpImp3
