module

public import Arithmetic.CoreLib.Counting.LatticeSystemEqGtPredMulCardMul

@[expose] public section

namespace CoreLib.Counting.NSLatticeSystem
open Finset NSExistsFinsetLe Classical
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
noncomputable section
attribute [local instance] Val.fn283

variable {ι X J : Type} [Fintype X] [Fintype J]

def aux9 (f : X → ℕ) (x : X) : ℕ := #{y | f y < f x}

lemma aux_le_card (f : X → ℕ) (x : X) : aux9 f x ≤ card X := card_le_univ _

lemma aux_eq15 {f : X → ℕ} {m : ℕ} (q : X ≃ Fin m) (h : StrictMono fun i => f (q.symm i)) (x : X) : aux9 f x = q x := by
  rw [aux9, ← Fin.card_Iio, ← card_map q.toEmbedding]
  refine congrArg _ (Finset.ext fun i => ?_)
  simp only [mem_map_equiv, mem_filter, mem_univ, true_and, mem_Iio, ← h.lt_iff_lt, Equiv.symm_apply_apply]

lemma strictMono_eq_gt_symm {f : X → ℕ} (hf : f.Injective) {m : ℕ} (hm : card X = m) :
    ∃ q : X ≃ Fin m, StrictMono fun i => f (q.symm i) := by
  let e := (Fintype.equivFinOfCardEq hm).symm
  exact ⟨((Tuple.sort (f ∘ e)).trans e).symm, (Tuple.monotone_sort (f ∘ e)).strictMono_of_injective
    ((hf.comp e.injective).comp (Equiv.injective _))⟩

lemma mul_add_lt_mul_add_iff_lt {a b e e' W : ℕ} (h : e < W) (h' : e' < W) : a * W + e < b * W + e' ↔ a < b ∨ a = b ∧ e < e' := by
  rcases lt_trichotomy a b with l | l | l
  · have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega
  · simp [l]
  · have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega

omit [Fintype X] in
lemma injective_eq_gt_mul {k e : X → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ x, e x < W) :
    Function.Injective fun x => k x * W + e x := fun x y h => by
  have a := mul_add_lt_mul_add_iff_lt (a := k x) (b := k y) (hW x) (hW y)
  have b := mul_add_lt_mul_add_iff_lt (a := k y) (b := k x) (hW y) (hW x)
  exact he (by simp only at h; omega)

lemma defStruct_mul_card_mul {h w : ℕ} (hX : card X < 2 ^ w) {e : X → ℕ} (he : e.Injective) (hw : ∀ z, e z < 2 ^ w)
    {k : (ι → F) → X → Fin h → F} {p : (ι → F) → X → Fin w → F} (hk : ∀ z i, Unary (k · z i))
    (hp : ∀ z i, Unary (p · z i)) : DefStructImp (3000 * card X * (h + 2 * w + 1) * (w + 2) ^ 2) fun x =>
      indic (∀ z, encode (p x z) = aux9 (fun z => encode (k x z) * 2 ^ w + e z) z) := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact aux524 eq_gt_one2 fun x => by simp
  obtain ⟨n, hn⟩ : ∃ n, card X = n + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  choose q hq using fun x => strictMono_eq_gt_symm (injective_eq_gt_mul (k := fun z => encode (k x z)) he hw) hn
  have v : ∀ t, Unary fun x : ι ⊕ Fin (n + 1) × (Fin h ⊕ Fin w) → F => x (.inr t) := fun t => Unary.aux45 _
  have field7 : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have : Nonempty (ι ⊕ Fin (n + 1) × (Fin h ⊕ Fin w)) := ⟨.inr (0, .inr ⟨0, field7⟩)⟩
  let val : (ι → F) → X → Fin h ⊕ Fin w → F := fun x z => Sum.elim (k x z) (invFunEncodeLemma_prj w (e z))
  refine aux523 (card_add_eq_gt (add_eq_gt_indic (add_eq_gt_indic
    (card_mul_eq_gt fun z => Counting.NS181.mul_add_one_eq4 w (fun i => (hp z i).eq_gt_eq_gt2 Sum.inl) (fun i => .const (invFunEncodeLemma_prj w (n + 1) i)) (.const 0)
      (.const 1))
    (card_mul_eq_gt fun i : Fin n => fn163.mul_add_eq_gt_indic_encode_mul (fun b => v (i.castSucc, .inl b)) (fun b => v (i.succ, .inl b))
      (fun b => v (i.castSucc, .inr b)) fun b => v (i.succ, .inr b)))
    (fintypeTag2 _ (X ⊕ Fin (n + 1)) (Fin w) (Fin h ⊕ Fin w) (w + 1)
      (fun x => Sum.elim (p fun i => x (.inl i)) fun i => invFunEncodeLemma_prj w i)
      (fun x => Sum.elim (val fun i => x (.inl i)) fun i t => x (.inr (i, t)))
      (by simp [pow_succ]; omega) ?_ ?_))
    (fun x t => val x ((q x).symm t.1) t.2) fun x A => ?_) ?_
  · rintro (z | i) t
    exacts [(hp z t).eq_gt_eq_gt2 Sum.inl, .const _]
  · rintro (z | i) t
    · rcases t with t | t
      exacts [(hk z t).eq_gt_eq_gt2 Sum.inl, .const _]
    · exact v _
  swap
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hn]
    have a : (n + 1) * (h + 2 * w + 1) * 1 ≤ (n + 1) * (h + 2 * w + 1) * (w + 2) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    nlinarith [Nat.zero_le (n * h), Nat.zero_le (n * w)]
  have h6 : ∀ i : Fin (n + 1), encode (invFunEncodeLemma_prj w i) = i := fun i => encode_invFun_eq_prj (by omega)
  have h8 : ∀ q' : X ≃ Fin (n + 1), (StrictMono fun i => encode (k x (q'.symm i)) * 2 ^ w + e (q'.symm i)) →
      ∀ z, aux9 (fun z => encode (k x z) * 2 ^ w + e z) z = q' z := fun q' a z => aux_eq15 q' a z
  have h9 : ∀ z z', val x z = val x z' → z = z' := fun z z' a => he (by
    rw [← encode_invFun_eq_prj (hw z), ← encode_invFun_eq_prj (hw z'), (Sum.elim_eq_iff.1 a).2])
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, true_iff, Sum.forall,
    encode_invFun_eq_prj (show n + 1 < 2 ^ w by omega)]
  refine ⟨fun ⟨⟨h1, h2⟩, h3, _⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have hA : ∀ z, val x z = fun t => A (⟨_, h1 z⟩, t) := fun z => (h3 z).2 _ (eq_invFun rfl)
    let q' : X ≃ Fin (n + 1) := .ofBijective (fun z => ⟨_, h1 z⟩) ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun z z' a => h9 z z' (by rw [hA, hA, show (⟨_, h1 z⟩ : Fin _) = _ from a]), by simp [hn]⟩)
    have hA' : ∀ i t, A (i, t) = val x (q'.symm i) t := fun i t => by
      rw [hA]; exact congrArg (fun i => A (i, t)) (q'.apply_symm_apply i).symm
    have mono : StrictMono fun i => encode (k x (q'.symm i)) * 2 ^ w + e (q'.symm i) :=
      Fin.strictMono_iff_lt_succ.2 fun i => by
        simpa only [hA', val, Sum.elim_inl, Sum.elim_inr, encode_invFun_eq_prj (hw _)] using h2 i
    have qq : q' = q x := Equiv.ext fun z => Fin.ext ((h8 q' mono z).symm.trans (h8 _ (hq x) z))
    exact ⟨funext fun t => qq ▸ hA' _ _, fun z => (h8 _ mono z).symm⟩
  · subst h1
    simp only [h8 _ (hq x)] at h2
    have hp' : ∀ z, p x z = invFunEncodeLemma_prj w (q x z) := fun z => eq_invFun (h2 z)
    have inj : ∀ i j : Fin (n + 1), invFunEncodeLemma_prj w i = invFunEncodeLemma_prj w j → i = j := fun i j a => Fin.ext (by rw [← h6, a, h6])
    refine ⟨⟨fun z => h2 z ▸ (q x z).2, fun i => ?_⟩, fun z => ⟨fun z' a => ?_, fun i a => ?_⟩,
      fun i => ⟨fun z a => ?_, fun j a => by rw [inj i j a]⟩⟩
    · simpa only [val, Sum.elim_inl, Sum.elim_inr, encode_invFun_eq_prj (hw _)] using hq x i.castSucc_lt_succ
    · rw [(q x).injective (inj _ _ ((hp' z).symm.trans (a.trans (hp' z'))))]
    · rw [← inj _ _ ((hp' z).symm.trans a)]; simp only [Equiv.symm_apply_apply]
    · rw [inj _ _ (a.trans (hp' z))]; simp only [Equiv.symm_apply_apply]

lemma eq_of_exists_bool (k : J → ℕ) {e : J × Bool → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ z, e z < W)
    (hb : ∀ i j, e (i, false) < e (j, true)) : ∃ σ : J × Bool → J × Bool,
    (∀ x y, aux9 (fun z => k z.1 * W + e z) x / 2 = aux9 (fun z => k z.1 * W + e z) y / 2 ∧
      aux9 (fun z => k z.1 * W + e z) x % 2 ≠ aux9 (fun z => k z.1 * W + e z) y % 2 ↔ y = σ x) ∧
    (∀ x, k (σ x).1 = k x.1) ∧
    ∀ i j, k i = k j → (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j := by
  obtain ⟨q, hq⟩ := strictMono_eq_gt_symm (injective_eq_gt_mul (k := fun z => k z.1) he hW) (m := card J * 2) (by simp)
  have lt : ∀ x y, (q x : ℕ) < q y ↔ k x.1 < k y.1 ∨ k x.1 = k y.1 ∧ e x < e y := fun x y => by
    rw [← mul_add_lt_mul_add_iff_lt (hW x) (hW y), ← Fin.lt_def, ← hq.lt_iff_lt, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have even : ∀ x y, (q y : ℕ) = q x + 1 → (q x : ℕ) % 2 = 0 → k y.1 = k x.1 := fun x y a b => by
    by_contra c
    have : aux9 (fun z => k z.1 * W + e z) y = #(({j | k j ≤ k x.1} : Finset J) ×ˢ (univ : Finset Bool)) :=
      congrArg _ (Finset.ext fun z => by
        have := lt x y; have := lt z y; have := lt x z
        simp only [mem_filter, mem_univ, true_and, mem_product, and_true, mul_add_lt_mul_add_iff_lt (hW z) (hW y)]
        omega)
    rw [aux_eq15 q hq, card_product, card_univ, Fintype.card_bool] at this
    omega
  let σ : J × Bool → J × Bool := fun x => q.symm ⟨if (q x : ℕ) % 2 = 0 then q x + 1 else q x - 1, by
    have := (q x).2; split_ifs <;> omega⟩
  have hσ : ∀ x, (q (σ x) : ℕ) = if (q x : ℕ) % 2 = 0 then (q x : ℕ) + 1 else q x - 1 := fun x => by simp [σ]
  have key : ∀ x, k (σ x).1 = k x.1 := fun x => by
    have := hσ x
    split_ifs at this with c
    exacts [even _ _ this c, (even _ _ (by omega) (by omega)).symm]
  refine ⟨σ, fun x y => ?_, key, fun i j a b c => ?_⟩
  · have := hσ x
    rw [aux_eq15 q hq, aux_eq15 q hq, ← q.injective.eq_iff, Fin.ext_iff]
    split_ifs at this <;> omega
  · have up : ∀ i j, k i = k j → (σ (j, false)).2 = true → (q (i, false) : ℕ) < q (σ (j, false)) := fun i j a b => by
      refine (lt _ _).2 (.inr ⟨a.trans (key (j, false)).symm, ?_⟩)
      rw [show σ (j, false) = ((σ (j, false)).1, true) from Prod.ext rfl b]
      exact hb _ _
    have := up i j a c; have := up j i a.symm b; have := up i i rfl b; have := up j j rfl c
    have h1 := hσ (i, false); have h2 := hσ (j, false)
    refine congrArg Prod.fst (q.injective (Fin.ext ?_) : (i, false) = (j, false))
    split_ifs at h1 h2 <;> omega

end
end CoreLib.Counting.NSLatticeSystem
