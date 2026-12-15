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
variable {ι : Type} {T s s' : ℕ}

lemma field_card_add_eq_gt_indic {B : Type} [Fintype B] {p : (BoolCube T → ι ⊕ B → F) → Prop} {q : (BoolCube T → ι → F) → Prop}
    (h : field30 s fun x => indic (p x)) (f : (BoolCube T → ι → F) → BoolCube T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : field30 (card B + s) fun x => indic (q x) :=
  field182 (eq_gt_elim_of_field_card h) le_rfl fun x => (Counting.NS181.sum_indic_eq_indic _ (e x)).symm

lemma field_add_eq_gt_indic_and {p q : (BoolCube T → ι → F) → Prop} (h : field30 s fun x => indic (p x)) (h' : field30 s' fun x => indic (q x)) :
    field30 (s + s') fun x => indic (p x ∧ q x) :=
  field182 (field_add_eq_gt h h') le_rfl fun _ => indic_and_eq_indic_mul_indic _ _

lemma field_card_mul_eq {J : Type} [Fintype J] {Θ : J → (BoolCube T → ι → F) → GroupRing} (h : ∀ j, field30 s (Θ j)) :
    field30 (card J * s) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, field30 (#S * s) fun x => ∏ j ∈ S, Θ j x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact field182 (fn186.loc (eq_gt_one2 (s := 0))) (by simp) fun _ => by simp
    | insert j S hj ih =>
      exact field182 (field_add_eq_gt (h j) ih) (by rw [card_insert_of_notMem hj]; linarith) fun _ => prod_insert hj
  exact key univ

lemma field_card_mul_eq_gt_indic {J : Type} [Fintype J] {p : J → (BoolCube T → ι → F) → Prop} (h : ∀ j, field30 s fun x => indic (p j x)) :
    field30 (card J * s) fun x => indic (∀ j, p j x) :=
  field182 (field_card_mul_eq h) le_rfl fun _ => indic_groupRing_eq_prod _

lemma eq_gt_indic_of_field_boolCube {p : (ι → F) → Prop} (h : fn163 s fun x => indic (p x)) :
    field30 s fun x : BoolCube T → ι → F => indic (∀ g, p (x g)) :=
  field182 (fn186.loc h) le_rfl fun _ => indic_groupRing_eq_prod _

lemma eq_gt_indic_eq {p : (BoolCube T × ι → F) → Prop} (h : fn163 s fun x => indic (p x)) :
    field30 s fun x : BoolCube T → ι → F => indic (∀ g, p fun q => x (g + q.1) q.2) :=
  field182 (field_eq_gt_prod h) le_rfl fun _ => indic_groupRing_eq_prod _

def sumMemPowerset (f : BoolCube T → ℕ) (S : Finset (Fin T)) (g : BoolCube T) : ℕ :=
  ∑ U ∈ S.powerset, f (g + ∑ i ∈ U, Pi.single i 1)

omit [Val] in
lemma sumMem_empty_eq (f : BoolCube T → ℕ) (g : BoolCube T) : sumMemPowerset f ∅ g = f g := by simp [sumMemPowerset]

omit [Val] in
lemma sumMem_insert_eq_sumMem_add_sumMem_add (f : BoolCube T → ℕ) {S : Finset (Fin T)} {i : Fin T} (hi : i ∉ S) (g : BoolCube T) :
    sumMemPowerset f (insert i S) g = sumMemPowerset f S g + sumMemPowerset f S (g + Pi.single i 1) := by
  rw [sumMemPowerset, sum_powerset_insert hi]
  refine congrArg _ (sum_congr rfl fun U hU => ?_)
  rw [sum_insert fun h => hi (mem_powerset.1 hU h), add_assoc]

omit [Val] in
lemma sumMem_univ_eq_sum (f : BoolCube T → ℕ) (g : BoolCube T) : sumMemPowerset f univ g = ∑ g', f g' := by
  have val : ∀ (U : Finset (Fin T)) (k : Fin T), (∑ i ∈ U, Pi.single i 1 : BoolCube T) k = if k ∈ U then 1 else 0 :=
    fun U k => by simp [Finset.sum_apply, Pi.single_apply]
  have inj : Function.Injective fun U : Finset (Fin T) => g + ∑ i ∈ U, Pi.single i 1 := fun U U' h => by
    ext k
    have := congrFun (add_left_cancel h) k
    rw [val, val] at this
    by_cases h1 : k ∈ U <;> by_cases h2 : k ∈ U' <;> simp_all
  rw [sumMemPowerset, powerset_univ]
  exact ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by simp⟩).sum_comp f

lemma eq_gt_indic_encode_of_nonempty_imp {w : ℕ} (S : Finset (Fin T)) : ∀ {ι : Type} [Nonempty ι] {a o : (ι → F) → Fin w → F},
    (∀ i, Unary (a · i)) → (∀ i, Unary (o · i)) → field30 (#S * (7 * w + 1) + w) fun x : BoolCube T → ι → F =>
      indic (∀ g, encode (o (x g)) = sumMemPowerset (fun g => encode (a (x g))) S g) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine field182 (eq_gt_indic_of_field_boolCube (card_eq_gt_indic_eq ho ha)) (by simp) fun x => indic_eq_indic ?_
    simp only [sumMem_empty_eq, injective_encode_eq_prj.eq_iff]
  | insert i S hi ih =>
    intro ι _ a o ha ho
    have add := mul_add_one_eq_of_imp_fin w (ι := BoolCube T × (ι ⊕ Fin w)) (a := fun x k => x (0, .inr k))
      (b := fun x k => x (Pi.single i 1, .inr k)) (c := fun x => o fun j => x (0, .inl j))
      (fun _ => Unary.aux45 _) (fun _ => Unary.aux45 _) (fun k => (ho k).eq_gt_eq_gt2 fun j => ((0 : BoolCube T), Sum.inl j)) (Unary.const 0)
    refine field182 (field_card_add_eq_gt_indic (field_add_eq_gt_indic_and (ih (a := fun x => a fun j => x (.inl j)) (o := fun x k => x (.inr k))
      (fun k => (ha k).eq_gt_eq_gt2 Sum.inl) fun _ => Unary.aux45 _) (eq_gt_indic_eq add))
      (fun x g => invFunEncodeLemma_prj w (sumMemPowerset (fun g => encode (a (x g))) S g)) fun x b => ?_) ?_ fun _ => rfl
    · simp only [Sum.elim_inl, Sum.elim_inr, add_zero, ZMod.val_zero, sumMem_insert_eq_sumMem_add_sumMem_add _ hi]
      refine ⟨fun h => ⟨funext fun g => eq_invFun (h.1 g), fun g => by rw [h.2, h.1, h.1]⟩, fun h => ?_⟩
      have hb : ∀ g, encode (b g) = sumMemPowerset (fun g => encode (a (x g))) S g := fun g => by
        have := encode_lt_pow_prj (o (x g))
        rw [h.1]; exact encode_invFun_eq_prj (by rw [h.2] at this; omega)
      exact ⟨hb, fun g => by rw [h.2, ← hb, ← hb]⟩
    · rw [card_insert_of_notMem hi, Fintype.card_fin]; linarith

lemma eq_gt_indic_encode_of_field_mul [Nonempty ι] {w : ℕ} {a o : (ι → F) → Fin w → F} (ha : ∀ i, Unary (a · i)) (ho : ∀ i, Unary (o · i)) :
    field30 (T * (7 * w + 1) + w) fun x : BoolCube T → ι → F => indic (∀ g, encode (o (x g)) = ∑ g', encode (a (x g'))) :=
  field182 (eq_gt_indic_encode_of_nonempty_imp univ ha ho) (by simp) fun x => by simp only [sumMem_univ_eq_sum]

variable {C : Type} [Fintype C] {r v w : ℕ}

omit [Val] in
lemma sum_div_le_sum (vr : C → Fin r) (n : C → ℕ) (j : Fin r) :
    ∑ k : {k // k ≤ j}, ∑ c : {c // vr c = k.1}, n c = ∑ c with vr c ≤ j, n c := by
  rw [← sum_fiberwise_of_maps_to (t := univ.filter (· ≤ j)) (g := vr) (by simp),
    sum_subtype (p := (· ≤ j)) _ (by simp)]
  refine sum_congr rfl fun k _ => (sum_subtype _ (fun c => ?_) _).symm
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ k.2, h⟩⟩

lemma mul_card_mul_add_one_add_mul [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, Unary (y · c i)) (ho : ∀ k i, Unary (o · k i)) : fn163 (1000 * (card C * (v + 1) + r * (w + 1))) fun x =>
      indic (∀ k, encode (o x k) = ∑ c : {c // vr c = k}, encode (y x c)) := by
  refine (fn163.sum_eq_gt_prod fun k => mul_card_mul_add_one_add_one (J := {c // vr c = k}) (fun c => hy c.1) (ho k)).mono (le_of_eq ?_)
    fun x => prod_indic_eq_indic _
  have : ∑ k, card {c // vr c = k} = card C := by
    rw [← Fintype.card_sigma]; exact Fintype.card_congr (Equiv.sigmaFiberEquiv vr)
  simp only [add_assoc, ← mul_sum, sum_add_distrib, ← sum_mul, this]
  simp [mul_add]

lemma mul_card_mul_add [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, Unary (y · c i)) (ho : ∀ k i, Unary (o · k i)) :
    fn163 (1000 * (card C * (v + 1) + r * (r + 3) * (w + 1))) fun x =>
      indic (∀ j, encode (o x j) = ∑ c with vr c ≤ j, encode (y x c)) := by
  have tree := fun j : Fin r => aux523 (s' := 1000 * (r * (w + 1) + w + 1))
    (mul_card_mul_add_one_add_one (ι := ι ⊕ Fin r × Fin w) (J := {k // k ≤ j}) (a := fun x k i => x (.inr (k.1, i)))
      (fun _ _ => Unary.aux45 _) fun i => (ho j i).eq_gt_eq_gt2 Sum.inl) (by
        gcongr; exact (Fintype.card_subtype_le _).trans (by simp))
  refine aux523 (card_add_eq_gt (add_eq_gt_indic (mul_card_mul_add_one_add_mul vr (ι := ι ⊕ Fin r × Fin w) (o := fun x k i => x (.inr (k, i)))
    (fun c i => (hy c i).eq_gt_eq_gt2 Sum.inl) fun _ _ => Unary.aux45 _) (card_mul_eq_gt tree))
    (fun x p => invFunEncodeLemma_prj w (∑ c : {c // vr c = p.1}, encode (y x c)) p.2) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← sum_div_le_sum]
    refine ⟨fun h => ⟨funext fun p => congrFun (eq_invFun (h.1 p.1)) p.2, fun j => by simp only [h.2, h.1]⟩,
      fun h => ?_⟩
    have hb : ∀ k, encode (fun i => b (k, i)) = ∑ c : {c // vr c = k}, encode (y x c) := fun k => by
      rw [h.1]
      refine encode_invFun_eq_prj (k := ∑ c : {c // vr c = k}, encode (y x c)) (lt_of_le_of_lt ?_ (encode_lt_pow_prj (o x k)))
      rw [h.2]
      exact single_le_sum (f := fun k' : {k' // k' ≤ k} => ∑ c : {c // vr c = k'.1}, encode (y x c))
        (fun _ _ => Nat.zero_le _) (mem_univ ⟨k, le_rfl⟩)
    exact ⟨hb, fun j => by simp only [h.2, hb]⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w)]

lemma eq_gt_indic_encode_eq_sum_le [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, Unary (y · c i)) (ho : ∀ k i, Unary (o · k i)) :
    field30 (1000 * (card C * (v + 1) + r * (T + r + 4) * (w + 1))) fun x : BoolCube T → ι → F =>
      indic (∀ j g, encode (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, encode (y (x g') c)) := by
  refine field182 (field_card_add_eq_gt_indic (field_add_eq_gt_indic_and
    (eq_gt_indic_of_field_boolCube (mul_card_mul_add vr (ι := ι ⊕ Fin r × Fin w) (o := fun x k i => x (.inr (k, i)))
      (fun c i => (hy c i).eq_gt_eq_gt2 Sum.inl) fun _ _ => Unary.aux45 _))
    (field_card_mul_eq_gt_indic fun j : Fin r => eq_gt_indic_encode_of_field_mul (ι := ι ⊕ Fin r × Fin w) (a := fun x i => x (.inr (j, i)))
      (fun _ => Unary.aux45 _) fun i => (ho j i).eq_gt_eq_gt2 Sum.inl))
    (fun x g p => invFunEncodeLemma_prj w (∑ c with vr c ≤ p.1, encode (y (x g) c)) p.2) fun x b => ?_) ?_ fun _ => rfl
  · simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨fun h => ⟨funext₂ fun g p => congrFun (eq_invFun (h.1 g p.1)) p.2, fun j g => by simp only [h.2, h.1]⟩,
      fun h => ?_⟩
    have hb : ∀ g j, encode (fun i => b g (j, i)) = ∑ c with vr c ≤ j, encode (y (x g) c) := fun g j => by
      rw [h.1]
      refine encode_invFun_eq_prj (k := ∑ c with vr c ≤ j, encode (y (x g) c)) (lt_of_le_of_lt ?_ (encode_lt_pow_prj (o (x g) j)))
      rw [h.2]
      exact single_le_sum (f := fun g' => ∑ c with vr c ≤ j, encode (y (x g') c)) (fun _ _ => Nat.zero_le _)
        (mem_univ g)
    exact ⟨hb, fun j g => by simp only [h.2, hb]⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * T), Nat.zero_le (r * T * w)]

end
end CoreLib.Counting.NSImpImp3
