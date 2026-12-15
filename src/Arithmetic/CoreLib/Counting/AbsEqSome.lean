module

public import Arithmetic.CoreLib.Counting.CutOutInWeight

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open Fintype (card)
noncomputable section

section
variable {S A B J C C' : Type} [Fintype S] [Fintype A] [Fintype B] [Fintype J]

def SumIndicEq (c : S → C) (v : S → GroupRing) (n : A → C) (v' : A → GroupRing) : Prop :=
  ∀ k, ∑ s, indic (c s = k) * v s = ∑ a, indic (n a = k) * v' a

namespace SumIndicEq
variable {c : S → C} {v : S → GroupRing} {n : A → C} {v' : A → GroupRing}

private lemma sum_eq2 (G : C → GroupRing) {T : Finset C} (hT : ∀ s, c s ∈ T) :
    ∑ s, G (c s) * v s = ∑ k ∈ T, G k * ∑ s, indic (c s = k) * v s := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single_of_mem (c s) (hT s) fun k _ hk => by rw [indic_eq_zero hk.symm, zero_mul, mul_zero], indic_eq_one rfl,
    one_mul]

lemma fn73 (h : SumIndicEq c v n v') (G : C → GroupRing) : ∑ s, G (c s) * v s = ∑ a, G (n a) * v' a := by
  rw [sum_eq2 G (T := univ.image c ∪ univ.image n) (by simp),
    sum_eq2 G (T := univ.image c ∪ univ.image n) (by simp)]
  exact sum_congr rfl fun k _ => by rw [h k]

lemma piProd {S : J → Type} [∀ j, Fintype (S j)] {c : ∀ j, S j → C} {v : ∀ j, S j → GroupRing} {n : J → A → C}
    {v' : J → A → GroupRing} (h : ∀ j, SumIndicEq (c j) (v j) (n j) (v' j)) :
    SumIndicEq (fun (s : ∀ j, S j) j => c j (s j)) (fun s => ∏ j, v j (s j)) (fun (a : J → A) j => n j (a j))
      fun a => ∏ j, v' j (a j) := by
  intro k
  simp only [funext_iff, ← prod_indic_eq_indic, ← prod_mul_distrib]
  rw [sum_prod_eq_prod fun j s => indic (c j s = k j) * v j s, sum_prod_eq_prod fun j a => indic (n j a = k j) * v' j a]
  exact prod_congr rfl fun j _ => h j (k j)
end SumIndicEq
end

def absEqSome {U : Type} [Fintype U] (st : U → Tri) (c : Bool) : ℕ := #{v | st v = some c}

def ExistsFintypeImp3 (D i : ℕ) (p : AbbrevTriEq) (U : Type) [Fintype U] (m : ℕ) {A : Type} [Fintype A] (w : GroupRing) (w' : A → GroupRing)
    (n : A → Bool → ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (L : Y → GroupRing) (I : Y → U → Prop) (g : Y → U → Tri → GroupRing),
    (∀ y, SupportedBetween 0 i (L y)) ∧ ∑ y, nrm D (L y) ≤ 2 ^ m ∧ (∀ y v, Struct6 D i p (I y v) (g y v)) ∧
    w = ∑ y, L y * ∏ v, indic (I y v) ∧
    ∀ G : (Bool → ℕ) → GroupRing, ∑ y, L y * ∑ st : U → Tri, G (absEqSome st) * ∏ v, g y v (st v) = ∑ a, G (n a) * w' a

section
variable {U U' J Y : Type} [Fintype U] [Fintype U'] [Fintype J] [Fintype Y]
lemma absEq_eq_gt_eq (e : U' ≃ U) (st : U → Tri) : absEqSome (fun v => st (e v)) = absEqSome st := by
  funext c
  simp only [absEqSome, card_filter]
  exact e.sum_comp fun v => if st v = some c then 1 else 0
lemma absEq_elim_eq_gt (st : U → Tri) : absEqSome (Sum.elim st fun _ : U' => none) = absEqSome st := by
  funext c
  simp only [absEqSome, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false,
    sum_const_zero, add_zero]
  rfl
lemma absEq_eq_sum_absEq (st : J × U → Tri) : absEqSome st = ∑ j, absEqSome fun v => st (j, v) := by
  funext c
  simp only [absEqSome, card_filter, Fintype.sum_prod_type, Finset.sum_apply]

lemma tri_absEq_mul_prod (L : Y → GroupRing) (g : Y → U → Tri → GroupRing) (G : (Bool → ℕ) → GroupRing) :
    ∑ y, L y * ∑ st : U → Tri, G (absEqSome st) * ∏ v, g y v (st v) =
      ∑ t : Y × (U → Tri), G (absEqSome t.2) * (L t.1 * ∏ v, g t.1 v (t.2 v)) := by
  simp only [Fintype.sum_prod_type, mul_sum, mul_left_comm]
end

namespace ExistsFintypeImp3
variable {D i u m m' : ℕ} {p : AbbrevTriEq} {U U' A B J : Type} [Fintype U] [Fintype U'] [Fintype A] [Fintype B]
  [Fintype J] {w : GroupRing} {w' : A → GroupRing} {n : A → Bool → ℕ}

lemma rename (h : ExistsFintypeImp3 D i p U m w w' n) (e : U' ≃ U) : ExistsFintypeImp3 D i p U' m w w' n := by
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hw, hG⟩ := h
  refine ⟨Y, iY, L, fun y v => I y (e v), fun y v => g y (e v), hL, hn, fun y v => hg y (e v), ?_, fun G => ?_⟩
  · rw [hw]
    exact sum_congr rfl fun y _ => by rw [e.prod_comp fun v => indic (I y v)]
  · rw [← hG]
    refine sum_congr rfl fun y _ => congrArg _ (Fintype.sum_equiv (e.arrowCongr (.refl _)) _ _ fun st => ?_)
    rw [← absEq_eq_gt_eq e, ← e.prod_comp]
    simp

lemma aux24 (h : ExistsFintypeImp3 D i p U m w w' n) (U' : Type) [Fintype U'] : ExistsFintypeImp3 D i p (U ⊕ U') m w w' n := by
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hw, hG⟩ := h
  refine ⟨Y, iY, L, fun y => Sum.elim (I y) fun _ => True, fun y => Sum.elim (g y) fun _ s => indic (s = none), hL, hn,
    ?_, ?_, fun G => ?_⟩
  · rintro y (v | v)
    exacts [hg y v, Struct6.aux32 p]
  · simpa [Fintype.prod_sum_type] using hw
  · rw [← hG]
    refine sum_congr rfl fun y _ => congrArg _ ?_
    rw [sum_eq_eq]
    refine sum_congr rfl fun st _ => ?_
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_indic_eq_indic, ← funext_iff, ← mul_assoc,
      mul_comm _ (indic _)]
    simp only [mul_assoc]
    rw [sum_indic_eq_mul_eq2 (fun _ => none) fun st' : U' → Tri => G (absEqSome (Sum.elim st st')) * ∏ v, g y v (st v),
      absEq_elim_eq_gt]

lemma fin (h : ExistsFintypeImp3 D i p U m w w' n) (hu : card U ≤ u) : ExistsFintypeImp3 D i p (Fin u) m w w' n :=
  (h.aux24 (Fin (u - card U))).rename (Fintype.equivOfCardEq (by simp; omega))

lemma aux5 {w : J → GroupRing} {w' : J → A → GroupRing} {n : J → A → Bool → ℕ} (h : ∀ j, ExistsFintypeImp3 D i p U m (w j) (w' j) (n j)) :
    ExistsFintypeImp3 D i p (J × U) (card J * m) (∏ j, w j) (fun a : J → A => ∏ j, w' j (a j)) fun a => ∑ j, n j (a j) := by
  choose Y iY L I g hL hn hg hw hG using h
  refine ⟨∀ j, Y j, inferInstance, fun y => ∏ j, L j (y j), fun y v => I v.1 (y v.1) v.2,
    fun y v => g v.1 (y v.1) v.2, fun y => SupportedBetween.aux5 fun j _ => hL j _, ?_, fun y v => hg _ _ _, ?_, fun G => ?_⟩
  · calc _ ≤ ∑ y : ∀ j, Y j, ∏ j, nrm D (L j (y j)) := sum_le_sum fun y _ => nrm_prod_mem_le _ _
      _ = ∏ j, ∑ y, nrm D (L j y) := sum_prod_eq_prod fun j y => nrm D (L j y)
      _ ≤ ∏ _j : J, (2 : ℝ) ^ m := prod_le_prod₀ (fun j _ => sum_nonneg fun y _ => zero_le_nrm _ _) fun j _ => hn j
      _ = _ := by rw [prod_const, card_univ, ← pow_mul, mul_comm]
  · simp only [hw, ← sum_prod_eq_prod, prod_mul_distrib, Fintype.prod_prod_type]
  · have h6 j : SumIndicEq (fun t : Y j × (U → Tri) => absEqSome t.2) (fun t => L j t.1 * ∏ v, g j t.1 v (t.2 v))
        (n j) (w' j) :=
      fun k => (tri_absEq_mul_prod (L j) (g j) fun c => indic (c = k)).symm.trans (hG j fun c => indic (c = k))
    rw [← (SumIndicEq.piProd h6).fn73 fun k => G (∑ j, k j), tri_absEq_mul_prod]
    refine Fintype.sum_equiv ⟨fun t j => (t.1 j, fun v => t.2 (j, v)),
      fun t => (fun j => (t j).1, fun v => (t v.1).2 v.2), fun _ => rfl, fun _ => rfl⟩ _ _ fun t => ?_
    simp only [Equiv.coe_fn_mk, absEq_eq_sum_absEq t.2, Fintype.prod_prod_type, prod_mul_distrib]

lemma mul_one_mul {w : B → GroupRing} {w' : B → A → GroupRing} {n : B → A → Bool → ℕ} (h : ∀ b, ExistsFintypeImp3 D i p U m (w b) (w' b) (n b))
    (M : B → GroupRing) (he : ∀ b, SupportedBetween 0 i (M b)) (hM : ∑ b, nrm D (M b) ≤ 2 ^ m') :
    ExistsFintypeImp3 D i p U (m' + m) (∑ b, M b * w b) (fun a : B × A => M a.1 * w' a.1 a.2) fun a => n a.1 a.2 := by
  choose Y iY L I g hL hn hg hw hG using h
  refine ⟨Σ b, Y b, inferInstance, fun y => M y.1 * L y.1 y.2, fun y => I y.1 y.2, fun y => g y.1 y.2,
    fun y => (he _).mul (hL _ _), ?_, fun y v => hg _ _ _, ?_, fun G => ?_⟩
  · calc _ ≤ ∑ y : Σ b, Y b, nrm D (M y.1) * nrm D (L y.1 y.2) := sum_le_sum fun y _ => nrm_mul_le_nrm
      _ = ∑ b, nrm D (M b) * ∑ y, nrm D (L b y) := by simp only [Fintype.sum_sigma, mul_sum]
      _ ≤ ∑ b, nrm D (M b) * 2 ^ m := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hn b) (zero_le_nrm _ _)
      _ ≤ _ := by
          rw [← sum_mul, pow_add]
          exact mul_le_mul_of_nonneg_right hM (by positivity)
  · simp only [hw, Fintype.sum_sigma, mul_sum, mul_assoc]
  · simp only [Fintype.sum_sigma, Fintype.sum_prod_type, mul_assoc, mul_left_comm _ (M _), ← mul_sum, hG]
end ExistsFintypeImp3

end
end CoreLib.Counting
