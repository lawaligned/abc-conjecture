module

public import Arithmetic.CoreLib.Counting.StructCardAddOne
public import Arithmetic.CoreLib.Counting.CutOutInWeightBoolEqGt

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

section
variable {I I' T T' U : Type} (reflProdCongrDef : I ≃ I') (eT : T ↪ T')
def prodMapReflBool : I × ((Bool ⊕ T) ⊕ U) ↪ I' × ((Bool ⊕ T') ⊕ U) :=
  reflProdCongrDef.toEmbedding.prodMap (((Function.Embedding.refl Bool).sumMap eT).sumMap (.refl U))
def extendProdMapReflProd (y : I × ((Bool ⊕ T) ⊕ U) → F) : I' × ((Bool ⊕ T') ⊕ U) → F := Function.extend (prodMapReflBool reflProdCongrDef eT) y 0
lemma extendProd_reflProd_prodMap_reflProd (y : I × ((Bool ⊕ T) ⊕ U) → F) (p) : extendProdMapReflProd reflProdCongrDef eT y (prodMapReflBool reflProdCongrDef eT p) = y p :=
  (prodMapReflBool reflProdCongrDef eT).injective.extend_apply ..
lemma extendProd_reflProd_inl_eq_inl (y : I × ((Bool ⊕ T) ⊕ U) → F) (i b) : extendProdMapReflProd reflProdCongrDef eT y (reflProdCongrDef i, .inl (.inl b)) = y (i, .inl (.inl b)) :=
  extendProd_reflProd_prodMap_reflProd reflProdCongrDef eT y (i, .inl (.inl b))
lemma extendProd_reflProd_inr_eq (y : I × ((Bool ⊕ T) ⊕ U) → F) (i u) : extendProdMapReflProd reflProdCongrDef eT y (reflProdCongrDef i, .inr u) = y (i, .inr u) :=
  extendProd_reflProd_prodMap_reflProd reflProdCongrDef eT y (i, .inr u)
lemma extendProd_reflProd_inl_inr (y : I × ((Bool ⊕ T) ⊕ U) → F) (i t) :
    extendProdMapReflProd reflProdCongrDef eT y (reflProdCongrDef i, .inl (.inr t)) = Function.extend eT (fun t => y (i, .inl (.inr t))) 0 t := by
  by_cases q : ∃ s, eT s = t
  · obtain ⟨s, rfl⟩ := q
    exact (extendProd_reflProd_prodMap_reflProd reflProdCongrDef eT y (i, .inl (.inr s))).trans
      (eT.injective.extend_apply (fun t => y (i, .inl (.inr t))) 0 s).symm
  · rw [Function.extend_apply' _ _ _ q, extendProdMapReflProd, Function.extend_apply']; · rfl
    rintro ⟨⟨_, (_ | s) | _⟩, h⟩ <;> simp [prodMapReflBool] at h
    exact q ⟨s, h.2⟩
lemma eqGt_eq_eqGt14 (y : I × ((Bool ⊕ T) ⊕ U) → F) : eqGt12 (extendProdMapReflProd reflProdCongrDef eT y) = eqGt12 y := by
  rw [eq218, eq218]
  simp only [ImpExistsAnd, reflProdCongrDef.surjective.forall, reflProdCongrDef.surjective.exists, extendProd_reflProd_inl_eq_inl, extendProd_reflProd_inr_eq, extendProd_reflProd_inl_inr, funext_iff, extend_zero_eq_extend,
    reflProdCongrDef.injective.eq_iff]
lemma eq_extendProd_reflProd_eq {y : I' × ((Bool ⊕ T') ⊕ U) → F} (h : ∀ p, (¬ ∃ a, prodMapReflBool reflProdCongrDef eT a = p) → y p = 0) :
    y = extendProdMapReflProd reflProdCongrDef eT fun p => y (prodMapReflBool reflProdCongrDef eT p) := funext fun p => by
  by_cases q : ∃ a, prodMapReflBool reflProdCongrDef eT a = p
  · obtain ⟨a, rfl⟩ := q; rw [extendProd_reflProd_prodMap_reflProd]
  · rw [h p q, extendProdMapReflProd, Function.extend_apply' _ _ _ q]; rfl
end

variable {J finAbbrevEq R L S T : Type} [Fintype J] [Fintype finAbbrevEq] [Fintype R] [Fintype L] [Fintype S] [Fintype T]
  {k t n w s D i : ℕ} {p : AbbrevTriEq} {γ : ℝ}

structure Struct67 (finAbbrevEq R S T : Type) (k t n w : ℕ) where
  e₁ : Bool × Fin k ↪ Fin (t + 1)
  e₂ : Fin 3 × Fin k ↪ Fin w
  e₃ : Bool ⊕ R ↪ Fin w
  e₄ : finAbbrevEq ↪ Fin t
  e₅ : Fin n ↪ Fin t
  e₆ : fn290 (Bool ⊕ R) ≃ (Bool × Bool) ⊕ S
  e₇ : optionBoolOption (Bool ⊕ R) (t + 1) ↪ T
  flag : ∀ s b, e₆ (.inr (s, some (.inl b))) = .inl (s, b)

variable (E : Struct67 finAbbrevEq R S T k t n w) (g : ℕ → Equiv.Perm J) (M : ℕ)
  (A : Bool → (finBool (Bool ⊕ R) w ⊕ Bool × L → F) → GroupRing)

def Struct67.reflProdCongrDef (J : Type) : J × fn290 (Bool ⊕ R) ≃ J × ((Bool × Bool) ⊕ S) := (Equiv.refl J).prodCongr E.e₆
def Struct67.one6 (c : J × (Bool ⊕ finAbbrevEq) → F) (z : J × L → F) (y : (J × fn290 (Bool ⊕ R)) × boolOptionBoolFin (Bool ⊕ R) (t + 1) w → F) : GroupRing :=
  eq44 E.e₁ E.e₂ E.e₃ A (fn145 g M E.e₄ E.e₅ c (invFunPredVariable g M c n)) (fun p => mul10 g M c (fun y => z (y, p.2.2)) p.2.1 p.1) y
def Struct67.fn205 (z : (J × (Bool ⊕ finAbbrevEq) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) : GroupRing :=
  indic (∀ p, (¬ ∃ a, prodMapReflBool (E.reflProdCongrDef J) E.e₇ a = p) → z (.inr p) = 0) *
    E.one6 g M A (fun p => z (.inl (.inl p))) (fun p => z (.inl (.inr p))) fun p => z (.inr (prodMapReflBool (E.reflProdCongrDef J) E.e₇ p))

variable {A}
lemma card_mul_card_bool (hA : ∀ b, fn163 s (A b)) (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) :
    fn163 (card J * (card (((Bool × Bool) ⊕ S) × ((Bool ⊕ T) ⊕ Fin w)) + 50 * 2 ^ addOneMulPowAdd M * (n + card (fn286 (t + 1) L) + 1) +
      1000 * (s + card (fn290 (Bool ⊕ R) × boolOptionBoolFin (Bool ⊕ R) (t + 1) w) + card (boolFinBool (Bool ⊕ R) k w L) + 1)))
      (E.fn205 g M A) := by
  rcases isEmpty_or_nonempty J with tendstoAtTop | tendstoAtTop
  · exact aux524 eq_gt_one2 fun z => by simp [Struct67.fn205, Struct67.one6, eq44]
  let ι := (J × (Bool ⊕ finAbbrevEq) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w)
  have nodes := card_mul_eq_gt_prod fun j : J => eq_gt_eq_gt11 (κ := ι ⊕ J × fn286 (t + 1) L)
    (mul_card_card E.e₁ E.e₂ E.e₃ A hA ((Fintype.equivFin J j).2.trans_le hk))
    (Sum.elim (fun i => .inr (j, i)) fun p => .inl (.inr (prodMapReflBool (E.reflProdCongrDef J) E.e₇ ((j, p.1), p.2))))
  have eqGt22 := card_mul g M E.e₄ E.e₅ (ι := ι) (fun p => .inl (.inl p)) (fun p => .inl (.inr p)) hn nodes
  have zero := card_mul_eq_gt fun p => one_eq_gt_indic (ι := ι) (.aux45 (.inr p)) (.aux45 (.inr p)) (.aux45 (.inr p)) fun a _ _ =>
    (¬ ∃ a, prodMapReflBool (E.reflProdCongrDef J) E.e₇ a = p) → a = 0
  refine aux523 (aux524 (zero.mul eqGt22) fun z => congrArg (_ * ·) (prod_congr rfl fun j _ => congrArg _ ?_))
    (le_of_eq ?_)
  · ext ((i | i) | i) <;> rfl
  · simp only [Fintype.card_prod J, Fintype.card_prod (J × _), Fintype.card_prod (_ ⊕ S)]; ring

lemma supportedBetween_add_one_and_nrm_le_pow (hA : ∀ b y, SupportedBetween i (i + 1) (A b y) ∧ nrm D (A b y) ≤ 2 ^ (2 * s)) (z) :
    SupportedBetween i (i + 1) (E.fn205 g M A z) ∧ nrm D (E.fn205 g M A z) ≤ 2 ^ (card J * (card (boolFinBool (Bool ⊕ R) k w L) + 4 * s)) :=
  ⟨(ExistsSignTypeEq.indic _).f670928.mul (.aux5 fun _ _ => (supportedBetween_add_one_and2 _ _ _ A hA ..).1),
    nrm_indic_mul_le.trans (nrm_prod_le_pow_card_mul fun _ => (supportedBetween_add_one_and2 _ _ _ A hA ..).2)⟩

lemma sum_mul_elim_mul (c z) (G : ((J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) → GroupRing) :
    ∑ y, G y * (E.fn205 g M A (Sum.elim (Sum.elim c z) y) * eqGt12 y) =
      ∑ y, G (extendProdMapReflProd (E.reflProdCongrDef J) E.e₇ y) * (E.one6 g M A c z y * eqGt12 y) := by
  simp only [Struct67.fn205, Sum.elim_inl, Sum.elim_inr, mul_assoc, mul_left_comm (G _) (indic _), sum_indic_not_exists]
  exact sum_congr rfl fun y _ => by
    change G (extendProdMapReflProd _ _ y) * (E.one6 g M A c z (fun p => extendProdMapReflProd _ _ y _) * eqGt12 (extendProdMapReflProd _ _ y)) = _
    simp only [extendProd_reflProd_prodMap_reflProd, eqGt_eq_eqGt14]

lemma eq_extendProd_reflProd_and {c z y} (h : E.fn205 g M A (Sum.elim (Sum.elim c z) y) * eqGt12 y ≠ 0) :
    ∃ y₀, y = extendProdMapReflProd (E.reflProdCongrDef J) E.e₇ y₀ ∧ E.one6 g M A c z y₀ * eqGt12 y₀ ≠ 0 := by
  rw [Struct67.fn205, mul_assoc] at h
  have e := eq_extendProd_reflProd_eq (y := y) _ _ (aux517 (left_ne_zero_of_mul h))
  refine ⟨_, e, ?_⟩
  rw [← eqGt_eq_eqGt14 (E.reflProdCongrDef J) E.e₇, ← e]
  exact right_ne_zero_of_mul h

lemma extendProd_reflProd_inl_eq (y : (J × fn290 (Bool ⊕ R)) × boolOptionBoolFin (Bool ⊕ R) (t + 1) w → F) (j s b r) :
    extendProdMapReflProd (E.reflProdCongrDef J) E.e₇ y ((j, .inl (s, b)), .inl (.inl r)) = y ((j, .inr (s, some (.inl b))), .inl (.inl r)) := by
  rw [← E.flag]; exact extendProd_reflProd_inl_eq_inl (E.reflProdCongrDef J) E.e₇ y (j, _) r

def boolAbsOne (y : (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, b)), .inl (.inl true)) = 1 ∧ y ((p.1, .inl (p.2, b)), .inl (.inl false)) = 1}
lemma boolAbs_extendProd_reflProd_eq (y : (J × fn290 (Bool ⊕ R)) × boolOptionBoolFin (Bool ⊕ R) (t + 1) w → F) : boolAbsOne (extendProdMapReflProd (E.reflProdCongrDef J) E.e₇ y) = abs3 y := by
  funext b; simp only [boolAbsOne, abs3, extendProd_reflProd_inl_eq]

variable (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) (h : MaskElimNe D i p γ A) {c : J × (Bool ⊕ finAbbrevEq) → F} {μ : J → J}
  (hμ : InlTrueEq c μ)
include hk hn h hμ

theorem exists_mul_card_mul : Exists2 D i p (2 * card J) (card J * card L)
    (fun z : J × L → F => indic (∀ a b, InlTrueEqOneAnd (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => E.fn205 g M A (Sum.elim (Sum.elim c z) y) * eqGt12 y) fun _ y => boolAbsOne y := by
  obtain ⟨π, h1, h2⟩ := hμ.aux21 (g := g) (D := M) E.e₄ E.e₅ hn
  refine (exists_eq_gt_eq_gt_eq_gt (exists_mul_card_mul_card_bool_imp E.e₁ E.e₂ E.e₃ hk h h1) fun (z : J × L → F) p =>
    mul10 g M c (fun y => z (y, p.2.2)) p.2.1 p.1).congr (fun z => indic_eq_indic ?_) fun z m => ?_
  · exact ⟨fun H y k => (h2 fun y => z (y, k)).1 (fun a b m => H a b m k) y,
      fun H a b m k => (h2 fun y => z (y, k)).2 (fun y => H y k) a b m⟩
  · simp only [sum_mul_elim_mul, boolAbs_extendProd_reflProd_eq, Struct67.one6]

theorem bool_eq_gt_one_inl_true_le (z y) (H : E.fn205 g M A (Sum.elim (Sum.elim c z) y) * eqGt12 y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * boolAbsOne y b := by
  obtain ⟨π, h1, -⟩ := hμ.aux21 (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨y, rfl, H'⟩ := eq_extendProd_reflProd_and E g M H
  simp only [boolAbs_extendProd_reflProd_eq, extendProd_reflProd_inl_eq]
  exact bool_eq_gt_one E.e₁ E.e₂ E.e₃ hk h.mask h1 H' b

theorem one_inl_false_eq : ∃ ρ : J × Bool × Bool → F, ∀ z y, E.fn205 g M A (Sum.elim (Sum.elim c z) y) * eqGt12 y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r := by
  obtain ⟨π, h1, -⟩ := hμ.aux21 (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨ρ, hρ⟩ := inr_inl_false_eq E.e₁ E.e₂ E.e₃ hk h.mask h1
  refine ⟨fun r => ρ r.1 r.2.1, fun z y H r => ?_⟩
  obtain ⟨y, rfl, H'⟩ := eq_extendProd_reflProd_and E g M H
  exact (extendProd_reflProd_inl_eq E y r.1 r.2.1 r.2.2 _).trans (hρ _ _ H' ..)

theorem cutOutInWeight_eq_gt_decide (h6 : 0 ≤ γ) (α : J × ((Bool × Bool) ⊕ S) → F) :
    CutOutInWeight (fun r : J × L => decide (c (r.1, .inl false) = 1))
      (wt (fn145 g M E.e₄ E.e₅ c (invFunPredVariable g M c n) · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, indic (∀ j, y (j, .inl (.inl true)) = α j) * (E.fn205 g M A (Sum.elim (Sum.elim c z) y) * eqGt12 y) := by
  obtain ⟨π, h1, -⟩ := hμ.aux21 (g := g) (D := M) E.e₄ E.e₅ hn
  refine (((cutOutInWeight_bool_eq_gt E.e₁ E.e₂ E.e₃ hk h6 h h1 fun j => α (E.reflProdCongrDef J j)).aux36 (fun (z : J × L → F) p =>
    mul10 g M c (fun y => z (y, p.2.2)) p.2.1 p.1) ?_).mono (le_of_eq ?_)).congr fun z => ?_
  · rintro ⟨y, _ | _, i⟩ x x' e
    · simp only [mul_false_eq_pred]
      split_ifs with t
      exacts [e _ (by simp [(inlTrue_predEq_false t).2]), rfl]
    · simp only [mul_true_eq_inlTrue]
      split_ifs with t
      exacts [e _ (by simp [t.2, none_eq_one_iff, t]), rfl]
  · have e1 : wt (fun j => α (E.reflProdCongrDef J j)) = wt α := card_equiv (E.reflProdCongrDef J) (by simp)
    rw [e1]
    simp [Struct67.reflProdCongrDef, E.flag]
  · simp only [sum_mul_elim_mul, (E.reflProdCongrDef J).surjective.forall, extendProd_reflProd_inl_eq_inl, Struct67.one6]

end
end CoreLib.Counting.HeightTransfer
