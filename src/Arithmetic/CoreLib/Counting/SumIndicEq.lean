module

public import Arithmetic.CoreLib.Counting.CutOutInWeight

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open Fintype (card)
noncomputable section
variable {D lo hi : ℕ}

section
variable {Y X : Type} [Fintype Y]
def sumIndicEq (w : Y → GroupRing) (r : Y → X) (x : X) : GroupRing := ∑ y, indic (x = r y) * w y

lemma supportedBetween_sumIndic {w : Y → GroupRing} (h : ∀ y, SupportedBetween lo hi (w y)) (r : Y → X) (x : X) : SupportedBetween lo hi (sumIndicEq w r x) :=
  SupportedBetween.aux16 fun y _ => (ExistsSignTypeEq.indic _).f670928.mul (h y)

variable [Fintype X]
lemma sum_sumIndic_mul_eq (w : Y → GroupRing) (r : Y → X) (G : X → GroupRing) : ∑ x, sumIndicEq w r x * G x = ∑ y, w y * G (r y) := by
  simp only [sumIndicEq, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_indic_eq_mul_eq2 (r y) fun x => w y * G x

lemma sum_nrm_sumIndic_le (w : Y → GroupRing) (r : Y → X) : ∑ x, nrm D (sumIndicEq w r x) ≤ ∑ y, nrm D (w y) := by
  refine (sum_le_sum fun x _ => nrm_sum_mem_le _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => le_of_eq ?_
  rw [Fintype.sum_eq_single (r y) fun x hx => by rw [indic_eq_zero hx, zero_mul, nrm_zero_eq_zero], indic_eq_one rfl, one_mul]
end

lemma sum_nrm_mul_le {A B : Type} [Fintype A] [Fintype B] {c m : ℕ} {L : A → GroupRing} {M : A → B → GroupRing}
    (hL : ∑ a, nrm D (L a) ≤ 2 ^ c) (hM : ∀ a, ∑ b, nrm D (M a b) ≤ 2 ^ m) :
    ∑ a, ∑ b, nrm D (L a * M a b) ≤ 2 ^ (c + m) := by
  calc ∑ a, ∑ b, nrm D (L a * M a b) ≤ ∑ a, nrm D (L a) * 2 ^ m := by
        refine sum_le_sum fun a _ => (sum_le_sum fun b _ => nrm_mul_le_nrm).trans ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hM a) (zero_le_nrm _ _)
    _ ≤ 2 ^ (c + m) := by
        rw [← sum_mul, pow_add]
        exact mul_le_mul_of_nonneg_right hL (by positivity)

lemma sum_nrm_le_pow {A : Type} [Fintype A] {g m : ℕ} {f : A → GroupRing} (hA : card A ≤ 2 ^ g)
    (hf : ∀ a, nrm D (f a) ≤ 2 ^ m) : ∑ a, nrm D (f a) ≤ 2 ^ (g + m) := by
  refine (sum_le_card_nsmul _ _ _ fun a _ => hf a).trans ?_
  rw [card_univ, nsmul_eq_mul, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity)

lemma nrm_mul_le_pow_add {a b : GroupRing} {c m : ℕ} (ha : nrm D a ≤ 2 ^ c) (hb : nrm D b ≤ 2 ^ m) :
    nrm D (a * b) ≤ 2 ^ (c + m) :=
  nrm_mul_le_nrm.trans (pow_add (2 : ℝ) c m ▸ mul_le_mul ha hb (zero_le_nrm _ _) (by positivity))

lemma sum_imp_prod_nrm {Q A B : Type} [Fintype Q] [Fintype A] [Fintype B] {n m : ℕ} {M : Q → A → B → GroupRing}
    (hQ : card Q ≤ n) (hM : ∀ q, ∑ a, ∑ b, nrm D (M q a b) ≤ 2 ^ m) :
    ∑ y : (Q → A) × (Q → B), ∏ q, nrm D (M q (y.1 q) (y.2 q)) ≤ 2 ^ (n * m) := by
  calc _ = ∏ q, ∑ a, ∑ b, nrm D (M q a b) := by simp only [Fintype.sum_prod_type, ← sum_prod_eq_prod]
    _ ≤ ∏ _ : Q, 2 ^ m :=
        prod_le_prod₀ (fun q _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => zero_le_nrm _ _) fun q _ => hM q
    _ ≤ _ := by
        rw [prod_const, card_univ, ← pow_mul, mul_comm]
        exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hQ)

section
variable {K Z A T T' : Type} [AddCommMonoid K] [Fintype Z] [Fintype A] [Fintype T] [Fintype T']
lemma sum_eq_sum9 (G : Z → A → T → K) : ∑ z, ∑ a, ∑ b, G z a b = ∑ a, ∑ b, ∑ z, G z a b :=
  sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)

lemma sum_eq_sum_one (G : (Z × (T' × T) × (T' × T)) × A → K) :
    ∑ q, G q = ∑ a, ∑ b, ∑ q : (Z × T' × T') × A, G ((q.1.1, (q.1.2.1, a), (q.1.2.2, b)), q.2) := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun q => (q.1.2.1.2, q.1.2.2.2, (q.1.1, q.1.2.1.1, q.1.2.2.1), q.2),
      fun p => ((p.2.2.1.1, (p.2.2.1.2.1, p.1), (p.2.2.1.2.2, p.2.1)), p.2.2.2), fun _ => rfl, fun _ => rfl⟩
    _ _ fun _ => rfl
end

namespace ExistsFintypeImp2
variable {X Y Y' J : Type} {n : ℝ}
lemma zero_le29 {T : X → Y → GroupRing} (h : ExistsFintypeImp2 n T) : 0 ≤ n :=
  let ⟨_, _, _, _, e, _⟩ := h; (Nat.cast_nonneg _).trans e

lemma existsFintype_eq_gt_sum [Fintype Y'] {T : X → Y × Y' → GroupRing} (h : ExistsFintypeImp2 n T) : ExistsFintypeImp2 n fun x y => ∑ b, T x (y, b) :=
  (ExistsFintypeImp2.aux16 (X' := Unit) (h.comp Prod.fst id)).congr fun x y => by simp

lemma mul17 {T : X → Y → GroupRing} (h : ExistsFintypeImp2 n T) (f : Y → GroupRing) : ExistsFintypeImp2 n fun x y => T x y * f y :=
  (h.mul (ExistsFintypeImp2.right f)).mono (mul_one n).le

lemma index [Fintype J] (A : J → X → GroupRing) (B : Y → GroupRing) (j : Y → J) : ExistsFintypeImp2 (card J) fun x y => A (j y) x * B y :=
  ⟨J, inferInstance, A, fun m y => indic (m = j y) * B y, le_rfl, fun x y => by
    simp only [mul_left_comm (A _ x)]
    exact (sum_indic_eq_mul_eq2 (j y) fun m => A m x * B y).symm⟩
end ExistsFintypeImp2

lemma add_rank_le_rank {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  refine le_trans ?_ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  refine Submodule.finrank_mono ?_
  rw [Matrix.mulVecLin_add]
  exact LinearMap.range_add_le _ _

lemma Frame.Flat.field147 {Struct60 : Frame} {i i' j h : ℕ} (hF : Struct60.Flat i i' h) (e : i ≤ j) (e' : j < i') :
    1 ≤ j ∧ Struct60.H (j - 1) ≤ h ∧ h ≤ Struct60.H j :=
  ⟨hF.1.trans e, (hF.aux36 e e'.le le_rfl).2.1, (hF.2.2 j e e').ge⟩

lemma aux_add_eq_aux3 {Struct60 : Frame} {i k h : ℕ} {w : GroupRing} (hF : Struct60.Flat i (i + k) h) (he : SupportedBetween 0 i w) :
    aux25 Struct60.H (i + k) w = aux25 Struct60.H i w := by
  have all j (hj : j ≤ k) : aux25 Struct60.H (i + j) w = aux25 Struct60.H i w := by
    induction j with
    | zero => rfl
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := hF.field147 (j := i + j) (by omega) (by omega)
      rw [← ih (by omega)]
      exact aux_add_one_eq_aux h1 (he.mono le_rfl (Nat.le_add_right ..)) (h2.trans h3)
  exact all k le_rfl

end
end CoreLib.Counting
