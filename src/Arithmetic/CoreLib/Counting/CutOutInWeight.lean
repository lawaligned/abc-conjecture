module

public import Arithmetic.CoreLib.Counting.NrmMulLeNrm
import Arithmetic.CoreLib.Counting.IndicEqIndic
import Arithmetic.CoreLib.Counting.CardLeRankMul

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical NSAux21
open Fintype (card)
noncomputable section
variable {D i : ℕ} {H : ℕ → ℕ}

def AbsEqSome {U : Type} [Fintype U] (σ : ℕ) (st : U → Tri) : Prop := ∀ b, #{u | st u = some b} ≤ σ

theorem existsAbs_one_div_pow {Y U : Type} [Fintype Y] [Fintype U] {c s h σ : ℕ} (p : AbbrevTriEq) (ℓ : Y → ℚ) (I : Y → U → Prop)
    (g : Y → U → Tri → ℚ) (hℓ : ∑ y, |ℓ y| ≤ 2 ^ c) (h6 : ∀ y, ExistsEqPow (-(h : ℤ)) (ℓ y))
    (hg : ∀ y u, ∑ t, g y u t = indic (I y u) ∧ |g y u (some false)| ≤ 1 / 2 ^ p.e ∧
      ExistsEqPow (-p.b) (g y u (some false)) ∧ ExistsEqPow p.ζ (g y u (some true)))
    (hc : c + s ≤ h) (hp : p.Struct11 h (card U) σ) :
    ExistsAbsSub (1 / 2 ^ s) (∑ y, ℓ y * ∏ u, indic (I y u))
      (∑ y, ℓ y * ∑ st : U → Tri, indic (AbsEqSome σ st) * ∏ u, g y u (st u)) := by
  set h8 : Y → ℚ := fun y => ∑ st : U → Tri, indic (σ < #{u | st u = some false}) * ∏ u, g y u (st u)
  set h9 : Y → ℚ := fun y => ∑ st : U → Tri,
    indic (#{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}) * ∏ u, g y u (st u)
  have hsplit : ∀ y, (∏ u, indic (I y u) : ℚ) =
      ∑ st : U → Tri, indic (AbsEqSome σ st) * ∏ u, g y u (st u) + h8 y + h9 y := fun y => by
    simp only [h8, h9, ← sum_add_distrib, ← add_mul, ← fun u => (hg y u).1, ← sum_prod_eq_prod]
    refine sum_congr rfl fun st _ => ?_
    rw [AbsEqSome, ← one_eq_indic_le fun b => #{u | st u = some b}, one_mul]
  have hE : ∀ y, |h8 y| ≤ 1 / 2 ^ h := fun y => by
    refine (aux511 (g y) (fun u => ?_) fun u => (hg y u).2.1).trans ?_
    · rw [(hg y u).1]
      by_cases hI : I y u <;> simp [hI]
    · rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul, add_comm]
      exact pow_le_pow_right₀ one_le_two hp.1
  have eqGt5 : ∀ y, ExistsEqPow h (h9 y) := fun y => existsEq_sum_mem fun st _ => by
    by_cases hst : #{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}
    · rw [indic_eq_one hst, one_mul]
      refine existsEq3 (existsEq_mul_sub_mul (g y) (fun u => (hg y u).1 ▸ existsEq_zero_indic _) (fun u => (hg y u).2.2.1)
        (fun u => (hg y u).2.2.2) st hst.2) ?_
      have : (h : ℤ) + p.b * card U ≤ p.ζ * σ := by exact_mod_cast hp.2
      linarith
    · rw [indic_eq_zero hst, zero_mul]
      exact existsEq_zero
  obtain ⟨z, hz⟩ : ExistsEqPow 0 (∑ y, ℓ y * h9 y) :=
    existsEq_sum_mem fun y _ => existsEq3 (existsEq_add_mul (h6 y) (eqGt5 y)) (by omega)
  rw [zpow_zero, one_mul] at hz
  refine ⟨z, ?_⟩
  simp only [hsplit, mul_add, sum_add_distrib, hz]
  rw [add_assoc, add_sub_cancel_left, add_sub_cancel_right]
  calc |∑ y, ℓ y * h8 y| ≤ ∑ y, |ℓ y| * (1 / 2 ^ h) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hE y) (abs_nonneg _))
    _ ≤ 2 ^ c * (1 / 2 ^ h) := by rw [← sum_mul]; gcongr
    _ ≤ 1 / 2 ^ s := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
        exact pow_le_pow_right₀ one_le_two hc

private lemma nrm_sum_imp_tri {U : Type} [Fintype U] {m u σ : ℕ} (g : U → Tri → GroupRing) (hg : ∀ v t, nrm D (g v t) ≤ 2 ^ m)
    (hU : card U ≤ u) : nrm D (∑ st : U → Tri, indic (AbsEqSome σ st) * ∏ v, g v (st v)) ≤ 2 ^ (u * (m + 2)) :=
  calc _ ≤ ∑ st : U → Tri, ∏ v, nrm D (g v (st v)) :=
        (nrm_sum_mem_le _ _).trans (sum_le_sum fun st _ => nrm_mul_le_nrm.trans
          ((mul_le_of_le_one_left (zero_le_nrm _ _) (nrm_indic_le_one _)).trans (nrm_prod_mem_le _ _)))
    _ = ∏ v, ∑ t, nrm D (g v t) := sum_prod_eq_prod fun v t => nrm D (g v t)
    _ ≤ ∏ _v : U, (2 : ℝ) ^ (m + 2) := by
        refine prod_le_prod₀ (fun v _ => sum_nonneg fun t _ => zero_le_nrm _ _) fun v _ => ?_
        rw [sum_eq_none_add_some_true_add, pow_add]
        linarith [hg v none, hg v (some true), hg v (some false), pow_pos (two_pos : (0 : ℝ) < 2) m]
    _ ≤ _ := by
        rw [prod_const, card_univ, ← pow_mul, mul_comm]
        exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hU)

theorem existsAbs_div_pow_aux {Y U : Type} [Fintype Y] [Fintype U] {c s h u σ : ℕ} {p : AbbrevTriEq} (L : Y → GroupRing) (I : Y → U → Prop)
    (g : Y → U → Tri → GroupRing) (hi : 1 ≤ i) (h0 : H (i - 1) ≤ h) (h1 : h ≤ H i) (hL : ∀ y, SupportedBetween 0 i (L y))
    (hn : ∑ y, nrm D (L y) ≤ 2 ^ c) (hg : ∀ y u, Struct6 D i p (I y u) (g y u)) (hU : card U ≤ u)
    (hc : c + u * (p.m + 2) + s ≤ h) (hp : p.Struct11 h u σ) :
    ExistsAbsSub (2 / 2 ^ s) (aux25 H i (∑ y, L y * ∏ u, indic (I y u)))
      (aux25 H (i + 1) (∑ y, L y * ∑ st : U → Tri, indic (AbsEqSome σ st) * ∏ u, g y u (st u))) := by
  have h6 : ∀ b : Y → GroupRing, (∀ y, SupportedBetween i (i + 1) (b y)) →
      aux25 H i (∑ y, L y * b y) = ∑ y, aux25 H i (L y) * ev (b y) := fun b hb =>
    (sumEq_sum_mem_eq _ _).trans (sum_congr rfl fun y _ => sumEq_mul_eq_sumEq_mul (ltZero_add_single_iff le_rfl) (hb y))
  have hep : ∀ y, SupportedBetween i (i + 1) (∑ st : U → Tri, indic (AbsEqSome σ st) * ∏ u, g y u (st u)) := fun y =>
    SupportedBetween.aux16 fun st _ => (ExistsSignTypeEq.indic _).f670928.mul (SupportedBetween.aux5 fun v _ => (hg y v).f670928 _)
  have h8 : ∀ y, ev (∑ st : U → Tri, indic (AbsEqSome σ st) * ∏ u, g y u (st u)) =
      ∑ st : U → Tri, indic (AbsEqSome σ st) * ∏ u, ev (g y u (st u)) := fun y =>
    (sumEq_sum_mem_eq _ _).trans (sum_congr rfl fun st _ => by rw [← ev, mul_eq_mul3, indic_eq_indic3, prod_mem_eq_prod_mem])
  have hℓ : ∑ y, |aux25 H i (L y)| ≤ 2 ^ c := by
    have : ∑ y, (|aux25 H i (L y)| : ℝ) ≤ 2 ^ c := (sum_le_sum fun y _ => abs_aux_abs_le hi (hL y)).trans hn
    exact_mod_cast this
  have hA := existsAbs_one_div_pow (s := s) p (fun y => aux25 H i (L y)) I (fun y v t => ev (g y v t)) hℓ
    (fun y => existsEq3 (existsEq_sub_one_aux hi (hL y)) (neg_le_neg (Int.ofNat_le.2 h0)))
    (fun y v => ⟨(hg y v).sum, (hg y v).small, (hg y v).pole, (hg y v).div⟩) (by omega)
    ⟨by have := hp.1; omega, (Nat.add_le_add_left (Nat.mul_le_mul_left _ hU) _).trans hp.2⟩
  have hT : ExistsAbsSub (1 / 2 ^ s) (aux25 H i (∑ y, L y * ∑ st : U → Tri, indic (AbsEqSome σ st) * ∏ u, g y u (st u)))
      (aux25 H (i + 1) (∑ y, L y * ∑ st : U → Tri, indic (AbsEqSome σ st) * ∏ u, g y u (st u))) := by
    refine trunc (D := D) (c := c + u * (p.m + 2))
      (SupportedBetween.aux16 fun y _ => ((hL y).mono le_rfl i.le_succ).mul ((hep y).mono i.zero_le le_rfl)) ?_ (hc.trans h1)
    calc _ ≤ ∑ y, nrm D (L y) * 2 ^ (u * (p.m + 2)) :=
          (nrm_sum_mem_le _ _).trans (sum_le_sum fun y _ => nrm_mul_le_nrm.trans (mul_le_mul_of_nonneg_left
            (nrm_sum_imp_tri (g y) (fun v => (hg y v).norm) hU) (zero_le_nrm _ _)))
      _ ≤ _ := by rw [← sum_mul, pow_add]; gcongr
  rw [h6 _ hep] at hT
  rw [h6 _ fun y => (ExistsSignTypeEq.aux5 fun v => ExistsSignTypeEq.indic (I y v)).f670928]
  simp only [h8] at hT
  simp only [prod_mem_eq_prod_mem, indic_eq_indic3]
  exact (hA.trans hT).mono (le_of_eq (by ring))

lemma Struct6.aux32 (p : AbbrevTriEq) : Struct6 D i p True fun s => indic (s = none) where
  f670928 _ := (ExistsSignTypeEq.indic _).f670928
  sum := by simp [indic_eq_indic3]
  small := by rw [indic_eq_indic3]; simp
  pole := ⟨0, by rw [indic_eq_indic3]; simp⟩
  div := ⟨0, by rw [indic_eq_indic3]; simp⟩
  norm _ := (nrm_indic_le_one _).trans (one_le_pow₀ one_le_two)

lemma Struct6.mono {p p' : AbbrevTriEq} {I : Prop} {g : Tri → GroupRing} (h : Struct6 D i p I g) (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : Struct6 D i p' I g where
  f670928 := h.f670928
  sum := h.sum
  small := h.small.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h1))
  pole := existsEq3 h.pole (by omega)
  div := existsEq3 h.div (by omega)
  norm s := (h.norm s).trans (pow_le_pow_right₀ one_le_two h4)

theorem eq_gt_sumEq_rank {X Y : Type} [Fintype X] [Fintype Y] {n : ℝ} {d : ℕ} (P : fn292 → Prop) (T : X → Y → GroupRing)
    (hT : ExistsFintypeImp2 n T) (he : ∀ x y, SupportedBetween 0 i (T x y)) (hd : ∀ x y, ∀ e ∈ (T x y).coeff.support, fn115 e ≤ d) :
    ((Matrix.of fun x y => sumEqGtMulPow P (T x y)).rank : ℝ) ≤ (2 * d + 1) ^ i * n := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := hT
  have h := eq_gt_sumEq_rank_le_mul_add (i := i) (d := d) P T A B hT fun x y e h => ⟨fun j hj => (he x y e h j hj).2, hd x y e h⟩
  calc _ ≤ (((2 * d + 1) ^ i * card M : ℕ) : ℝ) := Nat.cast_le.2 h
    _ ≤ _ := by push_cast; gcongr

theorem card_le_rank_mul_add_log_card {X : Type} [Fintype X] {h : ℕ} (A : Matrix X X ℚ) (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, ExistsAbsSub (1 / (16 * card X)) (indic (x = y) / 2) (A x y)) :
    card X ≤ A.rank * (h + Nat.log 2 (card X) + 8) := card_le_rank_mul A hA hc

namespace ExistsFintypeImp2
variable {X Y X' Y' J : Type} {n n' : ℝ} {T T' : X → Y → GroupRing}
lemma mono (h : ExistsFintypeImp2 n T) (e : n ≤ n') : ExistsFintypeImp2 n' T := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, A, B, hM.trans e, hT⟩
lemma congr (h : ExistsFintypeImp2 n T) (e : ∀ x y, T' x y = T x y) : ExistsFintypeImp2 n T' := by
  rwa [show T' = T from funext₂ e]
lemma comp (h : ExistsFintypeImp2 n T) (f : X' → X) (g : Y' → Y) : ExistsFintypeImp2 n fun x y => T (f x) (g y) := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, fun m x => A m (f x), fun m y => B m (g y), hM, fun x y => hT _ _⟩
lemma swap (h : ExistsFintypeImp2 n T) : ExistsFintypeImp2 n fun y x => T x y := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, B, A, hM, fun y x => (hT x y).trans (sum_congr rfl fun m _ => mul_comm _ _)⟩
lemma left (f : X → GroupRing) : ExistsFintypeImp2 1 fun x (_ : Y) => f x :=
  ⟨Unit, inferInstance, fun _ => f, fun _ _ => 1, by simp, fun x y => by simp⟩
lemma right (f : Y → GroupRing) : ExistsFintypeImp2 1 fun (_ : X) y => f y := (left f).swap
lemma triv [Fintype X] (T : X → Y → GroupRing) : ExistsFintypeImp2 (card X) T :=
  ⟨X, inferInstance, fun m x => indic (m = x), T, le_rfl, fun x y => (sum_indic_eq_mul_eq2 x fun m => T m y).symm⟩
lemma mul (h : ExistsFintypeImp2 n T) (h' : ExistsFintypeImp2 n' T') : ExistsFintypeImp2 (n * n') fun x y => T x y * T' x y := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  obtain ⟨M', iM', A', B', hM', hT'⟩ := h'
  refine ⟨M × M', inferInstance, fun m x => A m.1 x * A' m.2 x, fun m y => B m.1 y * B' m.2 y, ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul hM hM' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hM)
  · beta_reduce
    rw [hT, hT', sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun m _ => sum_congr rfl fun m' _ => mul_mul_mul_comm ..
lemma eq33 [Fintype J] {T : J → X → Y → GroupRing} (h : ∀ j, ExistsFintypeImp2 n (T j)) :
    ExistsFintypeImp2 (card J * n) fun x y => ∑ j, T j x y := by
  choose M iM A B hM hT using h
  refine ⟨Σ j, M j, inferInstance, fun m => A m.1 m.2, fun m => B m.1 m.2, ?_, fun x y => ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, ← nsmul_eq_mul, ← card_univ]
    exact sum_le_card_nsmul _ _ _ fun j _ => hM j
  · rw [Fintype.sum_sigma]
    exact sum_congr rfl fun j _ => hT j x y
lemma aux16 [Fintype X'] [Fintype Y'] {T : X × X' → Y × Y' → GroupRing} (h : ExistsFintypeImp2 n T) :
    ExistsFintypeImp2 n fun x y => ∑ a, ∑ b, T (x, a) (y, b) := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  refine ⟨M, iM, fun m x => ∑ a, A m (x, a), fun m y => ∑ b, B m (y, b), hM, fun x y => ?_⟩
  simp only [hT, sum_mul_sum]
  calc ∑ a, ∑ b, ∑ m, A m (x, a) * B m (y, b) = ∑ a, ∑ m, ∑ b, A m (x, a) * B m (y, b) :=
        sum_congr rfl fun a _ => sum_comm
    _ = _ := sum_comm
end ExistsFintypeImp2

open W (F)
def CutOutInWeight {Λ : Type} (sd : Λ → Bool) (b : ℝ) (T : (Λ → F) → GroupRing) : Prop :=
  ExistsFintypeImp2 (2 ^ b) fun x y : Λ → F => T fun j => cond (sd j) y x j
namespace CutOutInWeight
variable {Λ Λ' J : Type} {sd : Λ → Bool} {b b' : ℝ} {T T' : (Λ → F) → GroupRing}
lemma mono (h : CutOutInWeight sd b T) (e : b ≤ b') : CutOutInWeight sd b' T :=
  ExistsFintypeImp2.mono h (Real.rpow_le_rpow_of_exponent_le one_le_two e)
lemma congr (h : CutOutInWeight sd b T) (e : ∀ x, T' x = T x) : CutOutInWeight sd b T' := by rwa [funext e]
lemma trivObj : CutOutInWeight sd b fun _ => 0 :=
  ⟨Empty, inferInstance, fun _ _ => 0, fun _ _ => 0, by simp; positivity, fun x y => by simp⟩
lemma aux36 {arg4 : Λ' → Bool} (h : CutOutInWeight sd b T) (g : (Λ' → F) → Λ → F)
    (hg : ∀ i x y, (∀ j, arg4 j = sd i → x j = y j) → g x i = g y i) : CutOutInWeight arg4 b fun x => T (g x) := by
  refine (ExistsFintypeImp2.comp h g g).congr fun x y => congrArg T (funext fun i => ?_)
  cases hi : sd i
  · exact hg i _ _ fun j hj => by rw [hj, hi, Bool.cond_false]
  · exact hg i _ _ fun j hj => by rw [hj, hi, Bool.cond_true]
lemma eq_gt_eq_gt2 {arg4 : Λ' → Bool} (h : CutOutInWeight sd b T) (r : Λ → Λ') (e : ∀ i, arg4 (r i) = sd i) :
    CutOutInWeight arg4 b fun x => T fun i => x (r i) := h.aux36 _ fun i _ _ H => H _ (e i)
lemma loc2 (p : Bool) (h : ∀ x y, (∀ j, sd j = p → x j = y j) → T x = T y) : CutOutInWeight sd 0 T := by
  rw [CutOutInWeight, Real.rpow_zero]
  cases p
  · exact (ExistsFintypeImp2.left T).congr fun x y => h _ _ fun j hj => by rw [hj, Bool.cond_false]
  · exact (ExistsFintypeImp2.right T).congr fun x y => h _ _ fun j hj => by rw [hj, Bool.cond_true]
lemma mul (h : CutOutInWeight sd b T) (h' : CutOutInWeight sd b' T') : CutOutInWeight sd (b + b') fun x => T x * T' x := by
  rw [CutOutInWeight, Real.rpow_add two_pos]
  exact ExistsFintypeImp2.mul h h'
lemma aux5 [Fintype J] {b : J → ℝ} {T : J → (Λ → F) → GroupRing} (h : ∀ j, CutOutInWeight sd (b j) (T j)) :
    CutOutInWeight sd (∑ j, b j) fun x => ∏ j, T j x := by
  induction (univ : Finset J) using Finset.induction_on with
  | empty => exact loc2 true fun _ _ _ => rfl
  | insert j s e i => simpa only [sum_insert e, prod_insert e] using (h j).mul i
lemma aux16 [Fintype Λ'] {T : (Λ ⊕ Λ' → F) → GroupRing} (p : Λ' → Bool) (h : CutOutInWeight (Sum.elim sd p) b T) :
    CutOutInWeight sd b fun x => ∑ u, T (Sum.elim x u) := by
  let e := (Equiv.piEquivPiSubtypeProd (fun j => p j = true) fun _ => F).symm
  have h' := ExistsFintypeImp2.aux16 (ExistsFintypeImp2.comp h (fun z : (Λ → F) × ({j // ¬ p j = true} → F) => Sum.elim z.1 (e (0, z.2)))
    fun z : (Λ → F) × ({j // p j = true} → F) => Sum.elim z.1 (e (z.2, 0)))
  refine h'.congr fun x y => ?_
  beta_reduce
  rw [← e.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => congrArg T (funext ?_)
  rintro (j | j)
  · cases hj : sd j <;> simp [hj]
  · cases hj : p j <;> simp [hj, e]
lemma eqGt17 (i j : Λ) : CutOutInWeight sd (if sd i = sd j then 0 else 1) fun x => indic (x i = x j) := by
  split_ifs with hij
  · exact loc2 (sd i) fun x y e => by rw [e i rfl, e j hij.symm]
  · have h : ExistsFintypeImp2 (2 ^ (1 : ℝ)) fun a c : F => (indic (a = c) : GroupRing) := (ExistsFintypeImp2.triv _).mono (by simp)
    cases hi : sd i
    · have hj : sd j = true := by simpa [hi] using hij
      exact (h.comp (· i) (· j)).congr fun x y => by simp only [hi, hj, Bool.cond_true, Bool.cond_false]
    · have hj : sd j = false := by simpa [hi] using hij
      exact (h.comp (· i) (· j)).swap.congr fun x y => by simp only [hi, hj, Bool.cond_true, Bool.cond_false]
lemma eq33 [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {T : J → (Λ → F) → GroupRing} (h : ∀ j, CutOutInWeight sd b (T j)) :
    CutOutInWeight sd (b + n) fun x => ∑ j, T j x := by
  refine (ExistsFintypeImp2.eq33 h).mono ?_
  rw [Real.rpow_add two_pos, Real.rpow_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
end CutOutInWeight

end
end CoreLib.Counting
