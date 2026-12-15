module

public import Arithmetic.CoreLib.Counting.InrOneLemma
public import Arithmetic.CoreLib.Counting.NonemptyImpImp

@[expose] public section

namespace CoreLib.Counting.boolImpGrid
open Finset NSExistsFinsetLe Classical
open W (F)
open Comp (Unary)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {D i x x' w s : ℕ} {p : AbbrevTriEq} {ι : Type}

def eqGtFalse (y : Bool × Bool × Grid x' w → F) : Fin 4 → Grid x' w → F :=
  ![fun q => y (false, false, q), fun q => y (true, false, q), fun q => y (true, true, q), fun q => y (false, true, q)]

def sumCondOne (S : ImpImp2 D i p x' w s) (c : Fin (x' + 1)) (b : Bool) (z : Option (Bool × Fin c) × Fin w → F)
    (y : Bool × Grid x' w → F) : GroupRing :=
  ∑ t, S.P c (cond b 1 0) (fun k => z (none, k)) (fun q => y (false, q)) (fun q => z (some (false, q.1), q.2)) t *
    S.P c (cond b 2 3) (fun k => z (none, k)) (fun q => y (true, q)) (fun q => z (some (true, q.1), q.2)) t

def condIndicEq (S : ImpImp2 D i p x' w s) (h b : Bool) (z : (Bool × Fin x') × Fin w → F) (y : Bool × Grid x' w → F) : GroupRing :=
  cond b (indic (z = fun q => y (q.1.1, q.1.2, q.2))) (S.G h ![fun q => y (false, q), fun q => z ((false, q.1), q.2),
    fun q => z ((true, q.1), q.2), fun q => y (true, q)])

variable (S : ImpImp2 D i p x' w s)

lemma andSupported_mul_add_mul [Nonempty ι] (hs : w ≤ s) (c : Fin (x' + 1)) (b : Bool)
    {z : (ι → F) → Option (Bool × Fin c) × Fin w → F} {y : (ι → F) → Bool × Grid x' w → F} (hz : ∀ k, Unary (z · k))
    (hy : ∀ k, Unary (y · k)) : AndSupportedBetweenAddOneAnd D i ((2 * x' + 3) * s) fun u => sumCondOne S c b (z u) (y u) := by
  have k : ∀ (v : Fin 4) (e : Bool), AndSupportedBetweenAddOneAnd D i s fun u : ι ⊕ Grid (x' + 1 - c) w → F =>
      S.P c v (fun k => z (fun j => u (.inl j)) (none, k)) (fun q => y (fun j => u (.inl j)) (e, q))
        (fun q => z (fun j => u (.inl j)) (some (e, q.1), q.2)) fun q => u (.inr q) := fun v e =>
    S.nonemptyFinAdd c v (fun _ => (hz _).eq_gt_eq_gt2 _) (fun _ => (hy _).eq_gt_eq_gt2 _) (fun _ => (hz _).eq_gt_eq_gt2 _) fun _ => .aux45 _
  refine ((k (cond b 1 0) false).mul (k (cond b 2 3) true)).aux16.mono ?_ fun _ => rfl
  have : (x' + 1 - c) * w ≤ (x' + 1) * s := Nat.mul_le_mul (Nat.sub_le ..) hs
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

lemma andSupported_mul_add_mul_eq_gt_condIndic (hs : w ≤ s) (h b : Bool) {z : (ι → F) → (Bool × Fin x') × Fin w → F}
    {y : (ι → F) → Bool × Grid x' w → F} (hz : ∀ k, Unary (z · k)) (hy : ∀ k, Unary (y · k)) :
    AndSupportedBetweenAddOneAnd D i ((2 * x' + 3) * s) fun u => condIndicEq S h b (z u) (y u) := by
  cases b
  · refine (S.andSupported_eq_gt h fun v k => ?_).mono (by nlinarith) fun _ => rfl
    fin_cases v
    exacts [hy _, hz _, hz _, hy _]
  · refine (AndSupportedBetweenAddOneAnd.andSupported_eq_gt_indic (card_eq_gt_indic_eq hz fun _ => hy _)).mono ?_ fun _ => rfl
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (2 * x') hs]

lemma eq_gt_none_eq {A B : Type} [Fintype A] [Fintype B] (H : (B → F) → (A × B → F) → (A × B → F) → GroupRing) :
    ∑ z : Option (Bool × A) × B → F, H (fun k => z (none, k)) (fun q => z (some (false, q.1), q.2))
      (fun q => z (some (true, q.1), q.2)) = ∑ θ, ∑ f₀, ∑ f₁, H θ f₀ f₁ := by
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun z => (fun k => z (none, k), fun q => z (some (false, q.1), q.2),
    fun q => z (some (true, q.1), q.2)), fun u q => q.1.elim (u.1 q.2) fun a => cond a.1 u.2.2 u.2.1 (a.2, q.2),
    fun z => funext ?_, fun _ => rfl⟩ _ _ fun _ => rfl
  rintro ⟨_ | ⟨_ | _, a⟩, k⟩ <;> rfl

lemma sum_prod_sumCond_eq (c : Fin (x' + 1)) (y : Bool × Bool × Grid x' w → F) :
    ∑ z, ∏ b, sumCondOne S c b z (fun q => y (b, q)) = hat S.P c (eqGtFalse y) := by
  rw [hat, ← eq_gt_none_eq]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.prod_bool, mul_comm, sumCondOne, sumCondOne, Fintype.sum_mul_sum]
  refine sum_congr rfl fun t₀ _ => sum_congr rfl fun t₁ _ => ?_
  simp only [eqGtFalse, cond, Matrix.cons_val]
  ring

lemma sum_prod_condIndic_eq (h : Bool) (y : Bool × Bool × Grid x' w → F) :
    ∑ z, ∏ b, condIndicEq S h b z (fun q => y (b, q)) = S.G h (eqGtFalse y) := by
  simp only [Fintype.prod_bool, condIndicEq, cond, sum_indic_eq_mul_eq2]
  rfl

lemma sum_eq_sum8 {A B : Type} [Fintype A] [Fintype B] (H : A → A → B → B → GroupRing) :
    ∑ a, ∑ a', ∑ b, ∑ b', H a a' b b' = ∑ b, ∑ b', ∑ a, ∑ a', H a a' b b' := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun u => (u.2.2.1, u.2.2.2, u.1, u.2.1), fun u => (u.2.2.1, u.2.2.2, u.1, u.2.1),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

lemma cutOutInWeight_bool_grid_eq_gt_one_add (P : ImpImpImp x' w) (c : Fin (x' + 1)) : CutOutInWeight (fun q : Bool × Bool × Grid x' w => q.2.1)
    (w + 2 * ((x' + 1 - c) * w)) fun y => hat P c (eqGtFalse y) := by
  refine ((cutOutInWeight_add_card_eq fun θ => cutOutInWeight_add_card_eq fun t₀ => cutOutInWeight_add_card_eq fun t₁ =>
    (cutOutInWeight_zero_eq_gt_eq_gt_eq (fun q => (false, false, q)) (fun q => (true, false, q)) false (fun _ => rfl) (fun _ => rfl)
      fun X₀ X₁ => ∑ f, P c 0 θ X₀ f t₀ * P c 1 θ X₁ f t₁).mul
    (cutOutInWeight_zero_eq_gt_eq_gt_eq (fun q => (true, true, q)) (fun q => (false, true, q)) true (fun _ => rfl) (fun _ => rfl)
      fun X₂ X₃ => ∑ f, P c 2 θ X₂ f t₁ * P c 3 θ X₃ f t₀)).mono (le_of_eq ?_)).congr fun y => ?_
  · simp [Nat.cast_sub c.2.le]; ring
  · refine sum_congr rfl fun θ _ => (sum_eq_sum8 _).trans ?_
    simp only [Fintype.sum_mul_sum, mul_assoc]
    rfl

lemma cutOutInWeight_bool_grid_eq (G : (Fin 4 → Grid x' w → F) → GroupRing) : CutOutInWeight (fun q : Bool × Bool × Grid x' w => q.2.1) (2 * (x' * w))
    fun y => G (eqGtFalse y) :=
  (cutOutInWeight_card_eq_gt (fun q : Bool × Grid x' w => (q.1, false, q.2)) false (fun _ => rfl) fun u =>
    cutOutInWeight_zero_eq_gt_eq_gt_eq (fun q => (true, true, q)) (fun q => (false, true, q)) true (fun _ => rfl) (fun _ => rfl)
      fun X₂ X₃ => G ![fun q => u (false, q), fun q => u (true, q), X₂, X₃]).mono (by simp)

section
variable (e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1)) (e' : Bool × Fin x' ↪ Fin (2 * x + 1))

def elimEqGtElimEqNone : Fin (x' + 1) ⊕ Bool → Bool ⊕ Fin (2 * x + 1) → F :=
  Sum.elim (fun c => elimEqGtIndicEq none (e c)) fun h => elimEqGtIndicEq (some h) e'
lemma elimEq_inl_eq_mul (c) : wt (elimEqGtElimEqNone e e' (.inl c)) = 2 * c + 1 := by
  simp [elimEqGtElimEqNone, elimEq_eq_elimEq_add none (e c).injective, elimEq_none_eq_zero]
lemma elimEq_injective : (elimEqGtElimEqNone e e').Injective := by
  rintro (c | h) (c' | h') k
  · have := (elimEq_inl_eq_mul e e' c).symm.trans ((congrArg wt k).trans (elimEq_inl_eq_mul e e' c'))
    exact congrArg _ (Fin.ext (by omega))
  · cases eq595 k
  · cases eq595 k
  · cases eq595 k; rfl

def indicPredMulZeroElimEq (b : Bool) (a : Bool ⊕ Fin (2 * x + 1) → F) (θ : (Bool ⊕ Fin (2 * x + 1)) × Fin w → F)
    (y : Bool × Grid x' w → F) : GroupRing :=
  indic (Pred25 a θ) * zero4 (elimEqGtElimEqNone e e') a
    (Sum.elim (fun c => sumCondOne S c b (inrOneLemma (e c) θ) y) fun h => condIndicEq S h b (inrOneLemma e' θ) y)

lemma sum_prod_indicPred_elimEq_eq_gt_eq (m) (y : Bool × Bool × Grid x' w → F) :
    ∑ θ, ∏ b, indicPredMulZeroElimEq S e e' b (elimEqGtElimEqNone e e' m) θ (fun q => y (b, q)) =
      m.elim (hat S.P · (eqGtFalse y)) (S.G · (eqGtFalse y)) := by
  simp only [indicPredMulZeroElimEq, zero_maskOne_eq (elimEq_injective e e'), prod_mul_distrib, prod_indic_eq_indic, forall_const]
  rcases m with c | h
  · exact (sum_indic_pred_elimEq none (e c).injective fun z => ∏ b, sumCondOne S c b z fun q => y (b, q)).trans (sum_prod_sumCond_eq ..)
  · exact (sum_indic_pred_elimEq (some h) e'.injective fun z => ∏ b, condIndicEq S h b z fun q => y (b, q)).trans (sum_prod_condIndic_eq ..)

lemma pred_and_exists_eq {b a θ y} (h : indicPredMulZeroElimEq S e e' b a θ y ≠ 0) : Pred25 a θ ∧ ∃ m, a = elimEqGtElimEqNone e e' m :=
  ⟨aux517 (left_ne_zero_of_mul h), eq_maskOne (right_ne_zero_of_mul h)⟩
lemma eq_elimEq2 {a} {y : Bool × Bool × Grid x' w → F}
    (h : ∑ θ, ∏ b, indicPredMulZeroElimEq S e e' b a θ (fun q => y (b, q)) ≠ 0) : ∃ m, a = elimEqGtElimEqNone e e' m :=
  let ⟨_, _, k⟩ := exists_ne_zero_of_sum_ne_zero h
  (pred_and_exists_eq S e e' (fun q => k (prod_eq_zero (mem_univ false) q))).2
end

include S in
theorem existsBool_mul_add_pow (hx : x' ≤ x) (hs : w ≤ s) : ExistsBoolImpBoolFin D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have e := fun c : Fin (x' + 1) => (Function.Embedding.nonempty_of_card_le (α := Option (Bool × Fin c))
    (β := Fin (2 * x + 1)) (by simp; omega)).some
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin x') (β := Fin (2 * x + 1)) (by simp; omega)
  have eq44 : ∀ b, AndSupportedBetweenAddOneAnd D i (1000 * (x + 2) ^ 2 * (s + 1)) fun u : (_ ⊕ _) ⊕ _ → F => indicPredMulZeroElimEq S e e' b
      (fun j => u (.inl (.inl j))) (fun q => u (.inl (.inr q))) fun q => u (.inr q) := fun b => by
    refine ((andSupported_add_card_mul (fun _ => .aux45 _) fun _ => .aux45 _).mul (andSupported_card_mul_card (s := (2 * x' + 3) * s) (fun _ => .aux45 _)
      ?_)).mono ?_ fun _ => rfl
    · rintro (c | h) <;> simp only [Sum.elim_inl, Sum.elim_inr]
      exacts [andSupported_mul_add_mul S hs c b (fun _ => .aux45 _) fun _ => .aux45 _,
        andSupported_mul_add_mul_eq_gt_condIndic S hs h b (fun _ => .aux45 _) fun _ => .aux45 _]
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
      calc _ ≤ (2 + (2 * x + 1)) * s +
            ((x + 1 + 2) * (x + 1 + 2 + 11 + 10 * (2 + (2 * x + 1) + (2 * x + 3) * s)) + 11) := by gcongr
        _ ≤ _ := by nlinarith [Nat.zero_le (x * s), Nat.zero_le (x * x * s), Nat.zero_le (x * x)]
  refine ⟨_, fun b => (eq44 b).1, fun b => (eq44 b).2, fun b a θ y h => ?_, fun y => ?_, fun a => ?_⟩
  · obtain ⟨h1, m, rfl⟩ := pred_and_exists_eq S e e' (a := a) (θ := θ) h
    refine ⟨fun j k q => h1 (j, k) (.inl q), ?_⟩
    rcases m with c | h
    exacts [(elimEq_none_eq_zero _).trans_le zero_le_one, (elimEq_some_eq_one ..).le]
  · have := S.fn103 (eqGtFalse y)
    convert this using 1
    · simp [eqGtFalse, funext_iff]
    · funext t
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [sum_eq_sum_maskOne (elimEq_injective e e') fun a h => eq_elimEq2 S e e' (right_ne_zero_of_mul h)]
      simp only [sum_prod_indicPred_elimEq_eq_gt_eq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      simp only [elimEqGtElimEqNone, Sum.elim_inl, Sum.elim_inr, inlEq_elimEq_iff_eq, sum_indic_eq_sum]
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases q : ∃ m, a = elimEqGtElimEqNone e e' m
    swap
    · exact CutOutInWeight.trivObj.congr fun y => by_contra fun k => q (eq_elimEq2 S e e' k)
    obtain ⟨c | h, rfl⟩ := q
    · refine ((cutOutInWeight_bool_grid_eq_gt_one_add S.P c).mono (le_of_eq ?_)).congr fun y => sum_prod_indicPred_elimEq_eq_gt_eq ..
      rw [elimEq_inl_eq_mul, show fn94 (elimEqGtElimEqNone e e' (.inl c)) = 0 from elimEq_none_eq_zero _]
      push_cast; ring
    · refine ((cutOutInWeight_bool_grid_eq (S.G h)).mono ?_).congr fun y => sum_prod_indicPred_elimEq_eq_gt_eq ..
      have h1 : fn94 (elimEqGtElimEqNone e e' (.inr h)) = 1 := elimEq_some_eq_one ..
      have h2 : wt (elimEqGtElimEqNone e e' (.inr h)) = _ := elimEq_eq_elimEq_add _ e'.injective
      have h3 : (x' : ℝ) * w ≤ x * w := by gcongr
      rw [h2, elimEq_some_eq_one, h1]
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      push_cast
      nlinarith [w.cast_nonneg (α := ℝ)]

end
end CoreLib.Counting.boolImpGrid
