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
variable [Val] {D i x w s : ℕ} {p : AbbrevTriEq} {ι : Type}

def falseEqGt (y : Bool → Grid x w → F) (t : Bool × Grid x w → F) : Fin 4 → Grid x w → F :=
  ![y false, fun q => t (false, q), y true, fun q => t (true, q)]

def condEqGt (S : ImpImp2 D i p x w s) (c : Fin (x + 1)) (b : Bool) (θ : Unit × Fin w → F) (y : Grid x w → F)
    (f₁ : Grid c w → F) (t₁ : Grid (x + 1 - c) w → F) (t : Bool × Grid x w → F) : GroupRing :=
  cond b (S.P c 2 (fun k => θ ((), k)) y f₁ t₁) (∑ f₀, ∑ t₀, S.P c 0 (fun k => θ ((), k)) y f₀ t₀ *
    S.P c 1 (fun k => θ ((), k)) (fun q => t (false, q)) f₀ t₁ *
    S.P c 3 (fun k => θ ((), k)) (fun q => t (true, q)) f₁ t₀)

def condIndicEqGtFalse (S : ImpImp2 D i p x w s) (h b : Bool) (z y : Grid x w → F) (t : Bool × Grid x w → F) : GroupRing :=
  cond b (indic (z = y)) (S.G h ![y, fun q => t (false, q), z, fun q => t (true, q)])

variable (S : ImpImp2 D i p x w s)

lemma andSupported_add_mul_eq [Nonempty ι] (hs : w ≤ s) (c : Fin (x + 1)) (b : Bool) {θ : (ι → F) → Unit × Fin w → F}
    {y : (ι → F) → Grid x w → F} {f₁ : (ι → F) → Grid c w → F} {t₁ : (ι → F) → Grid (x + 1 - c) w → F}
    {t : (ι → F) → Bool × Grid x w → F} (hθ : ∀ k, Unary (θ · k)) (hy : ∀ k, Unary (y · k)) (hf : ∀ k, Unary (f₁ · k))
    (ht₁ : ∀ k, Unary (t₁ · k)) (ht : ∀ k, Unary (t · k)) :
    AndSupportedBetweenAddOneAnd D i ((x + 4) * s) fun u => condEqGt S c b (θ u) (y u) (f₁ u) (t₁ u) (t u) := by
  cases b
  swap
  · exact (S.nonemptyFinAdd c 2 (fun _ => hθ _) hy hf ht₁).mono (by nlinarith) fun _ => rfl
  let κ := (ι ⊕ Grid c w) ⊕ Grid (x + 1 - c) w
  let r : ι → κ := fun j => .inl (.inl j)
  have v0 : ∀ q : Grid c w, Unary fun u : κ → F => u (.inl (.inr q)) := fun _ => .aux45 _
  have v1 : ∀ q : Grid (x + 1 - c) w, Unary fun u : κ → F => u (.inr q) := fun _ => .aux45 _
  refine (((S.nonemptyFinAdd c 0 (fun k => (hθ ((), k)).eq_gt_eq_gt2 r) (fun k => (hy k).eq_gt_eq_gt2 r) v0 v1).mul
    (S.nonemptyFinAdd c 1 (fun k => (hθ ((), k)).eq_gt_eq_gt2 r) (fun k => (ht (false, k)).eq_gt_eq_gt2 r) v0 fun k => (ht₁ k).eq_gt_eq_gt2 r)).mul
    (S.nonemptyFinAdd c 3 (fun k => (hθ ((), k)).eq_gt_eq_gt2 r) (fun k => (ht (true, k)).eq_gt_eq_gt2 r) (fun k => (hf k).eq_gt_eq_gt2 r)
      v1)).aux16.aux16.mono ?_ fun _ => rfl
  have : (c + (x + 1 - c)) * w ≤ (x + 1) * s := Nat.mul_le_mul (by omega) hs
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

lemma andSupported_add_mul_eq_gt_condIndic (hs : w ≤ s) (h b : Bool) {z y : (ι → F) → Grid x w → F} {t : (ι → F) → Bool × Grid x w → F}
    (hz : ∀ k, Unary (z · k)) (hy : ∀ k, Unary (y · k)) (ht : ∀ k, Unary (t · k)) :
    AndSupportedBetweenAddOneAnd D i ((x + 4) * s) fun u => condIndicEqGtFalse S h b (z u) (y u) (t u) := by
  cases b
  · refine (S.andSupported_eq_gt h fun v k => ?_).mono (by nlinarith) fun _ => rfl
    fin_cases v
    exacts [hy _, ht _, hz _, ht _]
  · refine (AndSupportedBetweenAddOneAnd.andSupported_eq_gt_indic (card_eq_gt_indic_eq hz hy)).mono ?_ fun _ => rfl
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left x hs]

lemma sum_prod_condEq_eq (c : Fin (x + 1)) (y : Bool → Grid x w → F) (t : Bool × Grid x w → F) :
    ∑ θ, ∑ f₁, ∑ t₁, ∏ b, condEqGt S c b θ (y b) f₁ t₁ t = hat S.P c (falseEqGt y t) := by
  refine Fintype.sum_equiv ((Equiv.uniqueProd (Fin w) Unit).arrowCongr (.refl F)) _ _ fun θ => ?_
  simp only [Fintype.prod_bool, condEqGt, cond, mul_sum]
  refine Eq.trans (sum_congr rfl fun f₁ _ => sum_comm.trans (sum_congr rfl fun f₀ _ => sum_comm)) (sum_comm.trans ?_)
  refine sum_congr rfl fun f₀ _ => sum_congr rfl fun f₁ _ => sum_congr rfl fun t₀ _ => sum_congr rfl fun t₁ _ => ?_
  exact (mul_assoc ..).symm.trans (congrArg (· * _) (mul_comm ..))

lemma sum_prod_condIndic_eq_falseEq (h : Bool) (y : Bool → Grid x w → F) (t : Bool × Grid x w → F) :
    ∑ z, ∏ b, condIndicEqGtFalse S h b z (y b) t = S.G h (falseEqGt y t) := by
  simp only [Fintype.prod_bool, condIndicEqGtFalse, cond, sum_indic_eq_mul_eq2]
  rfl

def eqEq6 (c : Fin (x + 1)) (h : Bool) : Fin (x + 2) := cond h ⟨c, by omega⟩ ⟨x + 1 - c, by omega⟩
def indicEqEqOne (c : Fin (x + 1)) (q : Bool × Fin (x + 2)) : F := indic (eqEq6 c q.1 = q.2)
def StructOneEq (m : Bool × Fin (x + 2) → F) (σ : Struct49 x w → F) : Prop := ∀ q : Struct49 x w, m (q.1, q.2.1) = 0 → σ q = 0
def trueEqEqTrue (c : Fin (x + 1)) (q : Grid c w) : Struct49 x w := (true, ⟨eqEq6 c true, q⟩)
def falseEqEqFalse (c : Fin (x + 1)) (q : Grid (x + 1 - c) w) : Struct49 x w := (false, ⟨eqEq6 c false, q⟩)

lemma sum_eq_gt (c : Fin (x + 1)) (H : (Grid c w → F) → (Grid (x + 1 - c) w → F) → GroupRing) :
    ∑ σ : Struct49 x w → F, indic (StructOneEq (indicEqEqOne c) σ) * H (fun q => σ (trueEqEqTrue c q)) (fun q => σ (falseEqEqFalse c q)) =
      ∑ f, ∑ t, H f t := by
  have inj : (Sum.elim (trueEqEqTrue c) (falseEqEqFalse c) : _ → Struct49 x w).Injective := by
    rintro (q | q) (q' | q') h
    · cases eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2; rfl
    · cases (Prod.mk.inj h).1
    · cases (Prod.mk.inj h).1
    · cases eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2; rfl
  have := indic_not_exists_eq 0 _ inj fun u => H (fun q => u (.inl q)) fun q => u (.inr q)
  rw [sum_eq_eq] at this
  refine Eq.trans (sum_congr rfl fun σ _ => congrArg (· * _) (indic_eq_indic (forall_congr' ?_))) this
  rintro ⟨h, c', q⟩
  refine imp_congr_left (indic_eq_zero_iff.trans (not_congr ⟨fun e => ?_, ?_⟩))
  · dsimp only at e
    subst e
    cases h
    exacts [⟨.inr q, rfl⟩, ⟨.inl q, rfl⟩]
  · rintro ⟨k | k, e⟩ <;> cases e <;> rfl
lemma indic_structOne_zero_mul (r : GroupRing) : ∑ σ : Struct49 x w → F, indic (StructOneEq 0 σ) * r = r := by
  simp only [StructOneEq, Pi.zero_apply, forall_const, ← funext_iff, sum_indic_eq_mul_eq2]
lemma card_struct_le_mul_add_mul_add : card (Struct49 x w) ≤ 2 * ((x + 2) * ((x + 2) * w)) := by
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ _ fun c _ => Nat.mul_le_mul_right w c.2.le).trans_eq (by simp))

def elimEqGtElimNone : Fin (x + 1) ⊕ Bool → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F :=
  Sum.elim (fun c => Sum.elim (elimEqGtIndicEq none fun _ : Unit => Fin.last x) (indicEqEqOne c))
    fun h => Sum.elim (elimEqGtIndicEq (some h) Fin.castSucc) 0
lemma eq_and_eq16 {A B : Type} {a a' : A → F} {b b' : B → F} (h : Sum.elim a b = Sum.elim a' b') : a = a' ∧ b = b' :=
  ⟨funext fun j => congrFun h (.inl j), funext fun j => congrFun h (.inr j)⟩
lemma elimEq_eq_injective2 : (elimEqGtElimNone (x := x)).Injective := by
  rintro (c | h) (c' | h') k
  · have := indic_eq_one_iff3.1 ((congrFun (eq_and_eq16 k).2 (true, eqEq6 c true)).symm.trans (indic_eq_one rfl))
    exact congrArg _ (Fin.ext (congrArg Fin.val this).symm)
  · cases eq595 (eq_and_eq16 k).1
  · cases eq595 (eq_and_eq16 k).1
  · cases eq595 (eq_and_eq16 k).1; rfl

def indicPredEq (b : Bool) (u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F) (θ : (Bool ⊕ Fin (x + 1)) × Fin w → F)
    (y : Grid x w → F) (σ : Struct49 x w → F) (t : Bool × Grid x w → F) : GroupRing :=
  indic (Pred25 (fun j => u (.inl j)) θ) * indic (StructOneEq (fun j => u (.inr j)) σ) * zero4 elimEqGtElimNone u
    (Sum.elim (fun c => condEqGt S c b (inrOneLemma (fun _ => Fin.last x) θ) y (fun q => σ (trueEqEqTrue c q)) (fun q => σ (falseEqEqFalse c q)) t)
      fun h => condIndicEqGtFalse S h b (inrOneLemma Fin.castSucc θ) y t)

lemma pred_eq_gt_inl_and_structOne_eq {b u θ y σ t} (h : indicPredEq S b u θ y σ t ≠ 0) :
    Pred25 (fun j => u (.inl j)) θ ∧ StructOneEq (fun j => u (.inr j)) σ ∧ ∃ m, u = elimEqGtElimNone m :=
  ⟨aux517 (left_ne_zero_of_mul (left_ne_zero_of_mul h)), aux517 (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    eq_maskOne (right_ne_zero_of_mul h)⟩

variable (y : Bool → Grid x w → F) (σ : Bool → Struct49 x w → F) (t : Bool × Grid x w → F)
lemma sum_prod_indicPred_elimEq_inl_eq_prod (c) : ∑ θ, ∏ b, indicPredEq S b (elimEqGtElimNone (.inl c)) θ (y b) (σ b) t =
    (∏ b, indic (StructOneEq (indicEqEqOne c) (σ b))) *
      ∑ θ, ∏ b, condEqGt S c b θ (y b) (fun q => σ b (trueEqEqTrue c q)) (fun q => σ b (falseEqEqFalse c q)) t := by
  rw [← sum_indic_pred_elimEq (R := Fin (x + 1)) none (e := fun _ : Unit => Fin.last x) fun _ _ _ => rfl, mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  simp only [indicPredEq, zero_maskOne_eq elimEq_eq_injective2, prod_mul_distrib, prod_indic_eq_indic (X := Bool) fun _ => Pred25 _ θ, forall_const]
  exact (mul_assoc ..).trans (mul_left_comm ..)
lemma sum_prod_indicPred_elimEq_inr_eq_prod (h) : ∑ θ, ∏ b, indicPredEq S b (elimEqGtElimNone (.inr h)) θ (y b) (σ b) t =
    (∏ b, indic (StructOneEq 0 (σ b))) * S.G h (falseEqGt y t) := by
  rw [← sum_prod_condIndic_eq_falseEq, ← sum_indic_pred_elimEq (some h) (Fin.castSucc_injective x), mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  simp only [indicPredEq, zero_maskOne_eq elimEq_eq_injective2, prod_mul_distrib, prod_indic_eq_indic (X := Bool) fun _ => Pred25 _ θ, forall_const]
  exact (mul_assoc ..).trans (mul_left_comm ..)

lemma sum_prod_indicPred_elimEq (m) : ∑ θ, ∑ σ, ∏ b, indicPredEq S b (elimEqGtElimNone m) θ (y b) σ t =
    m.elim (hat S.P · (falseEqGt y t)) (S.G · (falseEqGt y t)) := by
  rw [sum_comm]
  rcases m with c | h
  · simp only [sum_prod_indicPred_elimEq_inl_eq_prod S y (fun _ => _), prod_indic_eq_indic, forall_const]
    rw [sum_eq_gt c fun f₁ t₁ => ∑ θ, ∏ b, condEqGt S c b θ (y b) f₁ t₁ t, Sum.elim_inl, ← sum_prod_condEq_eq]
    exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  · simp only [sum_prod_indicPred_elimEq_inr_eq_prod S y (fun _ => _), prod_indic_eq_indic, forall_const, indic_structOne_zero_mul, Sum.elim_inr]

abbrev elimEqGt22 (x w : ℕ) (h : Bool) : Bool × (Grid x w ⊕ Struct49 x w) ⊕ Bool × Grid x w → Bool :=
  Sum.elim (fun q => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h) fun q => q.1 == h

lemma cutOutInWeight_elimEq_zero_eq (h : Bool) (m : Bool × Fin (x + 2) → F) :
    CutOutInWeight (elimEqGt22 x w h) 0 fun Y => ∏ b, indic (StructOneEq m fun q => Y (.inl (b, .inr q))) :=
  ((CutOutInWeight.aux5 fun b => CutOutInWeight.aux5 fun q : Struct49 x w => cutOutInWeight_zero_eq_gt (fun _ : Unit => .inl (b, .inr q)) _ (fun _ => rfl)
    fun u => indic (m (q.1, q.2.1) = 0 → u () = 0)).mono (by simp)).congr fun Y => by simp only [prod_indic_eq_indic, StructOneEq]

lemma cutOutInWeight_elimEq_add_one (h : Bool) (c : Fin (x + 1)) : CutOutInWeight (elimEqGt22 x w h) ((x + 1 - eqEq6 c h) * w + w) fun Y =>
    ∑ θ, ∏ b, condEqGt S c b θ (fun q => Y (.inl (b, .inl q))) (fun q => Y (.inl (b, .inr (trueEqEqTrue c q))))
      (fun q => Y (.inl (b, .inr (falseEqEqFalse c q)))) fun q => Y (.inr q) := by
  refine (cutOutInWeight_add_card_eq (b := (x + 1 - eqEq6 c h) * w) fun θ => ?_).mono (by simp)
  let P := fun v => S.P c v fun k => θ ((), k)
  have x2 := cutOutInWeight_zero_eq_gt2 (sd := elimEqGt22 x w h) (fun q => .inl (true, .inl q)) (fun q => .inl (true, .inr (trueEqEqTrue c q)))
    (fun q => .inl (true, .inr (falseEqEqFalse c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (P 2)
  cases h
  · have x3 := fun f₀ => cutOutInWeight_zero_eq_gt_eq_gt_eq (sd := elimEqGt22 x w false) (fun q => .inr (false, q))
      (fun q => .inl (false, .inr (falseEqEqFalse c q))) true (fun _ => rfl) (fun _ => rfl) fun X t₁ => P 1 X f₀ t₁
    have x4 := fun f₀ => cutOutInWeight_zero_eq_gt2 (sd := elimEqGt22 x w false) (fun q => .inl (false, .inl q))
      (fun q => .inr (true, q)) (fun q => .inl (false, .inr (trueEqEqTrue c q))) false (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun X₀ X₃ f₁ => ∑ t₀, P 0 X₀ f₀ t₀ * P 3 X₃ f₁ t₀
    refine ((x2.mul (cutOutInWeight_add_card_eq fun f₀ => (x3 f₀).mul (x4 f₀))).mono (le_of_eq ?_)).congr fun Y => ?_
    · simp [eqEq6, Nat.cast_sub c.2.le]
    · refine (Fintype.prod_bool _).trans (congrArg₂ _ rfl (sum_congr rfl fun f₀ _ => ?_))
      rw [mul_sum]
      exact sum_congr rfl fun t₀ _ => (mul_assoc ..).trans (mul_left_comm ..)
  · have x5 := fun t₀ => cutOutInWeight_zero_eq_gt_eq_gt_eq (sd := elimEqGt22 x w true) (fun q => .inr (true, q))
      (fun q => .inl (false, .inr (trueEqEqTrue c q))) true (fun _ => rfl) (fun _ => rfl) fun X f₁ => P 3 X f₁ t₀
    have x6 := fun t₀ => cutOutInWeight_zero_eq_gt2 (sd := elimEqGt22 x w true) (fun q => .inl (false, .inl q))
      (fun q => .inr (false, q)) (fun q => .inl (false, .inr (falseEqEqFalse c q))) false (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun X₀ X₁ t₁ => ∑ f₀, P 0 X₀ f₀ t₀ * P 1 X₁ f₀ t₁
    refine ((x2.mul (cutOutInWeight_add_card_eq fun t₀ => (x6 t₀).mul (x5 t₀))).mono (le_of_eq ?_)).congr fun Y => ?_
    · simp [eqEq6, Nat.cast_sub c.2.le]
    · exact (Fintype.prod_bool _).trans (congrArg₂ _ rfl (sum_comm.trans (sum_congr rfl fun t₀ _ => (sum_mul ..).symm)))

lemma cutOutInWeight_elimEq_mul_eq (h : Bool) (G : (Fin 4 → Grid x w → F) → GroupRing) : CutOutInWeight (elimEqGt22 x w h) (x * w) fun Y =>
    G (falseEqGt (fun b q => Y (.inl (b, .inl q))) fun q => Y (.inr q)) := by
  have k := fun (T : (Grid x w → F) → (Bool × Grid x w → F) → (Grid x w → F) → GroupRing) =>
    (cutOutInWeight_card_eq_gt (sd := elimEqGt22 x w h) (fun q => .inr (h, q)) true (fun _ => by simp) fun u =>
      cutOutInWeight_zero_eq_gt_eq_gt_eq (fun q : Bool × Grid x w => .inl (q.1, .inl q.2)) (fun q => .inr (!h, q)) false (fun _ => rfl)
        (fun _ => by simp) (T u)).mono (b' := x * w) (by simp)
  cases h
  · exact k fun u y v => G ![fun q => y (false, q), u, fun q => y (true, q), v]
  · exact k fun u y v => G ![fun q => y (false, q), v, fun q => y (true, q), u]

lemma andSupported_mul_add_pow [Nonempty ι] (hs : w ≤ s) (b : Bool) {u : (ι → F) → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F}
    {θ : (ι → F) → (Bool ⊕ Fin (x + 1)) × Fin w → F} {y : (ι → F) → Grid x w → F} {σ : (ι → F) → Struct49 x w → F}
    {t : (ι → F) → Bool × Grid x w → F} (hu : ∀ k, Unary (u · k)) (hθ : ∀ k, Unary (θ · k)) (hy : ∀ k, Unary (y · k))
    (hσ : ∀ k, Unary (σ · k)) (ht : ∀ k, Unary (t · k)) :
    AndSupportedBetweenAddOneAnd D i (1000 * (x + 2) ^ 2 * (s + 1)) fun z => indicPredEq S b (u z) (θ z) (y z) (σ z) (t z) := by
  refine (((andSupported_add_card_mul (fun j => hu (.inl j)) hθ).mul (AndSupportedBetweenAddOneAnd.andSupported_eq_gt_indic (card_mul_eq_gt fun q : Struct49 x w =>
    one_eq_gt_indic (hu (.inr (q.1, q.2.1))) (hσ q) (hσ q) fun a b _ => a = 0 → b = 0))).mul
    (andSupported_card_mul_card (s := (x + 4) * s) hu ?_)).mono ?_ fun _ => rfl
  · rintro (c | h) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [andSupported_add_mul_eq S hs c b (fun _ => hθ _) hy (fun _ => hσ _) (fun _ => hσ _) ht,
      andSupported_add_mul_eq_gt_condIndic S hs h b (fun _ => hθ _) hy ht]
  · have h1 := (card_struct_le_mul_add_mul_add (x := x) (w := w)).trans (by gcongr : _ ≤ 2 * ((x + 2) * ((x + 2) * s)))
    have h2 := Nat.mul_le_mul_left (2 + (x + 1)) hs
    generalize card (Struct49 x w) = n at h1 ⊢
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.zero_le (x * s), Nat.zero_le (x * x * s), Nat.zero_le (x * x)]

lemma eq_gt_indicEq_le (c : Fin (x + 1)) (h : Bool) : wt (fun c' => indicEqEqOne c (h, c')) ≤ 1 := by
  simp [wt, indicEqEqOne, indic_eq_one_iff3, filter_eq]

private lemma condEq_true_eq_gt {c θ y f₁ t₁ t} :
    condEqGt S c true θ y f₁ t₁ t = S.P c 2 (fun k => θ ((), k)) y f₁ t₁ := (rfl)
private lemma condIndic_true_eq_indic {h z y t} : condIndicEqGtFalse S h true z y t = indic (z = y) := (rfl)
private lemma indicPred_true_eq_indicPred {u θ y σ t t'} : indicPredEq S true u θ y σ t = indicPredEq S true u θ y σ t' := by
  simp only [indicPredEq, condEq_true_eq_gt, condIndic_true_eq_indic]

include S in
theorem existsBool_mul_add_pow_mul_add_one (hs : w ≤ s) : ExistsBoolImp2 D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have eq44 := fun b => andSupported_mul_add_pow S hs b (ι := (_ ⊕ _) ⊕ (_ ⊕ _) ⊕ _) (u := fun z j => z (.inl (.inl j)))
    (θ := fun z j => z (.inl (.inr j))) (y := fun z j => z (.inr (.inl (.inl j))))
    (σ := fun z j => z (.inr (.inl (.inr j)))) (t := fun z j => z (.inr (.inr j))) (fun _ => .aux45 _) (fun _ => .aux45 _)
    (fun _ => .aux45 _) (fun _ => .aux45 _) fun _ => .aux45 _
  refine ⟨_, fun b => (eq44 b).1, fun b => (eq44 b).2, fun u y t t' => ?_, fun b a m θ y σ t h => ?_, fun y t => ?_,
    fun h a m => ?_⟩
  · exact indicPred_true_eq_indicPred S
  · obtain ⟨h1, h2, n, e⟩ := pred_eq_gt_inl_and_structOne_eq S (u := Sum.elim a m) (θ := θ) (σ := σ) h
    refine ⟨fun j k q => h1 (j, k) (.inl q), fun h c k => h2 (h, ⟨c, k⟩), ?_⟩
    rcases n with c | h <;> obtain ⟨rfl, rfl⟩ := eq_and_eq16 e
    · simp [eq_gt_indicEq_le, elimEq_none_eq_zero, elimEq_eq_elimEq_add none fun (_ _ : Unit) _ => rfl]
    · refine ⟨fun _ => by simp [wt], ?_⟩
      simp [elimEq_eq_elimEq_add _ (Fin.castSucc_injective x), elimEq_some_eq_one]
  · have := S.fn103 (falseEqGt y t)
    convert this using 1
    · simp [falseEqGt, funext_iff]
    · funext st
      simp only [Sum.elim_inl, Sum.elim_inr, mul_sum (s := univ (α := Bool × Fin (x + 2) → F))]
      refine (sum_eq_eq fun u => indic (InlEqIndic (fun j => u (.inl j)) st) *
        ∑ θ, ∑ σ, ∏ b, indicPredEq S b u θ (y b) σ t).symm.trans ?_
      rw [sum_eq_sum_maskOne elimEq_eq_injective2 fun u h => ?_]
      · simp only [sum_prod_indicPred_elimEq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        simp only [elimEqGtElimNone, Sum.elim_inl, Sum.elim_inr, inlEq_elimEq_iff_eq, sum_indic_eq_sum]
      · obtain ⟨θ, -, k⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
        obtain ⟨σ, -, k⟩ := exists_ne_zero_of_sum_ne_zero k
        exact (pred_eq_gt_inl_and_structOne_eq S fun q => k (prod_eq_zero (mem_univ false) q)).2.2
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases q : ∃ n, Sum.elim a m = elimEqGtElimNone n
    swap
    · refine CutOutInWeight.trivObj.congr fun Y => by_contra fun k => q ?_
      obtain ⟨θ, -, k⟩ := exists_ne_zero_of_sum_ne_zero k
      exact (pred_eq_gt_inl_and_structOne_eq S fun q => k (prod_eq_zero (mem_univ false) q)).2.2
    obtain ⟨c | h', e⟩ := q <;> obtain ⟨rfl, rfl⟩ := eq_and_eq16 e
    · refine (((cutOutInWeight_elimEq_zero_eq h _).mul (cutOutInWeight_elimEq_add_one S h c)).mono (le_of_eq ?_)).congr fun Y => sum_prod_indicPred_elimEq_inl_eq_prod S ..
      simp only [indicEqEqOne, indic_eq_one_iff3, sum_ite_eq, mem_univ, ite_true]
      ring
    · refine (((cutOutInWeight_elimEq_zero_eq h _).mul (cutOutInWeight_elimEq_mul_eq h (S.G h'))).mono ?_).congr fun Y => sum_prod_indicPred_elimEq_inr_eq_prod S ..
      simp

end
end CoreLib.Counting.boolImpGrid
