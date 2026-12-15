module

public import Arithmetic.CoreLib.Counting.FinAddBool

@[expose] public section

namespace CoreLib.Counting.NSBoolImpGrid
open Finset NSExistsFinsetLe Classical
open W (F)
open Comp (Unary)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {γ : ℝ} {J finAbbrevEq T : Type} [Fintype J] [Fintype finAbbrevEq] [Fintype T]
  (A : boolImpGrid x w) (fn205 : finAddBool J finAbbrevEq T x w) (c : J → Bool ⊕ finAbbrevEq → F)

abbrev boolGridBoolGridDef (J finAbbrevEq : Type) (x w : ℕ) := J × ((Bool ⊕ finAbbrevEq) ⊕ Grid x w) ⊕ Bool × J × Grid x w
def CutOutInWeightElimBool : Prop := ∀ h a m,
  CutOutInWeight (Sum.elim (fun q : Bool × (Grid x w ⊕ Struct49 x w) => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h)
          fun q : Bool × Grid x w => q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))
def mul2 (x w : ℕ) (α : J × boolFinMul (x + 1) → F) : ℝ :=
  (x + 2) * w * wt (fun r : J × Bool × Bool => α (r.1, .inl r.2)) - wt α * w / 4
def FinAddBool2 (γ : ℝ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ finAbbrevEq) → F), one8 (fun j k => c (j, k)) →
  ∀ α : J × boolFinMul (x + 1) → F, CutOutInWeight (fun r : J × Grid κ w => decide (c (r.1, .inl false) = 1))
    (wt (fun j => c (j, .inl true)) * (κ.1 * w / 2 + 2 * w) + γ + mul2 x w α)
    fun z => ∑ y, indic (∀ j, y (j, .inl (.inl true)) = α j) * (fn205 κ (Sum.elim (Sum.elim c z) y) * eqGt12 y)
def Core (m : J → eqAddAbbrevEqAdd x → F) (α : fn298 x → J × boolFinMul (x + 1) → F) (z : boolGridBoolGridDef J finAbbrevEq x w → F) : GroupRing :=
  ∑ σ : J × Struct49 x w → F, (∑ θ : J → eq_add x × Fin w → F, indic (∀ j, θ j = θ (eq14 c j)) *
    fn257 A c (fun j k => z (.inl (j, .inr k))) (fun j q => z (.inr (q.1, j, q.2))) (fun j => Sum.elim (m j) (θ j))
      fun j q => σ (j, q)) *
    ∏ κ, ∑ Y, indic (∀ j, Y (j, .inl (.inl true)) = α κ j) * (translate fn205 c m (fun j q => σ (j, q)) κ Y * eqGt12 Y)

lemma cutOutInWeight_mul_eq_gt {Λ : Type} (sd : Λ → Bool) (r : Bool × Grid x w → Λ) : CutOutInWeight sd (x * w) fun z => indicFalseEq fun q => z (r q) :=
  ((CutOutInWeight.aux5 fun k => (CutOutInWeight.eqGt17 (sd := sd) (r (false, k)) (r (true, k))).mono (b' := 1)
    (by split_ifs <;> norm_num)).mono (by simp)).congr fun z => (prod_indic_eq_indic _).symm

def eqGtEq2 (h : Bool) : boolGridBoolGridDef J finAbbrevEq x w ⊕ J × Struct49 x w → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun q => q.1 == h) fun q => decide (c q.1 (.inl false) = 1) && q.2.1 == h
def fn71 (h : Bool) (m : eqAddAbbrevEqAdd x → F) (w : ℕ) : ℝ :=
  x * w - (∑ c : Fin (x + 2), if m (.inr (h, c)) = 1 then (c.1 * w : ℝ) else 0) / 2 + w
def elimEqGtInrEq (m : J → eqAddAbbrevEqAdd x → F) (z : boolGridBoolGridDef J finAbbrevEq x w ⊕ J × Struct49 x w → F) (j : J) (θ : eq_add x × Fin w → F) : GroupRing :=
  eq12 A (c j) (Sum.elim (m j) θ) (fun q => z (.inr (j, q))) (fun k => z (.inl (.inl (j, .inr k))))
    fun q => z (.inl (.inr (q.1, j, q.2)))

variable {A fn205 c} {π : J → J} {m : J → eqAddAbbrevEqAdd x → F}
lemma cutOutInWeight_eqGt_eq_gt (h : Bool) {j : J} (a : c j (.inl true) ≠ 1) (z : m j = 0) :
    CutOutInWeight (eqGtEq2 c h) (fn71 h (m j) w) fun y => ∑ θ, elimEqGtInrEq A c m y j θ := by
  refine (((CutOutInWeight.aux5 fun q => CutOutInWeight.loc2 (T := fun y => indic (y (.inr (j, q)) = 0)) _ fun y y' e => by
    rw [e _ rfl]).mul (cutOutInWeight_mul_eq_gt (eqGtEq2 c h) fun q => .inl (.inr (q.1, j, q.2)))).mono
    (by simp [fn71, z])).congr fun y => ?_
  have e : ∀ θ : eq_add x × Fin w → F, Sum.elim (0 : eqAddAbbrevEqAdd x → F) θ = 0 ↔ θ = 0 := by simp [funext_iff]
  simp only [elimEqGtInrEq, eq12, a, z, ite_false, e, ← indic_mul_indic_eq_indic_and, mul_assoc, sum_indic_eq_mul_eq2, prod_indic_eq_indic,
    funext_iff (g := (0 : Struct49 x w → F)), Pi.zero_apply]

lemma cutOutInWeight_eqGt_add_eq (h0 : Eq17 A) (h2 : CutOutInWeightElimBool A) (h : Bool) {j j' : J} (k : c j (.inl true) = 1 ∧ c j (.inl false) = 1 ∧
    c j' (.inl true) = 1 ∧ c j' (.inl false) ≠ 1) (e : m j = m j') :
    CutOutInWeight (eqGtEq2 c h) (fn71 h (m j) w + fn71 h (m j') w) fun y => ∑ θ, elimEqGtInrEq A c m y j θ * elimEqGtInrEq A c m y j' θ := by
  refine ((((h2 h (m j ∘ .inl) (m j ∘ .inr)).eq_gt_eq_gt2 (arg4 := eqGtEq2 c h) (Sum.elim (fun p => p.2.elim
    (fun i => .inl (.inl (cond p.1 j' j, .inr i))) fun q => .inr (cond p.1 j' j, q))
    fun q => .inl (.inr (q.1, j, q.2))) (by rintro (⟨_ | _, _ | _⟩ | _) <;> simp [eqGtEq2, k])).mul
    (cutOutInWeight_mul_eq_gt (eqGtEq2 c h) fun q => .inl (.inr (q.1, j', q.2)))).mono
    (by simp only [fn71, ← e, Function.comp_def]; linarith)).congr fun y => ?_
  simp only [elimEqGtInrEq, eq12, k, ite_true, ite_false, ← e, Sum.elim_comp_inl_inr, Fintype.prod_bool, sum_mul, ← mul_assoc,
    mul_comm (A true _) (A false _)]
  refine sum_congr rfl fun θ _ => ?_
  rw [h0 _ _ _ fun q => y (.inl (.inr (q.1, j, q.2)))]
  congr 5 <;> ext (_ | _) <;> rfl

lemma cutOutInWeight_eqGt_one_eq (h3 : FinAddBool2 fn205 γ) (h : Bool) (κ : fn298 x) (v : one8 fun j k => elimCondOne c (fun j => m j (.inr κ)) (j, k))
    (α : J × boolFinMul (x + 1) → F) : CutOutInWeight (eqGtEq2 c h)
      (if κ.1 = h then wt (fun j => m j (.inr κ)) * (κ.2.1 * w / 2 + 2 * w) + γ + mul2 x w α else 0)
      fun y => ∑ Y, indic (∀ j, Y (j, .inl (.inl true)) = α j) * (translate fn205 c m (fun j q => y (.inr (j, q))) κ Y * eqGt12 Y) := by
  split_ifs with e
  · exact (h3 κ.2 _ v α).eq_gt_eq_gt2 (arg4 := eqGtEq2 c h) (fun p => .inr (p.1, κ.1, ⟨κ.2, p.2⟩)) fun p => by
      simp [eqGtEq2, e, elimCondOne]
  · refine CutOutInWeight.loc2 false fun y y' o => ?_
    have : ∀ q : J × Grid κ.2 w, y (.inr (q.1, κ.1, ⟨κ.2, q.2⟩)) = y' (.inr (q.1, κ.1, ⟨κ.2, q.2⟩)) := fun q =>
      o _ (by simp [eqGtEq2, e])
    simp only [translate, this]

lemma sum_add_sum_fin (h : Bool) (z : ∀ j, wt (fun κ => m j (.inr (h, κ))) ≤ 1) :
    ∑ j, fn71 h (m j) w + ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w / 2 + 2 * w) ≤
      card J * (x * w) + 3 * card J * w := by
  have mulPow2 : ∑ κ, wt (fun j => m j (.inr (h, κ))) ≤ card J := by
    rw [← sum_eq_sum_eq_gt fun j κ => m j (.inr (h, κ))]
    simpa using sum_le_sum fun j (_ : j ∈ univ) => z j
  have cardFinPowLePow : ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w) =
      ∑ j, ∑ κ : Fin (x + 2), if m j (.inr (h, κ)) = 1 then (κ.1 * w : ℝ) else 0 := by
    rw [sum_comm]; simp only [wt, ← sum_filter, sum_const, nsmul_eq_mul]
  rify at mulPow2
  simp only [fn71, mul_add, sum_add_distrib, sum_sub_distrib, ← mul_div_assoc, ← sum_div, ← sum_mul, cardFinPowLePow, sum_const,
    card_univ, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right mulPow2 w.cast_nonneg]

lemma cutOutInWeight_elim_eq_gt (h0 : Eq17 A) (h2 : CutOutInWeightElimBool A) (h3 : FinAddBool2 fn205 γ) (v : one8 c) (z : ∀ j, NeOneImp (c j (.inl true)) (m j))
    (e : ∀ j, m j = m (eq14 c j)) (α : fn298 x → J × boolFinMul (x + 1) → F) (h : Bool) :
    CutOutInWeight (Sum.elim (fun _ => false) fun q : Bool × J × Grid x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, mul2 x w (α (h, κ))) (Core A fn205 c m α) := by
  have hi := eqAnd c v
  have one : ∀ j : {j // Struct41 c j}, CutOutInWeight (eqGtEq2 c h)
      (fn71 h (m j) w + if eq14 c j = j then 0 else fn71 h (m (eq14 c j)) w)
      fun y => ∑ θ, elimEqGtInrEq A c m y j θ * if eq14 c j = j then 1 else elimEqGtInrEq A c m y (eq14 c j) θ := fun ⟨j, a⟩ => by
    by_cases n : eq14 c j = j
    · simpa only [n, ite_true, add_zero, mul_one] using cutOutInWeight_eqGt_eq_gt h (inl_true_ne_one hi n) ((z j).1 (inl_true_ne_one hi n))
    · simpa only [n, ite_false] using cutOutInWeight_eqGt_add_eq h0 h2 h (inl_true_eq_one_and_inl_false hi n a) (e j)
  refine ((CutOutInWeight.aux16 _ ((CutOutInWeight.aux5 one).mul (CutOutInWeight.aux5 fun κ =>
    cutOutInWeight_eqGt_one_eq h3 h κ (eq_of_one_eq2 (L := Unit) hi z e κ).1 (α κ)))).mono ?_).congr fun y => sum_congr rfl fun σ _ => ?_
  · have := sum_add_sum_fin (w := w) h fun j => (z j).2.1 h
    rw [← sum_pair (eq_and_eq_imp hi) fun j => fn71 h (m j) w, Fintype.sum_prod_type_right]
    simp only [sum_ite_eq', mem_univ, ite_true, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  · rw [← eq35 (eq_and_eq_imp hi) fun j θ => elimEqGtInrEq A c m (Sum.elim y σ) j θ]
    rfl

end
end CoreLib.Counting.NSBoolImpGrid
