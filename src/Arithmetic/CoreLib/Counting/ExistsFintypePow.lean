module

public import Arithmetic.CoreLib.Counting.FintypeZeroIsValidImp

@[expose] public section

namespace CoreLib.Counting.NSAux
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace NSCondInvOne
variable {D X Λ C fn286 W : Type} {z : ℕ} (π : D → Equiv.Perm X) (cl : D → Bool → Fin z → Λ) (m : D → X → ℕ)
  (st : X → Λ → Option (Option fn286)) (op : X → C → (Λ → W) → GroupRing)

def condInvOne (k : D) (b : Bool) : Equiv.Perm X := cond b (π k)⁻¹ 1
lemma condInv_eq2 (k : D) (b : Bool) (o : X) : condInvOne π k b (fn37 π k b o) = o := by cases b <;> simp [condInvOne, fn37]
lemma condInv_eq (k : D) (b : Bool) (v : X) : fn37 π k b (condInvOne π k b v) = v := by cases b <;> simp [condInvOne, fn37]

def ltSomeInr (fn286 : Type) (v : X) (i : D × Bool × Fin z) (t : ℕ) : Option (Option (fn286 ⊕ (D × X × Fin z) × Bool)) :=
  if i.2.2 < t then some (some (.inr ((i.1, condInvOne π i.1 i.2.1 v, i.2.2), i.2.1))) else none
def ltEqGt (W : Type) (i : D × Bool × Fin z) (t : ℕ) : (Λ ⊕ D × Bool × Fin z → W) → GroupRing :=
  if i.2.2 < t then fun w => indic (w (.inl (cl i.1 i.2.1 i.2.2)) = w (.inr i)) else 1
def elimEqGtMapInl (v : X) : Λ ⊕ D × Bool × Fin z → Option (Option (fn286 ⊕ (D × X × Fin z) × Bool)) :=
  Sum.elim (fun i => (st v i).map (·.map .inl)) fun i => ltSomeInr π fn286 v i (m i.1 (condInvOne π i.1 i.2.1 v))
def elimEqGt16 (v : X) : C ⊕ D × Bool × Fin z → (Λ ⊕ D × Bool × Fin z → W) → GroupRing :=
  Sum.elim (fun j w => op v j fun i => w (.inl i)) fun i => ltEqGt cl W i (m i.1 (condInvOne π i.1 i.2.1 v))

lemma inr_eq_inr_iff_eq (v i) (t : D × X × Fin z) (b : Bool) : elimEqGtMapInl π m st v i = some (some (.inr (t, b))) ↔
    t.2.2 < m t.1 t.2.1 ∧ (v, i) = (fn37 π t.1 b t.2.1, .inr (t.1, b, t.2.2)) := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => by cases e; simp [elimEqGtMapInl, ltSomeInr, condInv_eq2, h]⟩
  rcases i with i | i
  · simp [elimEqGtMapInl] at h
  · simp only [elimEqGtMapInl, ltSomeInr, Sum.elim_inr] at h
    split_ifs at h with e
    cases h
    exact ⟨e, by simp [condInv_eq]⟩

lemma elimEq_ne_some_inr (t : D × X × Fin z) :
    (∀ b v i, elimEqGtMapInl π m st v i ≠ some (some (.inr (t, b)))) ↔ ¬ t.2.2 < m t.1 t.2.1 :=
  ⟨fun h e => h false _ _ ((inr_eq_inr_iff_eq ..).2 ⟨e, rfl⟩), fun h _ _ _ e => h ((inr_eq_inr_iff_eq ..).1 e).1⟩

lemma exists_bool_fin_elimEq (t : D × X × Fin z) :
    (∀ b, ∃! p : X × (Λ ⊕ D × Bool × Fin z), elimEqGtMapInl π m st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, elimEqGtMapInl π m st v i ≠ some (some (.inr (t, b))) := by
  rw [elimEq_ne_some_inr]
  exact (Classical.em _).imp_left fun h b => ⟨(_, _), (inr_eq_inr_iff_eq ..).2 ⟨h, rfl⟩, fun p hp => ((inr_eq_inr_iff_eq ..).1 hp).2⟩

lemma elimEq_one_eq_some_inl {o : fn286} (h : ∃! p : X × Λ, st p.1 p.2 = some (some o)) :
    ∃! p : X × (Λ ⊕ D × Bool × Fin z), elimEqGtMapInl π m st p.1 p.2 = some (some (.inl o)) := by
  obtain ⟨p, a, b⟩ := h
  refine ⟨(p.1, .inl p.2), by simpa [elimEqGtMapInl] using a, ?_⟩
  rintro ⟨v, i | i⟩ hq
  · cases b (v, i) (by simpa [elimEqGtMapInl] using hq)
    rfl
  · simp [elimEqGtMapInl, ltSomeInr] at hq

variable [Fintype D] [Fintype X] [Fintype Λ] [Fintype C]
lemma sum_o097893_bool_fin : ∑ v, o097893 (fun i : D × Bool × Fin z => i.2.2 < m i.1 (condInvOne π i.1 i.2.1 v)) ≤ 2 * ∑ k, ∑ o, m k o := by
  simp only [o097893_eq_sum_o097893_eq_gt]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun k _ => sum_comm.trans_le (sum_le_card_nsmul _ _ _ fun b _ => ?_)
  rw [← Equiv.sum_comp (condInvOne π k b) fun o => m k o]
  exact sum_le_sum fun v _ => by rw [o097893_eq, Fin.card_filter_val_lt]; exact min_le_right ..

lemma mul_le6 : o097893 (fun p : X × _ => elimEqGtMapInl (z := z) π m st p.1 p.2 ≠ none) +
    o097893 (fun p : X × _ => elimEqGt16 π cl m op p.1 p.2 ≠ 1) ≤
      ∑ v, (o097893 (st v · ≠ none) + o097893 (op v · ≠ 1)) + 4 * ∑ k, ∑ o, m k o := by
  have := sum_o097893_bool_fin (z := z) π m
  refine le_trans ?_ ((Nat.add_le_add_left (add_le_add this this)
    (∑ v, (o097893 (st v · ≠ none) + o097893 (op v · ≠ 1)))).trans (by omega))
  simp only [o097893_eq_sum_o097893_eq_gt (α := X), o097893_eq_o097893_eq_gt_inl_add, ← sum_add_distrib]
  refine sum_le_sum fun v _ => (add_add_add_comm ..).trans_le (add_le_add (add_le_add (o097893_le_o097893 (by simp [elimEqGtMapInl]))
    (o097893_le_o097893 fun j => mt fun e => ?_)) (add_le_add (o097893_le_o097893 (by simp [elimEqGtMapInl, ltSomeInr])) (o097893_le_o097893 fun i h =>
      by_contra fun e => h (ite_eq_right e))))
  simp only [elimEqGt16, Sum.elim_inl, e]
  rfl

lemma o097893_eq_gt_exists : o097893 (fun p : X × _ => ∃ t, elimEqGtMapInl (z := z) π m st p.1 p.2 = some (some (.inr t))) ≤
    2 * ∑ k, ∑ o, m k o := by
  refine le_trans ?_ (sum_o097893_bool_fin (z := z) π m)
  simp only [o097893_eq_sum_o097893_eq_gt (α := X), o097893_eq_o097893_eq_gt_inl_add]
  exact sum_le_sum fun v _ => (add_le_add ((o097893_le_o097893 (by simp [elimEqGtMapInl])).trans_eq o097893_eq_gt_false) le_rfl).trans
    ((zero_add _).trans_le (o097893_le_o097893 (by simp +contextual [elimEqGtMapInl, ltSomeInr])))

variable [Fintype W] [Zero W]
lemma fn256 (x : fn286 → W) (y : D × X × Fin z → W) (v : X) :
    ∑ w, indic (∀ i, IsSaturated (Sum.elim x fun t => y t.1) (elimEqGtMapInl π m st v i) (w i)) * ∏ c, elimEqGt16 π cl m op v c w =
      ∑ w, indic (∀ i, IsSaturated x (st v i) (w i)) * (∏ c, op v c w) *
        indic (∀ k b (j : Fin z), j < m k (condInvOne π k b v) → w (cl k b j) = y (k, condInvOne π k b v, j)) := by
  have e1 : ∀ s w, IsSaturated (Sum.elim x fun t : _ × Bool => y t.1) (Option.map (·.map .inl) s) w ↔ IsSaturated x s w := by
    rintro (_ | _ | t) w <;> rfl
  have e2 : ∀ i t w, IsSaturated (Sum.elim x fun t : _ × Bool => y t.1) (ltSomeInr π fn286 v i t) w ↔
      w = if i.2.2 < t then y (i.1, condInvOne π i.1 i.2.1 v, i.2.2) else 0 := by
    intro i t w
    unfold ltSomeInr
    split_ifs <;> rfl
  rw [sum_eq_eq]
  refine sum_congr rfl fun w _ => ?_
  have h6 : ∀ (g : D × Bool × Fin z → W) (f : _ → GroupRing), ∑ u : _ → W, indic (∀ i, u i = g i) * f u = f g :=
    fun g f => by simp only [← funext_iff, sum_indic_eq_mul_eq2]
  simp only [Sum.forall, elimEqGtMapInl, elimEqGt16, Sum.elim_inl, Sum.elim_inr, e1, e2, ← indic_mul_indic_eq_indic_and, Fintype.prod_sum_type,
    mul_assoc, ← mul_sum, h6]
  refine congrArg _ (congrArg _ ?_)
  rw [indic_eq_indic (q := ∀ i : D × Bool × Fin z, i.2.2 < m i.1 (condInvOne π i.1 i.2.1 v) →
    w (cl i.1 i.2.1 i.2.2) = y (i.1, condInvOne π i.1 i.2.1 v, i.2.2)) (by simp), ← prod_indic_eq_indic]
  refine prod_congr rfl fun i _ => ?_
  unfold ltEqGt
  split_ifs with e <;> simp [e]

lemma indic_fin_not_lt (a : X → Λ → W) :
    ∑ y : D × X × Fin z → W, (indic ((∀ t : D × X × Fin z, ¬ t.2.2 < m t.1 t.2.1 → y t = 0) ∧
      ∀ v k b (j : Fin z), j < m k (condInvOne π k b v) → a v (cl k b j) = y (k, condInvOne π k b v, j)) : GroupRing) =
      indic (∀ k o (j : Fin z), j < m k o → a (fn37 π k false o) (cl k false j) = a (fn37 π k true o) (cl k true j)) := by
  refine sum_indic_eq_indic2 (fun y h k o j hj => ?_) fun h =>
    ⟨fun t => if t.2.2 < m t.1 t.2.1 then a t.2.1 (cl t.1 false t.2.2) else 0, ⟨fun t ht => ite_eq_right ht, ?_⟩,
      fun y hy => funext fun t => ?_⟩
  · have k := fun b => h.2 (fn37 π k b o) k b j (by rwa [condInv_eq2])
    rw [k, k, condInv_eq2, condInv_eq2]
  · rintro v k (_ | _) j hj
    · exact (ite_eq_left hj).symm
    · have := h k _ j hj
      rw [condInv_eq] at this
      exact ((ite_eq_left hj).trans this).symm
  · split_ifs with e
    exacts [(hy.2 t.2.1 t.1 false t.2.2 e).symm, hy.1 t e]

lemma value2 (x : fn286 → W) :
    ∑ a : X → Λ → W, (∏ v, indic (∀ i, IsSaturated x (st v i) (a v i)) * ∏ j, op v j (a v)) *
      indic (∀ k o (j : Fin z), j < m k o → a (fn37 π k false o) (cl k false j) = a (fn37 π k true o) (cl k true j)) =
    ∑ y : D × X × Fin z → W, indic (∀ t, (∀ b v i, elimEqGtMapInl π m st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w, indic (∀ i, IsSaturated (Sum.elim x fun t => y t.1) (elimEqGtMapInl π m st v i) (w i)) *
        ∏ c, elimEqGt16 π cl m op v c w := by
  simp only [fn256, elimEq_ne_some_inr, ← sum_prod_eq_prod, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← indic_fin_not_lt, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib (g := fun v => indic _), prod_indic_eq_indic, mul_left_comm, indic_mul_indic_eq_indic_and]

end NSCondInvOne

lemma pow_mul_sum_le {D X : Type} [Fintype D] [Fintype X] {m : D → X → ℕ} {Ψ : ℝ} {B I : ℕ}
    (h : ∑ k, ∑ o, (m k o : ℝ) ^ 2 ≤ Ψ) (h' : card X * card D * Ψ ≤ (B / 2 ^ I) ^ 2) :
    2 ^ I * ∑ k, ∑ o, m k o ≤ B := by
  have h6 : ((∑ p : D × X, m p.1 p.2 : ℕ) : ℝ) ≤ B / 2 ^ I := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Nat.cast_sum]
    refine sq_sum_le_card_mul_sum_sq.trans (le_trans ?_ h')
    rw [Fintype.sum_prod_type, card_univ, Fintype.card_prod, Nat.cast_mul, mul_comm (card D : ℝ)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [le_div_iff₀' (by positivity), Fintype.sum_prod_type] at h6
  exact_mod_cast h6

lemma Alg.existsFintype_pow {R N : Type} {ν : (R → F) → N} {m S e : ℕ} (h : Alg m S ν) (h1 : m ≤ 2 ^ e) (h2 : S ≤ 2 ^ e) :
    ExistsFintypeImpDecImp e (2 ^ e) ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  exact ⟨I, _, μ, d, (Nat.pow_le_pow_iff_right one_lt_two).1 (a.trans h1), b, @aux523 Val.fn283 _ _ _ _ c h2⟩

end
end CoreLib.Counting.NSAux
