module

public import Arithmetic.CoreLib.Networks.Loc2

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSAux2
variable {P H M B : Type} {X : P → Type} [Fintype P] [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M]

omit [Fintype P] [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
def Eq9 (S : Finset P) (c : ∀ p, X p → M) (x : ∀ p, X p) : Prop := ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

theorem defSum_eq_gt_indic_insert_mul_le (F : Flat) (y : P → Plane) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M) {S : Finset P} (hS : S.Nonempty)
    (hT : ∀ x, T x ≠ 0 → Eq9 S c x) (q : P) :
    F.val (defSumLogStruct (fun x => indic (Eq9 (insert q S) c x) * T x) y) ≤
      F.val (defSumLogStruct T y) + (mul6 (y '' (insert q S : Finset P)) - mul6 (y '' S)) * Real.log (Fintype.card M) := by
  classical
  rw [← eq_eq_mul F, ← eq_eq_mul F]
  refine le_trans (F.eq52 (ExistsImpEq.sub' (fun v x => (x, c v x)) fun x => ?_) y) (F.defSum_eq_gt_mem T y S hS c hT q)
  by_cases h0 : T x = 0
  · simp [h0]
  have h : Eq9 (insert q S) c x ↔ ∀ u ∈ S, c u (x u) = c q (x q) := by
    refine ⟨fun h u hu => h u (mem_insert_of_mem hu) q (mem_insert_self ..), fun h u hu v fn94 => ?_⟩
    have key : ∀ w ∈ insert q S, c w (x w) = c q (x q) := fun w hw => by
      rcases mem_insert.1 hw with rfl | hw
      exacts [rfl, h w hw]
    rw [key u hu, key v fn94]
  simp only [indic_eq_indic h, indic_eq_one_zero2, ite_mul, one_mul, zero_mul]

theorem defSum_eq_gt_indic (F : Flat) (y : P → Plane) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M) {S : Finset P}
    (hS : S.Nonempty) (hT : ∀ x, T x ≠ 0 → Eq9 S c x) (R : Finset P) :
    F.val (defSumLogStruct (fun x => indic (Eq9 (R ∪ S) c x) * T x) y) ≤
      F.val (defSumLogStruct T y) + (mul6 (y '' (R ∪ S : Finset P)) - mul6 (y '' S)) * Real.log (Fintype.card M) := by
  induction R using Finset.induction_on with
  | empty =>
    have e : (fun x => indic (Eq9 (∅ ∪ S) c x) * T x) = T := funext fun x => by
      by_cases h0 : T x = 0
      · simp [h0]
      · rw [empty_union, indic_eq_one (hT x h0), one_mul]
    rw [e, empty_union, sub_self, zero_mul, add_zero]
  | insert q R _ ih =>
    have h := defSum_eq_gt_indic_insert_mul_le F y (fun x => indic (Eq9 (R ∪ S) c x) * T x) c (hS.mono subset_union_right)
      (fun x hx => aux303 (left_ne_zero_of_mul hx)) q
    have e : (fun x => indic (Eq9 (insert q R ∪ S) c x) * T x) =
        fun x => indic (Eq9 (insert q (R ∪ S)) c x) * (indic (Eq9 (R ∪ S) c x) * T x) := funext fun x => by
      rw [← mul_assoc, ← indic_and_eq_indic_mul_indic, insert_union]
      congr 1
      exact indic_eq_indic ⟨fun h => ⟨h, fun u hu v fn94 => h u (mem_insert_of_mem hu) v (mem_insert_of_mem fn94)⟩, And.left⟩
    rw [e, insert_union]
    linarith

theorem defSum_eq_gt_indic_mem_mul_le (F : Flat) (y : P → Plane) (T : (∀ p, X p) → ℚ) (c : B → ∀ p, X p → M) {S S' : B → Finset P}
    (hS : ∀ b, (S b).Nonempty) (h6 : ∀ b, S b ⊆ S' b) (hT : ∀ x, T x ≠ 0 → ∀ b, Eq9 (S b) (c b) x)
    (β : Finset B) :
    F.val (defSumLogStruct (fun x => indic (∀ b ∈ β, Eq9 (S' b) (c b) x) * T x) y) ≤
      F.val (defSumLogStruct T y) + (∑ b ∈ β, (mul6 (y '' S' b) - mul6 (y '' S b))) * Real.log (Fintype.card M) := by
  classical
  induction β using Finset.induction_on with
  | empty => simp
  | insert b β hb ih =>
    have h := defSum_eq_gt_indic F y (fun x => indic (∀ b ∈ β, Eq9 (S' b) (c b) x) * T x) (c b) (hS b)
      (fun x hx => hT x (right_ne_zero_of_mul hx) b) (S' b)
    rw [union_eq_left.2 (h6 b)] at h
    simp only [forall_mem_insert, indic_and_eq_indic_mul_indic, mul_assoc, sum_insert hb]
    linarith

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem aux106 [Fintype H] {w : H → ℚ} {f : ∀ p, H → X p → ℚ} {c : ∀ p, X p → M} {S : Finset P} {ζ : H → M}
    (hf : ∀ u ∈ S, ∀ h x, f u h x ≠ 0 → c u x = ζ h) (x : ∀ p, X p) (hx : Pred56 w f x ≠ 0) : Eq9 S c x := by
  obtain ⟨h, -, hh⟩ := exists_ne_zero_of_sum_ne_zero hx
  have key : ∀ u ∈ S, c u (x u) = ζ h := fun u hu =>
    hf u hu h _ (prod_ne_zero_iff.1 (right_ne_zero_of_mul hh) u (mem_univ u))
  exact fun u hu v fn94 => (key u hu).trans (key v fn94).symm

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem pred_eq_gt_mul [Fintype H] (w : H → ℚ) {f : ∀ p, H → X p → ℚ} {c : B → ∀ p, X p → M} {S S' : B → Finset P}
    {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty) (h6 : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) (x : ∀ p, X p) :
    Pred56 w (fun p h x => f p h x * indic (∀ b, p ∈ S' b → c b p x = ζ b h)) x =
      indic (∀ b, Eq9 (S' b) (c b) x) * Pred56 w f x := by
  simp only [Pred56, mul_sum, prod_mul_distrib, prod_indic_eq_indic]
  refine sum_congr rfl fun h _ => ?_
  by_cases h0 : ∏ p, f p h (x p) = 0
  · simp [h0]
  have key : (∀ p b, p ∈ S' b → c b p (x p) = ζ b h) ↔ ∀ b, Eq9 (S' b) (c b) x := by
    refine ⟨fun k b u hu v fn94 => (k u b hu).trans (k v b fn94).symm, fun k p b hp => ?_⟩
    obtain ⟨u, hu⟩ := hS b
    exact (k b p hp u (h6 b hu)).trans (hf b u hu h _ (prod_ne_zero_iff.1 h0 u (mem_univ u)))
  rw [indic_eq_indic key]
  ring

theorem defSum_pred_eq_gt [Fintype H] [Fintype B] (F : Flat) (y : P → Plane) (w : H → ℚ) {f : ∀ p, H → X p → ℚ}
    (c : B → ∀ p, X p → M) {S S' : B → Finset P} (ζ : B → H → M) (hS : ∀ b, (S b).Nonempty)
    (h6 : ∀ b, S b ⊆ S' b) (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) :
    F.val (defSumLogStruct (Pred56 w fun p h x => f p h x * indic (∀ b, p ∈ S' b → c b p x = ζ b h)) y) ≤
      F.val (defSumLogStruct (Pred56 w f) y) + (∑ b, (mul6 (y '' S' b) - mul6 (y '' S b))) * Real.log (Fintype.card M) := by
  have h := defSum_eq_gt_indic_mem_mul_le F y (Pred56 w f) c hS h6 (fun x hx b => aux106 (hf b) x hx) univ
  simp only [mem_univ, forall_true_left] at h
  rwa [funext (pred_eq_gt_mul w hS h6 hf)]

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem pred_ne_zero [Fintype H] {w : H → ℚ} {f : ∀ p, H → X p → ℚ} {c : B → ∀ p, X p → M}
    {S S' : B → Finset P} {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty) (h6 : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h)
    (h0 : (Pred56 w fun p h x => f p h x * indic (∀ b, p ∈ S' b → c b p x = ζ b h)) ≠ 0) : Pred56 w f ≠ 0 := fun h =>
  h0 (funext fun x => by rw [pred_eq_gt_mul w hS h6 hf, h]; simp)

end CoreLib.Networks.NSAux2
