module

public import Arithmetic.CoreLib.Networks.Paired
public import Arithmetic.CoreLib.Networks.TendstoEqGtMulExpMulDiv
public import Arithmetic.CoreLib.Networks.EqGtInlPredEqGt

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSAbsInlEq
variable {A B A' B' P : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype P] (F : Flat) (s G : ℝ)

private theorem eqEq_mul_eq_gt (t : LabelledNetwork B) (u : LabelledNetwork A) (t' : LabelledNetwork B') (u' : LabelledNetwork A') (k : B → A → ℚ) (k' : B' → A' → ℚ)
    (z) : (eqEqEq s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).T z =
      (∑ β, ∑ α, k β α * t.T β (fun l => z (.inl (.inl l))) * u.T α fun l => z (.inr (.inl l))) *
        ∑ β, ∑ α, k' β α * t'.T β (fun l => z (.inl (.inr l))) * u'.T α fun l => z (.inr (.inr l)) := by
  refine Eq.symm ((sum_mul_sum ..).trans ((Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun β _ => ?_)))
  refine (sum_mul_sum ..).trans ((Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun α _ => ?_))
  exact (mul_mul_mul_comm ..).trans (congrArg (· * _) (mul_mul_mul_comm ..))

private theorem eqEq_mul_eq_gt_inl_add_eq (t : LabelledNetwork B) (u : LabelledNetwork A) (t' : LabelledNetwork B') (u' : LabelledNetwork A') (K) (z) :
    (eqEqEq s (t.mul t') (u.mul u') K).fn149 z =
      (t.fn149 (fun l => z (.inl (.inl l))) + u.fn149 fun l => z (.inr (.inl l))) +
        (t'.fn149 (fun l => z (.inl (.inr l))) + u'.fn149 fun l => z (.inr (.inr l))) :=
  (eqEq_eq_add_eq ..).trans ((congrArg₂ (· + ·) (LabelledNetwork.mul_eq_gt_inl_add_eq_gt ..) (LabelledNetwork.mul_eq_gt_inl_add_eq_gt ..)).trans (add_add_add_comm ..))

private theorem eqEq_mul_eqEq_eq (t : LabelledNetwork B) (u : LabelledNetwork A) (t' : LabelledNetwork B') (u' : LabelledNetwork A') (k k') (z) :
    ((eqEqEq s t u k).mul (eqEqEq s t' u' k')).fn149 z =
      (t.fn149 (fun l => z (.inl (.inl l))) + u.fn149 fun l => z (.inl (.inr l))) +
        (t'.fn149 (fun l => z (.inr (.inl l))) + u'.fn149 fun l => z (.inr (.inr l))) :=
  (NS2.mul_eq_gt_inl_add_eq_gt ..).trans (congrArg₂ (· + ·) (eqEq_eq_add_eq ..) (eqEq_eq_add_eq ..))

theorem eqEq_mul_eq_gt_one_mul_eq (t : LabelledNetwork B) (u : LabelledNetwork A) (t' : LabelledNetwork B') (u' : LabelledNetwork A') (k : B → A → ℚ) (k' : B' → A' → ℚ) :
    (eqEqEq s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).ex F G =
      (eqEqEq s t u k).ex F G * (eqEqEq s t' u' k').ex F G := by
  rw [← Network.mul_eq_mul7]
  refine Network.eq236 F G ?_ ?_
  · refine Network.Eq16.aux299 (Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl _) => id | .inr (.inr _) => id)
      (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | (l | l)) <;> rfl
    · rw [prod_const_one, one_mul]
      exact eqEq_mul_eq_gt s t u t' u' k k' z
    · rw [eqEq_mul_eq_gt_inl_add_eq, eqEq_mul_eqEq_eq]
      rfl
  · refine Network.Eq16.aux299 (Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl _) => id | .inr (.inr _) => id)
      (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | (l | l)) <;> rfl
    · rw [prod_const_one, one_mul]
      exact Eq.symm ((eqEq_mul_eq_gt ..).trans rfl)
    · rw [eqEq_mul_eq_gt_inl_add_eq, eqEq_mul_eqEq_eq]
      rfl

theorem exp_sub_mul_log [Nonempty A] [Nonempty B] : Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) * Real.exp (-(s * Real.log (Fintype.card B)) / G) := by
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_add, neg_add, add_div, Real.exp_add]

theorem paired_eq_zero [IsEmpty A] (t u : LabelledNetwork A) : (paired s t u).ex F G = 0 :=
  Network.eq_zero77 F G (funext fun _ => Fintype.sum_empty _)

theorem paired_eq_paired3 (t u : LabelledNetwork A) :
    paired s t u = (eqEqEq s t u fun β α => fn126 (β = α)).up (-(s * Real.log (Fintype.card A))) := rfl

theorem eqGt_eq_eqEq_eq {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → LabelledNetwork A) (a : ι → LabelledNetwork A) (m : Matrix κ ι ℚ) :
    eqGt20 s b a m = (eqEqEq s (LabelledNetwork.fn170 b) (LabelledNetwork.fn170 a) fun β α => fn126 (β.2 = α.2) * m β.1 α.1).up
      (-(s * Real.log (Fintype.card A))) :=
  congrArg (fun k => (eqEqEq s (LabelledNetwork.fn170 b) (LabelledNetwork.fn170 a) k).up _) (funext₂ fun _ _ => zero_eq_mul3 _)

theorem paired_mul_eq_paired_mul_paired (t u : LabelledNetwork A) (t' u' : LabelledNetwork B) :
    (paired s (t.mul t') (u.mul u')).ex F G = (paired s t u).ex F G * (paired s t' u').ex F G := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [paired_eq_zero, paired_eq_zero, zero_mul]
  rcases isEmpty_or_nonempty B with hB | hB
  · rw [paired_eq_zero, paired_eq_zero F s G t', mul_zero]
  simp only [paired_eq_paired3, Network.eq_exp_div_mul, exp_sub_mul_log, Prod.ext_iff, and_eq_mul]
  rw [eqEq_mul_eq_gt_one_mul_eq F s G t u t' u' (fun β α => fn126 (β = α)) fun β α => fn126 (β = α), mul_mul_mul_comm]

theorem piProd_eq_prod (Y : P → Network) : (NS2.piProd Y).ex F G = ∏ p, (Y p).ex F G := by
  by_cases h : ∀ p, (Y p).T ≠ 0
  · simp only [Network.eq_exp_div F G (NS2.piProd_ne_zero h), Network.eq_exp_div F G (h _), NS2.piProd_eq_sum F Y h, sum_div,
      Real.exp_sum]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    rw [prod_eq_zero (mem_univ p) (Network.eq_zero77 F G (not_not.1 hp))]
    exact Network.eq_zero77 F G (funext fun z => prod_eq_zero (mem_univ p) (congrFun (not_not.1 hp) _))

variable [DecidableEq P] {𝒜 ℬ : P → Type} [∀ p, Fintype (𝒜 p)] [∀ p, Fintype (ℬ p)]
  (t : ∀ p, LabelledNetwork (ℬ p)) (u : ∀ p, LabelledNetwork (𝒜 p)) (k : ∀ p, ℬ p → 𝒜 p → ℚ)

private theorem eqEq_piProd_eq_gt (z) : (eqEqEq s (LabelledNetwork.piProd t) (LabelledNetwork.piProd u) fun β α => ∏ p, k p (β p) (α p)).T z =
    ∏ p, ∑ β, ∑ α, k p β α * (t p).T β (fun l => z (.inl ⟨p, l⟩)) * (u p).T α fun l => z (.inr ⟨p, l⟩) := by
  refine Eq.symm ((Fintype.prod_sum _).trans (sum_congr rfl fun β _ => (Fintype.prod_sum _).trans
    (sum_congr rfl fun α _ => ?_)))
  exact prod_mul_distrib.trans (congrArg (· * _) prod_mul_distrib)

private theorem eqEq_piProd_eq_sum (K) (z) : (eqEqEq s (LabelledNetwork.piProd t) (LabelledNetwork.piProd u) K).fn149 z =
    ∑ p, ((t p).fn149 (fun l => z (.inl ⟨p, l⟩)) + (u p).fn149 fun l => z (.inr ⟨p, l⟩)) :=
  (eqEq_eq_add_eq ..).trans ((congrArg₂ (· + ·) (LabelledNetwork.piProd_eq_sum_eq_gt ..) (LabelledNetwork.piProd_eq_sum_eq_gt ..)).trans sum_add_distrib.symm)

omit [DecidableEq P] in
private theorem piProd_eq_gt_eqEq_eq_sum_eq (z) : (NS2.piProd fun p => eqEqEq s (t p) (u p) (k p)).fn149 z =
    ∑ p, ((t p).fn149 (fun l => z ⟨p, .inl l⟩) + (u p).fn149 fun l => z ⟨p, .inr l⟩) :=
  (NS2.piProd_eq_sum_eq_gt ..).trans (sum_congr rfl fun _ _ => eqEq_eq_add_eq ..)

theorem eqEq_piProd_eq_gt_prod_eq_prod : (eqEqEq s (LabelledNetwork.piProd t) (LabelledNetwork.piProd u) fun β α => ∏ p, k p (β p) (α p)).ex F G =
    ∏ p, (eqEqEq s (t p) (u p) (k p)).ex F G := by
  rw [← piProd_eq_prod]
  refine Network.eq236 F G ?_ ?_
  · refine Network.Eq16.aux299 (fun | ⟨p, .inl l⟩ => .inl ⟨p, l⟩ | ⟨p, .inr l⟩ => .inr ⟨p, l⟩) ?_ (fun _ _ => 1)
      (fun | ⟨_, .inl _⟩ => id | ⟨_, .inr _⟩ => id) (fun z => ?_) fun z _ => ?_
    · rintro ⟨p, l | l⟩ <;> rfl
    · rw [prod_const_one, one_mul]
      exact eqEq_piProd_eq_gt s t u k z
    · rw [eqEq_piProd_eq_sum, piProd_eq_gt_eqEq_eq_sum_eq]
      rfl
  · refine Network.Eq16.aux299 (fun | .inl ⟨p, l⟩ => ⟨p, .inl l⟩ | .inr ⟨p, l⟩ => ⟨p, .inr l⟩) ?_ (fun _ _ => 1)
      (fun | .inl ⟨_, _⟩ => id | .inr ⟨_, _⟩ => id) (fun z => ?_) fun z _ => ?_
    · rintro (l | l) <;> rfl
    · rw [prod_const_one, one_mul]
      exact Eq.symm ((eqEq_piProd_eq_gt ..).trans rfl)
    · rw [eqEq_piProd_eq_sum, piProd_eq_gt_eqEq_eq_sum_eq]
      rfl

theorem exp_sub_mul_log_card_div_eq (h : ∀ p, Nonempty (𝒜 p)) : Real.exp (-(s * Real.log (Fintype.card (∀ p, 𝒜 p))) / G) =
    ∏ p, Real.exp (-(s * Real.log (Fintype.card (𝒜 p))) / G) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun _ _ => Nat.cast_ne_zero.2 Fintype.card_ne_zero, mul_sum,
    ← sum_neg_distrib, sum_div, Real.exp_sum]

theorem paired_piProd_eq_prod_paired (t u : ∀ p, LabelledNetwork (𝒜 p)) :
    (paired s (LabelledNetwork.piProd t) (LabelledNetwork.piProd u)).ex F G = ∏ p, (paired s (t p) (u p)).ex F G := by
  by_cases h : ∀ p, Nonempty (𝒜 p)
  · simp only [paired_eq_paired3, Network.eq_exp_div_mul, exp_sub_mul_log_card_div_eq s G h, funext_iff, eq_prod, prod_mul_distrib]
    rw [eqEq_piProd_eq_gt_prod_eq_prod F s G t u fun _ β α => fn126 (β = α)]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    have := not_nonempty_iff.1 hp
    have : IsEmpty (∀ p, 𝒜 p) := ⟨fun ω => this.elim (ω p)⟩
    rw [paired_eq_zero, prod_eq_zero (mem_univ p) (paired_eq_zero ..)]

end CoreLib.Networks.NSAbsInlEq
