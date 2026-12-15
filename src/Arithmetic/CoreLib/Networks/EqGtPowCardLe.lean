module

public import Arithmetic.CoreLib.Networks.MulPullbackEq

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSAbsInlEq
open LabelledNetwork
variable {A B A' B' ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype ι] [Fintype κ]
  [Fintype ι'] [Fintype κ'] (F : Flat) {s G R : ℝ}

theorem eqEq_pullback_eq_gt (t : LabelledNetwork B) (u : LabelledNetwork A) (φ : B' ≃ B) (ψ : A' ≃ A) (k : B → A → ℚ) :
    (eqEqEq s (t.pullback φ) (u.pullback ψ) fun β α => k (φ β) (ψ α)) = eqEqEq s t u k :=
  eqEq_pullback_eq_eqEq s t u φ ψ fun _ => Fintype.sum_equiv φ _ _ fun _ => Fintype.sum_equiv ψ _ _ fun _ => rfl

section mul
variable (b : κ → LabelledNetwork A) (a : ι → LabelledNetwork A) (m : Matrix κ ι ℚ) (b' : κ' → LabelledNetwork B) (a' : ι' → LabelledNetwork B)
  (m' : Matrix κ' ι' ℚ)

private theorem eqGt_mul_eqGt_eq [Nonempty A] [Nonempty B] : (eqGt20 s b a m).ex F G * (eqGt20 s b' a' m').ex F G =
    Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) * (eqEqEq s (mulPullbackEq b b') (mulPullbackEq a a')
      fun β α => fn126 (β.2 = α.2) * Matrix.kroneckerMap (· * ·) m m' β.1 α.1).ex F G := by
  rw [eqGt_eq_eqEq_eq, eqGt_eq_eqEq_eq, Network.eq_exp_div_mul, Network.eq_exp_div_mul, mul_mul_mul_comm, exp_sub_mul_log, ← eqEq_mul_eq_gt_one_mul_eq,
    ← eqEq_pullback_eq_gt _ _ (Equiv.prodProdProdComm κ κ' A B) (Equiv.prodProdProdComm ι ι' A B)]
  refine congrArg (fun k => _ * (eqEqEq s (mulPullbackEq b b') (mulPullbackEq a a') k).ex F G) (funext₂ fun β α => ?_)
  rw [Prod.ext_iff, and_eq_mul]
  exact mul_mul_mul_comm ..

theorem eqGt_mul_eqGt_le_eqGt_eq_gt [Nonempty A] [Nonempty B] (hG : 0 < G) :
    (eqGt20 s b a m).ex F G * (eqGt20 s b' a' m').ex F G ≤
      (eqGt20 s (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
        (Matrix.kroneckerMap (· * ·) m m')).ex F G := by
  rw [eqGt_mul_eqGt_eq, eqGt_eq_eqEq_eq, Network.eq_exp_div_mul]
  exact mul_le_mul_of_nonneg_left ((eqEq_pred_eqEq (mulPullback_loc_eq_gt b b') (mulPullback_loc_eq_gt a a') _).aux23.le257 F hG)
    (Real.exp_pos _).le

private theorem eqEq_eq_gt_one_mul_le_eqEq {C : Type} [Fintype C] (t : LabelledNetwork C) (k : C → (ι × ι') × A × B → ℚ) (hR : 0 ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) (hG : 0 < G) :
    (eqEqEq s t (fn170 fun p : ι × ι' => (a p.1).mul (a' p.2)) k).ex F G ≤
      (eqEqEq s t (mulPullbackEq a a') k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  refine ((eqEq_pred_eqEq (Loc.aux37 t) (eq_gt_one_mul a a') k).aux23.le257 F hG).trans
    ((eqEq_le_eqEq_unit F s t _ _ _ (mulPullbackEq a a').d (q₀ := .inl none) rfl k hR ?_ hG).trans (mul_le_mul_of_nonneg_right
      ((eqEq_pred_eqEq (Loc.aux37 t) (mulPullback_unit_eq_gt a a') k).aux23.le257 F hG) (Real.exp_pos _).le))
  rintro (l | l)
  exacts [norm_le hR ha l, norm_le hR ha' l]

theorem eqGt_eq_gt_one_mul_eq_gt [Nonempty A] [Nonempty B] (hG : 0 < G) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hb' : ∀ k l, ‖(b' k).d l‖ ≤ R) (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) :
    (eqGt20 s (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
        (Matrix.kroneckerMap (· * ·) m m')).ex F G ≤
      (eqGt20 s b a m).ex F G * (eqGt20 s b' a' m').ex F G * Real.exp (Real.pi * R *
        (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) := by
  rw [eqGt_mul_eqGt_eq, eqGt_eq_eqEq_eq, Network.eq_exp_div_mul, mul_assoc, mul_add, add_comm, add_div, Real.exp_add, ← mul_assoc (Network.ex ..)]
  refine mul_le_mul_of_nonneg_left ((eqEq_eq_gt_one_mul_le_eqEq F a a' _ _ hR ha ha' hG).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)) (Real.exp_pos _).le
  rw [eqEq_eq_eqEq_sub, eqEq_eq_eqEq_sub F G s (mulPullbackEq b b')]
  exact eqEq_eq_gt_one_mul_le_eqEq F b b' _ _ hR hb hb' hG
end mul

theorem eqGt_pow_card_le {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (b : κ → LabelledNetwork A)
    (a : ι → LabelledNetwork A) (m : Matrix κ ι ℚ) : (eqGt20 s b a m).ex F G ^ Fintype.card P ≤
      (eqGt20 s (fun g : P → κ => LabelledNetwork.piProd fun p => b (g p)) (fun f : P → ι => LabelledNetwork.piProd fun p => a (f p))
        (Matrix.of fun g f => ∏ p, m (g p) (f p))).ex F G := by
  by_cases hA : ¬∀ _ : P, Nonempty A
  · obtain ⟨p, hp⟩ := not_forall.1 hA
    have := not_nonempty_iff.1 hp
    rw [Network.eq_zero77 F G (funext fun _ => Fintype.sum_empty _), zero_pow (Fintype.card_pos_iff.2 ⟨p⟩).ne']
    exact Network.zero_le14 ..
  rw [← card_univ, ← prod_const, eqGt_eq_eqEq_eq, eqGt_eq_eqEq_eq, Network.eq_exp_div_mul, Network.eq_exp_div_mul, prod_mul_distrib,
    exp_sub_mul_log_card_div_eq s G (not_not.1 hA), ← eqEq_piProd_eq_gt_prod_eq_prod,
    ← eqEq_pullback_eq_gt _ _ (Equiv.arrowProdEquivProdArrow P (fun _ => κ) fun _ => A).symm
      (Equiv.arrowProdEquivProdArrow P (fun _ => ι) fun _ => A).symm]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    ((eqEq_pred_eqEq (piProd_loc_imp_eq b) (piProd_loc_imp_eq a) _).aux23.le257 F hG)) (prod_nonneg fun _ _ => (Real.exp_pos _).le)
  refine congrArg (fun k => (eqEqEq s (piProdEqGt b P) (piProdEqGt a P) k).ex F G) (funext₂ fun β α => ?_)
  rw [funext_iff, eq_prod]
  exact prod_mul_distrib

theorem eqGt_unit_eq_gt_eq_gt_one {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (t : LabelledNetwork A) (a : ι → LabelledNetwork A) :
    (eqGt20 s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (eqGt20 s (fun _ : Unit => LabelledNetwork.piProd fun _ : P => t) (fun f : P → ι => LabelledNetwork.piProd fun p => a (f p))
        fun _ _ => 1).ex F G := by
  refine (eqGt_pow_card_le F hG _ a _).trans_eq ?_
  rw [← eqGt_comp_submatrix_eq F _ _ _ (Equiv.refl (P → ι)) (Equiv.ofUnique Unit (P → Unit))]
  exact congrArg (fun m => (eqGt20 s _ _ m).ex F G) (Matrix.ext fun _ _ => prod_const_one)

end CoreLib.Networks.NSAbsInlEq
