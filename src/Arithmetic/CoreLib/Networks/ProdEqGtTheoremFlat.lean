module

public import Arithmetic.CoreLib.Networks.ExistsImpEqCastEq
import Arithmetic.CoreLib.Networks.SumMulSection

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSAbsLeTotal
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (Ξ v)] {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ) (y : V → Plane)

private theorem sumOne_eqCast_eq_sum_add_one_smul (q : V → Fin m) (v : V) :
    sumOneSmul y (eqCastSuccSucc q v, v) = ∑ u, (((q u : ℕ) : ℝ) + 1) • y u := by
  have h (u : V) : (((q u : ℕ) : ℝ) + 1) • y u = ((eqCastSuccSucc q v u : ℕ) : ℝ) • y u + if u = v then y u else 0 := by
    unfold eqCastSuccSucc
    split_ifs <;> simp [add_smul]
  simp [sumOneSmul, h, sum_add_distrib]

private def prodEqGtTheoremFlat (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  ∏ t, G t fun v => w (t, v)

private theorem defSum_prodEq_sumOne_le (F : Flat) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (hG : ∀ t, G t ≠ 0) :
    F.val (defSumLogStruct (prodEqGtTheoremFlat G) (sumOneSmul y)) ≤ ∑ t, F.val (defSumLogStruct (G t) y) := by
  let B (t : V → Fin (m + 1)) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ := G t fun v => w (t, v)
  have hB (t) : B t ≠ 0 := by
    obtain ⟨w, hw⟩ := Function.ne_iff.1 (hG t)
    exact Function.ne_iff.2 ⟨fun s => w s.2, hw⟩
  refine (F.eq52 (T := aux3 B) (ExistsImpEq.sub' (fun _ a _ => a) fun _ => rfl) _).trans ?_
  rw [F.aux3 B hB]
  refine sum_le_sum fun t _ => ?_
  refine le_trans (F.defSum_le_defSum_comp (fun v => (t, v)) (B t) (G t) (fun _ _ => 1) (fun _ a => a) (by simp [B]) _) ?_
  rw [← F.eq_gt_add_eq2 (defSumLogStruct (G t) y) (∑ u, ((t u : ℕ) : ℝ) • y u)]
  exact (congrArg (fun p => F.val (defSumLogStruct (G t) p)) (funext fun v => add_comm ..)).le

open Classical in
private def kernel (x : ∀ s : Pred9 V m, Ξ s.1.2) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  (∏ s : Pred9 V m, if w s.1 = x s then 1 else 0) *
    ∏ q, ∑ a, θ q a * if ∀ v, w (eqCastSuccSucc q v, v) = r q a v then 1 else 0

private theorem loc_pred_eq_gt : NSEq3.Loc (fun s : Pred9 V m => sumOneSmul y s.1) (sumOneSmul y) (kernel r θ) := by
  classical
  unfold kernel
  refine NSEq3.Loc.mul (NSEq3.Loc.aux5 _ fun s _ => NSEq3.EqImpEqImpEq.loc2 (p := sumOneSmul y s.1) fun x x' w w' hx hw => ?_)
    (NSEq3.Loc.aux5 _ fun q _ => NSEq3.EqImpEqImpEq.loc2 (p := ∑ u, (((q u : ℕ) : ℝ) + 1) • y u) fun x x' w w' _ hw => ?_)
  · rw [hx s rfl, hw s.1 rfl]
  · refine sum_congr rfl fun a _ => congrArg _ (if_congr (forall_congr' fun v => ?_) rfl rfl)
    rw [hw (eqCastSuccSucc q v, v) (sumOne_eqCast_eq_sum_add_one_smul y q v)]

private theorem eq_gt_existsImp_one (z : (V → Fin m) → A) (x : ∀ s : Pred9 V m, Ξ s.1.2)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : (w = fun s : _ × V => existsImpFin r z x s.1 s.2) ↔
      (∀ s : Pred9 V m, w s.1 = x s) ∧ ∀ q v, w (eqCastSuccSucc q v, v) = r q (z q) v := by
  constructor
  · rintro rfl
    exact ⟨existsImp_one_eq r z x, existsImp_eqCast_eq r z x⟩
  · rintro ⟨h1, h2⟩
    funext ⟨t, v⟩
    by_cases ht : ∃ q : V → Fin m, eqCastSuccSucc q v = t
    · obtain ⟨q, rfl⟩ := ht
      rw [h2, existsImp_eqCast_eq]
    · exact (h1 ⟨(t, v), ht⟩).trans (existsImp_one_eq r z x ⟨(t, v), ht⟩).symm

private theorem sumImp_eq_sumMul_kernel (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) :
    sumImpFinImpProd r θ G = NSEq3.sumMulSection (kernel r θ) (prodEqGtTheoremFlat G) := by
  classical
  have hK (x w) : kernel r θ x w =
      ∑ z : (V → Fin m) → A, (∏ q, θ q (z q)) * if w = fun s : _ × V => existsImpFin r z x s.1 s.2 then 1 else 0 := by
    rw [kernel, Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [prod_mul_distrib, mul_left_comm]
    simp only [eq_gt_existsImp_one, prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_zero_mul_ite_zero, mul_one]
  funext x
  simp only [NSEq3.sumMulSection, hK, sum_mul]
  rw [sum_comm]
  simp [sumImpFinImpProd, prodEqGtTheoremFlat]

theorem defSum_sumImp_eq_gt_sumOne_one_le (F : Flat) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} (h : sumImpFinImpProd r θ G ≠ 0) :
    F.val (defSumLogStruct (sumImpFinImpProd r θ G) fun s => sumOneSmul y s.1) ≤ ∑ t, F.val (defSumLogStruct (G t) y) := by
  refine le_trans ?_ (defSum_prodEq_sumOne_le y F G (ne_zero3 r θ h))
  rw [sumImp_eq_sumMul_kernel]
  exact NSEq3.defSum_sumMul_le_defSum F.toImpZeroImp (loc_pred_eq_gt r θ y) _

end CoreLib.Networks.NSAbsLeTotal
