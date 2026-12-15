module

public import Arithmetic.CoreLib.Networks.EqUnivFalse

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSEq3
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable {P₀ J : Type} [Fintype J]

def eq23 (p₀ : P₀) (y : V → P₀ ⊕ J) (v : V) : P₀ := (y v).elim id fun _ => p₀

theorem eq276 (p₀ : P₀) {y : V → P₀ ⊕ J} {v : V} {p : P₀} (h : y v = .inl p) : eq23 p₀ y v = p := by
  rw [eq23, h]; rfl

open Classical in
theorem sumIs_eq_sumMul_eq (y : V → P₀ ⊕ J) (φ : J → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    sumIsLeftImp y φ S = sumMulSection (fun x x' => (∏ v, if (y v).isLeft → x' v = x v then 1 else 0) * ∏ j, φ j x') S := by
  funext x
  refine sum_congr rfl fun x' _ => ?_
  simp only [prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_mul, one_mul, zero_mul]

theorem defTensor_sumIs_inl_comp (p₀ : P₀) {y : V → P₀ ⊕ J} {φ : J → (∀ v, X v) → ℚ} (hφ : EqInrImp y φ)
    (S : (∀ v, X v) → ℚ) :
    Eq16 (fn2.defTensorProdEq B (sumIsLeftImp y φ S)) (Sum.inl ∘ eq23 p₀ y) (fn2.defTensorProdEq B S) y := by
  classical
  rw [sumIs_eq_sumMul_eq]
  refine Eq16.sumMul_y'' (T := fn2.defTensorProdEq B S) (Loc.mul (Loc.aux5 _ fun v _ => EqImpEqImpEq.loc2 (p := y v) ?_)
    (Loc.aux5 _ fun j _ => EqImpEqImpEq.loc2 (p := .inr j) fun _ _ b b' _ hb => hφ j b b' hb))
  intro a a' b b' ha hb
  refine ite_eq_ite (imp_congr_right fun fn94 => ?_)
  obtain ⟨p, hp⟩ := Sum.isLeft_iff.1 fn94
  rw [hb v rfl, ha v (by rw [Function.comp, eq276 p₀ hp, hp])]

theorem eqInr_and_loc_and (p₀ : P₀) {y' : V' → P₀} {y : V → P₀ ⊕ J} {K : (∀ v, X' v) → (∀ v, X v) → ℚ}
    (hK : Loc (Sum.inl ∘ y') y K) (a₀ : ∀ v, X' v) (x₀ : ∀ v, X v) :
    ∃ φ K', EqInrImp y φ ∧ Loc y' (eq23 p₀ y) K' ∧ ∀ S, sumMulSection K S = sumMulSection K' (sumIsLeftImp y φ S) := by
  classical
  obtain ⟨s, k, hs, hk, hK⟩ := hK.eq_prod_mem (univ.image Sum.inr)
  have hr : s.toRight = univ := eq_univ_of_forall fun j => mem_toRight.2 (hs (mem_image_of_mem _ (mem_univ j)))
  refine ⟨fun j => k (.inr j) a₀, fun a b => (∏ p ∈ s.toLeft, k (.inl p) a b) *
    ∏ v, if ¬(y v).isLeft → b v = x₀ v then 1 else 0, fun j x x' h => hk _ _ _ _ _ (fun _ _ => rfl) h,
    Loc.mul (Loc.aux5 _ fun p _ => EqImpEqImpEq.loc2 (p := p) fun a a' b b' ha hb => ?_)
      (Loc.aux5 _ fun v _ => EqImpEqImpEq.loc2 (p := eq23 p₀ y v) fun _ _ b b' _ hb => by simp only [hb v rfl]),
    fun S => funext fun a => ?_⟩
  · exact hk _ _ _ _ _ (fun v fn94 => ha v (Sum.inl_injective fn94)) fun v fn94 => hb v (eq276 p₀ fn94)
  simp only [sumMulSection, sumIsLeftImp, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (fun v => if (y v).isLeft then x v else x₀ v) (fun b _ hb => ?_) (by simp)]
  · rw [ite_eq_left fun v fn94 => (ite_eq_left fn94).symm, prod_eq_one (s := univ) fun v _ =>
      ite_eq_left fun fn94 => ite_eq_right fn94, mul_one, hK s subset_rfl,
      prod_sum_eq_prod_toLeft_mul_prod_toRight, hr, mul_assoc]
    congr 1
    · exact prod_congr rfl fun p _ => hk _ _ _ _ _ (fun _ _ => rfl) fun v fn94 => by simp [fn94]
    · congr 1
      exact prod_congr rfl fun j _ => hk _ _ _ _ _ (fun v fn94 => absurd fn94 Sum.inl_ne_inr) fun _ _ => rfl
  · obtain ⟨v, fn94⟩ := Function.ne_iff.1 hb
    by_cases h : (y v).isLeft
    · rw [ite_eq_right fun H => fn94 (by rw [ite_eq_left h, H v h]), mul_zero]
    · rw [prod_eq_zero (mem_univ v) (ite_eq_right fun H => fn94 (by rw [ite_eq_right h, H h])), mul_zero, zero_mul]

theorem eqInr_and_sumIs_ne (F : ImpZeroImp P₀) (p₀ : P₀) {R : (∀ v, X' v) → ℚ} {y' : V' → P₀} {T : fn2 B Z W V X}
    {y : V → P₀ ⊕ J} (h : Eq16 (fn2.defTensorProdEq B R) (Sum.inl ∘ y') T y) (h0 : R ≠ 0) :
    ∃ u θ φ, EqInrImp y φ ∧ sumIsLeftImp y φ (T.fn39 u θ) ≠ 0 ∧
      F.val (defSumLogStruct R y') ≤ F.val (defSumLogStruct (sumIsLeftImp y φ (T.fn39 u θ)) (eq23 p₀ y)) := by
  obtain ⟨-, -, x₀, -⟩ := ne_zero_iff_exists.1 (h.ne_zero14 (defTensor_ne_zero_iff.2 h0))
  obtain ⟨a₀, -⟩ := Function.ne_iff.1 h0
  obtain ⟨f, κ, c, K, hK, h⟩ := h.resolve_left (defTensor_ne_zero_iff.2 h0)
  obtain ⟨φ, K', hφ, hK', H⟩ := eqInr_and_loc_and p₀ hK a₀ x₀
  rw [sumImp_eq_defTensor_eq] at h
  have hR : R = _ := (congrFun (congrFun h default) default).trans (H _)
  refine ⟨_, _, φ, hφ, fun hz => h0 ?_, (congrArg (fun R => F.val (defSumLogStruct R y')) hR).trans_le (defSum_sumMul_le_defSum F hK' _)⟩
  rw [hR]
  exact (congrArg (sumMulSection K') hz).trans (sumMul_zero_imp_eq _)

theorem sumIs_elim_inl_comp {h6 : V' → P₀} {y : V → P₀ ⊕ J} {φ : J → (∀ p, fn206 X' X p) → ℚ}
    (hφ : EqInrImp (Sum.elim (Sum.inl ∘ h6) y) φ) (a₀ : ∀ v, X' v) (U : (∀ v, X' v) → ℚ) (S : (∀ v, X v) → ℚ) :
    sumIsLeftImp (Sum.elim (Sum.inl ∘ h6) y) φ (fn169 U S) = fn169 U (sumIsLeftImp y (fun j x => φ j (fn43 a₀ x)) S) := by
  classical
  funext x
  simp only [sumIsLeftImp, fn169, sum_eq_sum5, mul_sum]
  rw [sum_eq_single (fun v => x (.inl v)) (fun a _ ha => sum_eq_zero fun b _ => ?_) (by simp)]
  · refine sum_congr rfl fun b _ => ?_
    have e : ∀ j, φ j (fn43 (fun v => x (.inl v)) b) = φ j (fn43 a₀ b) := fun j => hφ j _ _ fun v fn94 => by
      rcases v with v | v
      exacts [absurd fn94 Sum.inl_ne_inr, rfl]
    simp only [e, inl_eq2, inr_eq, Sum.forall, implies_true, true_and, Sum.elim_inr, mul_ite, mul_zero]
    rw [mul_left_comm]
  · exact ite_eq_right fun h => ha (funext fun v => h (.inl v) rfl)

theorem defSum_elim_eq_defSum (F : ImpZeroImp P) {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (y : V → P)
    (y' : V' → P) : F.val (defSumLogStruct (fn169 S T) (Sum.elim y y')) = F.val (defSumLogStruct S y) + F.val (defSumLogStruct T y') :=
  F.defSum_eq_gt_eq (W := fn206 X X') S T hS hT (fun _ => .refl _) (fun _ => .refl _) (Sum.elim y y')

theorem ne_zero_and_defTensor (F : ImpZeroImp P₀) (p₀ : P₀) {E : Type} {Y : E → Type} [Fintype E] [DecidableEq E]
    [∀ v, Fintype (Y v)] {R : (∀ v, Y v) → ℚ} {yR : E → P₀} {U : (∀ v, X' v) → ℚ} {h6 : V' → P₀}
    {T : fn2 B Z W V X} {y : V → P₀ ⊕ J}
    (h : Eq16 (fn2.defTensorProdEq B R) (Sum.inl ∘ yR) (eqGtOne2 (fn2.defTensorProdEq B U) T) (Sum.elim (Sum.inl ∘ h6) y)) (h0 : R ≠ 0) :
    ∃ R' : (∀ v, X v) → ℚ, R' ≠ 0 ∧ Eq16 (fn2.defTensorProdEq B R') (Sum.inl ∘ eq23 p₀ y) T y ∧
      F.val (defSumLogStruct R yR) ≤ F.val (defSumLogStruct U h6) + F.val (defSumLogStruct R' (eq23 p₀ y)) := by
  have h' : Eq16 (eqGtOne2 (fn2.defTensorProdEq B U) T) (Sum.elim (Sum.inl ∘ h6) y)
      (fun z w => fn169 U (T z w) : fn2 B Z W _ _) (Sum.elim (Sum.inl ∘ h6) y) :=
    Eq16.aux40 (Equiv.punitProd Z) Prod.snd (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl
  obtain ⟨u, θ, φ, hφ, h8, hle⟩ := eqInr_and_sumIs_ne F p₀ (h.trans h') h0
  have hc : fn2.fn39 (fun z w => fn169 U (T z w) : fn2 B Z W _ _) u θ = fn169 U (T.fn39 u θ) := by
    funext x
    simp only [fn2.fn39, fn169, mul_sum, mul_left_comm]
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 h8
  rw [hc, sumIs_elim_inl_comp hφ fun v => x₀ (.inl v)] at h8 hle
  have hU : U ≠ 0 := fun hz => h8 (by funext x; simp [fn169, hz])
  have hR' : sumIsLeftImp y (fun j x => φ j (fn43 (fun v => x₀ (.inl v)) x)) (T.fn39 u θ) ≠ 0 :=
    fun hz => h8 (by funext x; simp [fn169, hz])
  refine ⟨_, hR', (defTensor_sumIs_inl_comp p₀ (fun j x x' H => hφ j _ _ fun v fn94 => ?_) _).trans (Eq16.fn39 u θ), ?_⟩
  · rcases v with v | v
    exacts [rfl, H v fn94]
  · rw [← defSum_elim_eq_defSum F hU hR']
    refine hle.trans_eq (congrArg (fun y => F.val (defSumLogStruct _ y)) (funext fun v => ?_))
    rcases v with v | v <;> rfl

end CoreLib.Networks.NSEq3
