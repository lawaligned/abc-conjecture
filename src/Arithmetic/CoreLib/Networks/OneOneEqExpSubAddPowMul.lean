module

public import Arithmetic.CoreLib.Networks.GaussianRealZeroOne
import Arithmetic.CoreLib.Networks.AtTopEqGtSub
import Arithmetic.CoreLib.Networks.OneOneEqExpSub

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks
open ProbabilityTheory MeasureTheory
variable {C R J : Type}

def field4 (r : FintypeImpTagNamespace C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (G : J → J → ℝ) : Prop :=
  ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q)) (r' : FintypeImpTagNamespace (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))),
    FintypeImpTagImpTag r' ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → J × ℝ≥0 × ℝ) (a : ι → J × ℝ≥0 × ℝ) (m : Matrix κ ι ℚ),
      r.N (fun k => ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩) (fun i => ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m =
      r'.N (fun k => ⟨((b k).2.1 : ℝ) • ξ (b k).1, (b k).2.2⟩) (fun i => ⟨((a i).2.1 : ℝ) • ξ (a i).1, (a i).2.2⟩) m

structure Struct32 (r : FintypeImpTagNamespace C R) (c₀ : C) (pr : ℝ → R) (σ b : ℝ) (u : C) : Prop where
  below : r.FintypeImpTag3 u c₀
  kill : ∀ y ≥ (0 : ℝ), r.one_one ⟨pr y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))
  mass : gaussianRealZeroOne2 σ b ≤ r.one_one ⟨pr 0, 0⟩ ⟨u, 0⟩

structure Struct37 (r : FintypeImpTagNamespace C R) (r₀ : R) (pc : ℝ → C) (σ b : ℝ) (τ : R) : Prop where
  below : r.FintypeImpTag4 τ r₀
  kill : ∀ y ≥ (0 : ℝ), r.one_one ⟨τ, 0⟩ ⟨pc y, 0⟩ ≤ Real.exp (y * b)
  mass : 1 - gaussianRealZeroOne2 σ b ≤ r.one_one ⟨τ, 0⟩ ⟨pc 0, 0⟩

namespace field4
variable {r : FintypeImpTagNamespace C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : field4 r pc pr G)
  {c₀ : C} {r₀ : R} (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀) (ρ : ZeroImpSubUnitImp r)
include h hc hr

private theorem aux178 : ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q)) (r' : FintypeImpTagNamespace _ _),
    NSPred4.Struct7 r pc pr c₀ r₀ r' ξ ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧ (∀ j, ‖ξ j‖ ^ 2 = G j j) ∧
      ∀ j, ‖ξ j‖ = √(G j j) := by
  obtain ⟨q, ξ, r', fintypeImp3, gram, agree⟩ := h
  have sq : ∀ j, ‖ξ j‖ ^ 2 = G j j := fun j => by rw [← gram, real_inner_self_eq_norm_sq]
  exact ⟨q, ξ, r', ⟨fintypeImp3, hc, hr, fun b a m =>
      agree (fun k => ((b k).c.1, (b k).c.2, (b k).h)) (fun i => ((a i).c.1, (a i).c.2, (a i).h)) m⟩,
    gram, sq, fun j => by rw [← sq, Real.sqrt_sq (norm_nonneg _)]⟩

theorem oneOne_eq2 (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.one_one ⟨r₀, d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', fn282, -, sq, -⟩ := aux178 h hc hr
  rw [← hr j, fn282.oneOne_eq2 j j hy le_rfl, zero_smul, sub_zero, norm_smul, mul_pow, sq, Real.norm_eq_abs, sq_abs]

theorem rel_zero_eq_ofReal_exp_mul_gaussianReal (j : J) (c b : ℝ) : ρ.M.rel (ρ.zero3 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * gaussianRealZeroOne2 √(G j j) b) := by
  obtain ⟨q, ξ, r', fn282, -, -, norm⟩ := aux178 h hc hr
  rw [fn282.rel_zero_eq_ofReal_exp_mul_gaussianReal, norm]

theorem rel_zero_eq_ofReal_gaussianReal (j j' : J) {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j') (hs : q ^ 2 + s ^ 2 = G j' j')
    (a b : ℝ) : ρ.M.rel (ρ.zero3 ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.zero3 ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (gaussianRealZeroOne p q s a b) := by
  obtain ⟨_, ξ, r', fn282, gram, sq, -⟩ := aux178 h hc hr
  exact fn282.rel_zero_eq_ofReal_gaussianReal ρ j j' (hp.trans (sq j).symm) (hq.trans (gram j j').symm) (hs.trans (sq j').symm) a b

theorem unit_eq_gt_zero_bool_eq_gt (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.fn47 (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      integralExpMax (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', fn282, -, -, norm⟩ := aux178 h hc hr
  rw [fn282.unit_eq_gt_zero_bool_eq_gt j hy, norm_smul, Real.norm_of_nonneg hy, norm]

theorem bool_eq_gt_sub_unit_eq_gt (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.fn47 (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      integralExpMax (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', fn282, -, -, norm⟩ := aux178 h hc hr
  rw [fn282.bool_eq_gt_sub_unit_eq_gt j hy, norm_smul, Real.norm_of_nonneg hy, norm]

theorem oneOne_eq_exp_sub_add_pow_mul (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.one_one ⟨pr j y, d⟩ ⟨c₀, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', fn282, -, sq, -⟩ := aux178 h hc hr
  rw [← hc j, fn282.oneOne_eq2 j j le_rfl hy, zero_smul, zero_sub, norm_neg, norm_smul, mul_pow, sq, Real.norm_eq_abs,
    sq_abs]

theorem rel_sup_eq_gt_zero_add_mul (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.zero3 ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩) ≤ ε := by
  obtain ⟨q, ξ, r', fn282, -⟩ := aux178 h hc hr
  exact fn282.rel_sup_eq_gt_zero_add_mul ρ j hy c hε

omit h hc hr in
private theorem zero_le_zero5 (j : J) (c b : ℝ) : ρ.K ⟨r₀, 0⟩ ≤ ρ.zero3 ⟨r₀, 0⟩ (pc j) c b :=
  (ρ.isGLB_abs_exists_ge_zero_eq_sub _ _ _ _).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

private theorem le_zero15 (hs : r.Struct55) (j : J) {b : ℝ} {u : C} (below : r.FintypeImpTag3 u c₀)
    (kill : ∀ y ≥ (0 : ℝ), r.one_one ⟨pr j y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))) (c : ℝ) :
    ρ.U ⟨u, c⟩ ≤ ρ.zero3 ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨q, ξ, r', fn282, -⟩ := aux178 h hc hr
  refine (ρ.isGLB_abs_exists_lt_eq_zero hs _ _ _ _).2 ?_
  rintro _ ⟨b'', x2, rfl⟩
  obtain ⟨b', hb, hb'⟩ := exists_between x2
  have abcNull : ρ.M.Eq7 atTop (fun _ => ρ.U ⟨u, c⟩) fun y : ℝ => ρ.K ⟨pr j y, -(y * b')⟩ := by
    refine NSPred4.atTop_eq_gt_eq ρ (c := c) (sub_pos.2 hb') fun y hy => ?_
    rw [NSPred4.oneOne_eq_exp_sub hs, (by ring : c - y * (b - b') = c - -(y * b') + -(y * b)), Real.exp_add]
    exact mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le
  have plain : ∀ y : ℝ, ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ := fun y => by
    simpa [ZeroImpSubUnitImp.low, univ_fin2] using ρ.le_low below c ![⟨r₀, 0⟩, ⟨pr j y, -(y * b')⟩]
  exact ρ.M.le93 (((LatticeSystemRelFintypeSubImp.Eq7.aux217 (.of_forall plain)).eq_gt7 abcNull).trans
    ((LatticeSystemRelFintypeSubImp.Eq7.aux217 (.of_forall fun _ => NSPred4.le53)).trans (fn282.atTop_eq_gt_sub ρ j c hb)))

theorem zero_eq_zero9 (hs : r.Struct55) (j : J) (hj : 0 < G j j) {b : ℝ} {u : C}
    (hu : Struct32 r c₀ (pr j) √(G j j) b u) (c : ℝ) :
    ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.zero3 ⟨r₀, 0⟩ (pc j) c b := by
  have le := sup_le (le_zero15 h hc hr ρ hs j hu.below hu.kill c) (zero_le_zero5 ρ j c b)
  have len : ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (Real.exp c * r.one_one ⟨pr j 0, 0⟩ ⟨u, 0⟩) := by
    rw [ρ.M.rel_eq_rel8, ρ.rel_eq2, NSPred4.oneOne_eq_exp_sub hs, sub_zero, hr]
  have Pred41 := NSPred4.rel_le_ofReal_sub ρ.M.toLatticeSystemRelFintypeSubImp le_sup_right le (rel_zero_eq_ofReal_exp_mul_gaussianReal h hc hr ρ j c b).le
    (mul_nonneg (Real.exp_pos c).le (NSPred4.zero_le_oneOne r _ _)) len
  rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 (mul_le_mul_of_nonneg_left hu.mass (Real.exp_pos c).le))] at Pred41
  exact le_antisymm le (ρ.M.strict (le_zero_iff.1 Pred41))

omit h hr in
private theorem zero_le_zero4 (hs : r.Struct55) (j : J) {b b' : ℝ} (hb : b < b') {τ : R} (below : r.FintypeImpTag4 τ r₀)
    (kill : ∀ y ≥ (0 : ℝ), r.one_one ⟨τ, 0⟩ ⟨pc j y, 0⟩ ≤ Real.exp (y * b)) (c : ℝ) :
    ρ.zero3 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
  have fn279 : ∀ y ≥ (0 : ℝ), ρ.zero3 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨pc j y, c - y * b'⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    fun y hy => (ρ.isGLB_abs_exists_ge_zero_eq_sub _ _ _ _).1 ⟨y, hy, rfl⟩
  have plain : ρ.zero3 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
    simpa only [hc, zero_mul, sub_zero] using fn279 0 le_rfl
  have abcNull : ρ.M.Eq7 atTop (fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩) fun _ => ρ.K ⟨τ, 0⟩ := by
    refine NSPred4.atTop_eq_gt_eq ρ (c := c) (sub_pos.2 hb) fun y hy => ?_
    rw [NSPred4.oneOne_eq_exp_sub hs, (by ring : c - y * (b' - b) = c - y * b' - 0 + y * b), Real.exp_add]
    exact mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le
  have trace : ∀ y : ℝ, ρ.K ⟨r₀, 0⟩ ⊓ (ρ.U ⟨c₀, c⟩ ⊔ ρ.U ⟨pc j y, c - y * b'⟩) ≤ ρ.K ⟨τ, 0⟩ := fun y => by
    simpa [ZeroImpSubUnitImp.high, univ_fin2] using ρ.le180 below 0 ![⟨c₀, c⟩, ⟨pc j y, c - y * b'⟩]
  have imp2 : ρ.M.Eq7 atTop (fun _ => ρ.zero3 ⟨r₀, 0⟩ (pc j) c b')
      fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    (LatticeSystemRelFintypeSubImp.Eq7.aux217 ((eventually_ge_atTop 0).mono fn279)).trans
      (((LatticeSystemRelFintypeSubImp.Eq7.aux217 (.of_forall fun _ => le_rfl)).eq_gt7 abcNull).aux20 (.aux217 (.of_forall fun _ => le_rfl)))
  exact ρ.M.le93 (((LatticeSystemRelFintypeSubImp.Eq7.aux217 (.of_forall fun _ => plain)).eq_gt7 imp2).trans
    (.aux217 (.of_forall fun y => NSPred4.le68 (trace y))))

private theorem gt_eq_gt_eq (j : J) (hj : 0 < G j j) {c b : ℝ} {Y : ρ.Sub Unit}
    (above : ∀ b' > b, ρ.zero3 ⟨r₀, 0⟩ (pc j) c b' ≤ Y)
    (len : ρ.M.rel Y (ρ.K ⟨r₀, 0⟩) ≤ ENNReal.ofReal (Real.exp c * gaussianRealZeroOne2 √(G j j) b)) :
    ρ.M.Eq7 (𝓝[>] b) (fun _ => Y) fun b' => ρ.zero3 ⟨r₀, 0⟩ (pc j) c b' := by
  have lim := ((NSPred4.tendsto_gaussianReal_gt_gaussianReal (Real.sqrt_pos.2 hj) b).const_mul (Real.exp c)).const_sub
    (Real.exp c * gaussianRealZeroOne2 √(G j j) b)
  refine .aux244 (by simpa using ENNReal.tendsto_ofReal lim) (eventually_mem_nhdsWithin.mono fun b' hb' => ?_)
  exact NSPred4.rel_le_ofReal_sub ρ.M.toLatticeSystemRelFintypeSubImp (zero_le_zero5 ρ j c b') (above b' hb') len
    (mul_nonneg (Real.exp_pos c).le (NSPred4.zero_le_gaussianReal _ _)) (rel_zero_eq_ofReal_exp_mul_gaussianReal h hc hr ρ j c b')

theorem zero_eq_zero8 (hs : r.Struct55) (j : J) (hj : 0 < G j j) {b : ℝ} {τ : R}
    (hτ : Struct37 r r₀ (pc j) √(G j j) b τ) (c : ℝ) :
    ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.zero3 ⟨r₀, 0⟩ (pc j) c b := by
  have above := fun b' (hb : b < b') => zero_le_zero4 hc ρ hs j hb hτ.below hτ.kill c
  have mono := fun b' (hb : b < b') => ρ.zero_le_zero8 ⟨r₀, 0⟩ (pc j) (le_refl c) hb.le
  have len : ρ.M.rel (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) ≤
      ENNReal.ofReal (Real.exp c * gaussianRealZeroOne2 √(G j j) b) := by
    have trace : ρ.K ⟨r₀, 0⟩ ⊓ ρ.U ⟨c₀, c⟩ ≤ ρ.K ⟨τ, 0⟩ := by
      simpa [ZeroImpSubUnitImp.high] using ρ.le180 hτ.below 0 fun _ : Unit => ⟨c₀, c⟩
    have plain : r.one_one ⟨r₀, 0⟩ ⟨c₀, c⟩ = Real.exp c := by simpa [hc] using oneOne_eq2 h hc hr j le_rfl c 0
    have split := NSPred4.rel_eq_rel_add_rel ρ.M.toLatticeSystemRelFintypeSubImp trace
    rw [ρ.rel_eq2, ρ.rel_eq2, plain, NSPred4.oneOne_eq_exp_sub hs, sub_zero, ← hc j] at split
    rw [ρ.M.rel_eq_rel8, ← hc j, ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ((add_comm _ _).trans split.symm),
      ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (NSPred4.zero_le_oneOne r _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hτ.mass (Real.exp_pos c).le
    linarith
  exact le_antisymm
    (ρ.M.le93 ((gt_eq_gt_eq h hc hr ρ j hj above len).trans (.aux217 (eventually_mem_nhdsWithin.mono mono))))
    (ρ.M.le93 ((gt_eq_gt_eq h hc hr ρ j hj mono (rel_zero_eq_ofReal_exp_mul_gaussianReal h hc hr ρ j c b).le).trans
      (.aux217 (eventually_mem_nhdsWithin.mono above))))

end field4
end CoreLib.Networks
