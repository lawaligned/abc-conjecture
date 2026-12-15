module

public import Arithmetic.CoreLib.ModP.SumOnePointZModEqAddOneMul
public import Arithmetic.CoreLib.ModP.OneZeroEqAbsInfty

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
open ProjLine
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M}
open VecImpCovec
namespace NSInvEqAnd

def eqGtAbsEq (X : VecImpCovec a) (j : ℕ) (c : OppositePair M) (v : Vec p) : M.F :=
  (mapPtEmbEq fun s => X.F (absEqGt2 v s)).fn275 j (0 : K) c
structure Zero6 (X : VecImpCovec a) (j : ℕ) (c : OppositePair M) (η : ℝ) : Prop where
  inv : ∀ g, a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) c.z = c.z ∧ a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) c.z' = c.z'
  pred5 : ∀ x, X.PredDefEqv 0 x → RFiltration.Pred64 c.z c.z' x
  imp2 : dist (((Struct34.frobIter K p).Q j)⁻¹ • c.z) (X.f 0) ≤ η
  distFrobIterInv : dist (((Struct34.frobIter K p).Q j)⁻¹ • c.z') (X.h 0) ≤ η

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem mulPow_eq_mulPow {n n' m m' : M.F} (h : RFiltration.Opposite n n') (h' : RFiltration.Opposite m m') (e : n = m) (e' : n' = m') (j θ ϱ) :
    mulPowDefOppositePairSub p h j θ ϱ = mulPowDefOppositePairSub p h' j θ ϱ := by subst e e'; rfl
omit [Infinite K] [Algebra (ZMod p) K] in
theorem zero_mulPow_opposite_dist (hM : M.totalOf = 1) (X : VecImpCovec a) (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (ϱ : ℕ) :
    Zero6 X j (mulPowDefOppositePairSub p X.opposite2 j θ ϱ) (dist (X.f 0) ((X.f 0).aux11 ϱ) + 2 / p ^ j) := by
  have Q : (Struct34.frobIter K p).Q j = (p : ℝ≥0) ^ j := Nat.cast_pow p j
  refine ⟨fun g => ?_, fun x => pred_mulPow X.opposite2 j θ ϱ, ?_, ?_⟩
  · have opposite2 := (opposite10 (a.hom (theoremGLfinOne p succSucc_injectiveTheorem g)) (a.dimOf _ Unit)).2 X.opposite2
    have h := mulPow_eq_mulPow_and (p := p) X.opposite2 j θ ϱ _ _ opposite2
    rw [mulPow_eq_mulPow (p := p) opposite2 X.opposite2 (unit_theoremG_succSucc_zero2 X g) (unit_theoremG_succSucc_zero X g)] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · rw [Q]; exact (dist_ge_zero_pow X.opposite2 j θ ϱ hM hθ).1
  · rw [Q]; exact (dist_ge_zero_pow X.opposite2 j θ ϱ hM hθ).2

variable (X : VecImpCovec a) (j : ℕ) (c : OppositePair M)
theorem eqGt_zero_eq_mapPt : eqGtAbsEq X j c (e p 0) = (mapPtEmbEq fun s => X.F (absInftyEqGtOne s)).fn275 j (0 : K) c := by rw [eqGtAbsEq, absEq_zero_eq_absInfty]
theorem nrm_fieldEq_eq_gt : nrm X.fieldEqGt = fn233 fun s => X.F (absInftyEqGtOne s) := rfl
theorem eqGt_smul_eq_eqGt {r : ZMod p} (hr : r ≠ 0) (v : Vec p) : eqGtAbsEq X j c (r • v) = eqGtAbsEq X j c v := by
  obtain ⟨γ, h₁, h₂⟩ := smul_infty_onePoint_eq hr
  simp only [eqGtAbsEq, absEq_smul_eq_absEq X hr h₁ h₂]
  rw [← ptEmb_eq_zero_zMod_eq_zero (p := p), mapPt_eq_gt_smul_ptEmb_eq_mapPt (fun s => X.F (absEqGt2 v s)), h₂, mul_zero]
theorem eqGt_zero_lawOn_eq : (eqGtAbsEq X j c (e p 0)).lawOn = X.fieldEqGt.lawOn := by rw [eqGt_zero_eq_mapPt, mapPt_lawOn_eq_field, fieldEqGt]
theorem nrm_eqGt_zero_eq : nrm (eqGtAbsEq X j c (e p 0)) = nrm X.fieldEqGt := by rw [eqGt_zero_eq_mapPt, nrm_mapPt_eq, nrm_fieldEq_eq_gt]
theorem eqGt_zero_average_eq : (eqGtAbsEq X j c (e p 0)).average = 0 := by
  rw [RFiltration.average, eqGt_zero_lawOn_eq, ← RFiltration.average, fieldEqGt, field_average_eq_sum]
  exact Finset.sum_eq_zero fun s _ => X.average_eq_zero_eq (absInfty_ne_zero2 s)
theorem dist_eqGt_zero_eqGt (A : ℝ≥0) : dist (eqGtAbsEq X j c (e p 0)) ((eqGtAbsEq X j c (e p 0)).aux11 A) =
    dist X.fieldEqGt (X.fieldEqGt.aux11 A) := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, RFiltration.dist_aux_pow_eq_integral_max_abs, RFiltration.dist_aux_pow_eq_integral_max_abs, eqGt_zero_lawOn_eq]
theorem sum_inner__absInfty_le (θ : ℝ) (ϱ : ℕ) (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
    (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A) {n n' : N.F} (hn : RFiltration.Opposite n n')
    (hk : ∀ x, RFiltration.Pred64 n n' (FinSystem.fn101 φ hφ x)) : ∑ s, inner_ (FinSystem.fn101 φ hφ (X.F (absInftyEqGtOne s))) n ≤
      inner_ (FinSystem.fn101 φ hφ (eqGtAbsEq X j (mulPowDefOppositePairSub p X.opposite2 j θ ϱ) (e p 0))) n := by
  have opposite2 := (opposite10 φ hφ).2 X.opposite2
  obtain ⟨hz, hz'⟩ := mulPow_eq_mulPow_and (p := p) X.opposite2 j θ ϱ φ hφ opposite2
  rw [eqGt_zero_eq_mapPt, mapPt_eq_mapPt_eq _ _ _ _ φ hφ _ hz hz']
  exact sum_inner__le_inner__mapPt _ _ _ (pred_mulPow opposite2 j θ ϱ (pred_and_pred2 opposite2 hn (hk _) (hk _)).1)

namespace Zero6
variable {X j c} {η : ℝ} (h : Zero6 X j c η)
include h
theorem unit_theoremG_succSucc_eqGt (g : GLfin p) {v : Vec p} (fn94 : v ≠ 0) :
    a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) (eqGtAbsEq X j c v) = eqGtAbsEq X j c (g.1 v) := by
  rw [eqGtAbsEq, SysAction.unit2, mapPt_eq_mapPt_eq _ _ _ _ _ _ c (h.inv g).1.symm (h.inv g).2.symm, eqGtAbsEq]
  congr 2
  funext s
  exact (X.gLfinNeZeroImpUnit _ _ (absEq_ne_zero fn94 s)).trans (congrArg X.F (theoremG_succSucc_one_absEq g v s))
theorem aux9 {Z : M.F} (eqGt5 : X.PredDefEqv 0 Z) : ∑ s, inner_ (X.F (absInftyEqGtOne s)) Z ≤ inner_ (eqGtAbsEq X j c (e p 0)) Z := by
  rw [eqGt_zero_eq_mapPt]; exact sum_inner__le_inner__mapPt _ _ _ (h.pred5 Z eqGt5)
theorem inner__eq_inner_17 : inner_ (eqGtAbsEq X j c (e p 0)) X.V = (p + 1) * nrm (X.f 0) ^ 2 ∧ Struct39 X.V X.V' (eqGtAbsEq X j c (e p 0)) := by
  obtain ⟨eq, -, par⟩ := inner__mapPt_eq_sum j (0 : K) X.opposite7 (pred_absInfty X) (h.pred5 _ (predDef_zero8 X))
    (h.pred5 _ (predDef_zero7 X))
  rw [← eqGt_zero_eq_mapPt] at eq par
  simp only [inner__absInfty_eq_nrm, sum_onePoint_zMod_eq_add_one_mul] at eq
  exact ⟨eq, par⟩
omit [Infinite K] [Algebra (ZMod p) K] in
theorem mul_sub_mul {y : M.F} (hy : RFiltration.Pred64 c.z c.z' y) : sub5 (X.f 0) (X.h 0) y ≤ 2 * η * nrm y := by
  set δ := ((Struct34.frobIter K p).Q j)⁻¹
  have par : Struct39 (δ • c.z) (δ • c.z') y := Struct39.smul8 ((c.opposite2.eq_pred_iff y).1 hy) δ
  have h₁ := (inner__sub_inner__le_nrm_mul_dist y _ _).trans (mul_le_mul_of_nonneg_left h.imp2 (zero_le_nrm y))
  have h₂ := (inner__sub_inner__le_nrm_mul_dist y _ _).trans (mul_le_mul_of_nonneg_left h.distFrobIterInv (zero_le_nrm y))
  rw [Struct39] at par
  rw [sub5]; linarith
theorem sub_zero_eqGt_zero : sub5 (X.f 0) (X.h 0) (eqGtAbsEq X j c (e p 0)) ≤ 2 * η * nrm X.fieldEqGt := by
  rw [← nrm_eqGt_zero_eq X j c]; exact h.mul_sub_mul (DefEqEq.pred89 _ _ _ _)
theorem inner__one_eq_inner_ : inner_ (eqGtAbsEq X j c (e p 0)) (X.f 1) =
    inner_ (eqGtAbsEq X j c (e p 0)) (X.h 0) + (p + 1) * nrm (X.f 0) ^ 2 := by
  rw [one_eq_zero8, Struct39.inner__add_inner__inner_ X.opposite7 (struct_zero5 X) h.inner__eq_inner_17.2, h.inner__eq_inner_17.1]
theorem sub_one_eqGt_zero :
    sub5 (X.f 1) (X.h 1) (eqGtAbsEq X j c (e p 0)) = sub5 (X.f 0) (X.h 0) (eqGtAbsEq X j c (e p 0)) := by
  have par := h.inner__eq_inner_17.2
  rw [sub5, sub5, h.inner__one_eq_inner_, one_eq_zero7,
    Struct39.inner__add_inner__inner_ ((eq70 _ _).trans X.opposite7) (struct_zero4 X).symm par.symm, ← h.inner__eq_inner_17.1]
  rw [Struct39] at par
  linarith
theorem sub_le_zero4 : sub5 (X.f 2) (X.h 2) (eqGtAbsEq X j c (e p 0)) ≤ 0 := by
  have h₁ := h.aux9 (predDef_zero3 X 2)
  have h₂ := h.aux9 (predDef_zero2 X 2)
  simp only [inner__absInfty_eq_zero, inner__absInfty_eq_zero2, Finset.sum_const_zero] at h₁ h₂
  rw [sub5]; linarith
omit [Infinite K] [Algebra (ZMod p) K] in
theorem zero_le29 : 0 ≤ η := dist_nonneg.trans h.imp2
theorem aux25 (i : ℕ) (hi : i ≤ 2) : sub5 (X.f i) (X.h i) (eqGtAbsEq X j c (e p 0)) ≤ 2 * η * nrm X.fieldEqGt := by
  have := h.zero_le29
  have := zero_le_nrm X.fieldEqGt
  interval_cases i
  · exact h.sub_zero_eqGt_zero
  · exact h.sub_one_eqGt_zero.trans_le h.sub_zero_eqGt_zero
  · exact h.sub_le_zero4.trans (by positivity)
theorem abs_inner__zero_add_inner_ : |inner_ (eqGtAbsEq X j c (e p 0)) (X.f 0) + inner_ (eqGtAbsEq X j c (e p 0)) (X.f 1) - (p + 1) * nrm (X.f 0) ^ 2| ≤
    2 * η * nrm X.fieldEqGt := by
  have h₁ := h.sub_zero_eqGt_zero
  have h₂ := X.opposite2.inner__inner__le (eqGtAbsEq X j c (e p 0))
  rw [sub5] at h₁
  rw [h.inner__one_eq_inner_, abs_le]
  constructor <;> linarith
end Zero6

theorem eqEq_ptEmb_absInfty_mapPt (Y : VecImpCovec a) (s : OnePoint (ZMod p)) :
    DefEqEq.eqEq3 (ptEmb p s) (Y.F (absInftyEqGtOne s)) (mapPtEmbEq fun s => X.F (absInftyEqGtOne s)) =
      DefEqEq.eqEq3 (0 : K) (Y.f 0) (mapPtEmbEq fun s => X.F (absInftyEqGtOne s)) := by
  classical
  obtain ⟨g, γ, h₀, hg⟩ := eq421 (a := a) s
  have aux46 : (mapPtEmbEq fun s => X.F (absInftyEqGtOne s)).hom (a.hom g) (a.dimOf g Unit) =
      (mapPtEmbEq fun s => X.F (absInftyEqGtOne s)).fn217 (γ.map (algebraMap (ZMod p) K)) := by
    rw [← mapPt_eq_gt_eq, ← mapPt_eq_gt_smul]
    exact congrArg mapPtEmbEq (funext (hg X))
  have label : FinSystem.fn101 (a.hom g) (a.dimOf g Unit) (Y.f 0) = Y.F (absInftyEqGtOne s) := by
    rw [← h₀, ← hg Y, absInfty_zero_zMod_onePoint_zMod_eq_zero, SysAction.unit2]
  rw [← DefEqEq.eqEq_eq_eqEq7 _ (0 : K) (Y.f 0) (a.hom g) (a.dimOf g Unit), aux46, label, (DefEqEq.inner__eq_inner__and_integralStep_eq _ 0 _ _ _).2.2,
    ← ptEmb_eq_zero_zMod_eq_zero (p := p), ← ptEmb_eq_smul_eq, h₀]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem dist_absInfty_eq_nrm {Y : VecImpCovec a} (hY : X.PredDefEqv 0 (Y.f 0)) (s : OnePoint (ZMod p)) :
    dist (X.F (absInftyEqGtOne s)) (Y.F (absInftyEqGtOne s)) = nrm (Y.f 0 ⊞₂ X.h 0) := by
  obtain ⟨g, hg⟩ := one_zero_eq_absInfty s
  have opposite2 : X.h 0 ⊞₂ X.f 0 = 0 := (eq70 _ _).trans X.opposite2
  rw [← hg, ← X.gLfinNeZeroImpUnit g _ (ne_zero12 0), ← Y.gLfinNeZeroImpUnit g _ (ne_zero12 0), SysAction.unit2, SysAction.unit2, (isometry5 _ _).dist_eq,
    ← Struct39.dist_dist2 opposite2 (struct_zero6 X 0).symm (Struct39.symm ((X.opposite2.eq_pred_iff _).1 hY)), dist_comm,
    show X.F (e p 0) ⊞₂ X.h 0 = 0 from X.opposite2, nrm]
variable {X j c} in
theorem Zero6.aux45 {η : ℝ} (h : Zero6 X j c η) {Y : VecImpCovec a} (hY : X.PredDefEqv 0 (Y.f 0)) :
    Y.fn109 ≤ X.fn109 + 2 * (p + 1) * inner_ (eqGtAbsEq X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) +
      2 * ((p + 1) * nrm (Y.f 0 ⊞₂ X.h 0)) ^ 2 + 4 * (p + 1) * η * nrm X.fieldEqGt := by
  set ξ : CurveReduction p M := mapPtEmbEq fun s => X.F (absInftyEqGtOne s)
  set δ := ((Struct34.frobIter K p).Q j)⁻¹
  have env := ((leInner_mapPt_invFun_mapPt fun s => X.F (absInftyEqGtOne s)).pow_sub_pow_sub2 (leInner_mapPt_invFun_mapPt fun s => Y.F (absInftyEqGtOne s))).2
  simp only [sum_mapPt_invFun_eq, sum_mem_mapPt_eq_sum_ptEmb, invFun_ptEmb_eq, eqEq_ptEmb_absInfty_mapPt, dist_absInfty_eq_nrm X hY, sum_onePoint_zMod_eq_add_one_mul, nrm_mapPt_eq2] at env
  have S := zero_le_nrm X.fieldEqGt
  have h7 := ξ.eqEq_sub_eqEq_le_inner_ j (0 : K) c (Y.f 0)
  rw [unit_eq6 c (h.pred5 _ hY), ← eqGt_zero_eq_mapPt, inner__eq_inner_] at h7
  have subLe := ξ.eqEq_sub_eqEq_le_dist_mul (0 : K) (δ • c.z) (X.f 0)
  rw [nrm_mapPt_eq2, ← nrm_fieldEq_eq_gt] at subLe
  have h6 := inner__sub_inner__le_nrm_mul_dist (eqGtAbsEq X j c (e p 0)) (Y.f 0 ⊞₂ δ • c.z') (Y.f 0 ⊞₂ X.h 0)
  have box := dist_dist2 (Y.f 0) (δ • c.z') (Y.f 0) (X.h 0)
  rw [dist_self, zero_add] at box
  rw [nrm_eqGt_zero_eq] at h6
  have con : DefEqEq.eqEq3 (0 : K) (Y.f 0) ξ - DefEqEq.eqEq3 (0 : K) (X.f 0) ξ ≤
      inner_ (eqGtAbsEq X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) + 2 * η * nrm X.fieldEqGt := by
    nlinarith [mul_le_mul_of_nonneg_right h.imp2 S, mul_le_mul_of_nonneg_left (box.trans h.distFrobIterInv) S]
  have k : (0 : ℝ) ≤ p + 1 := by positivity
  rw [fn109, fn109, nrm_fieldEq_eq_gt Y, nrm_fieldEq_eq_gt X] at *
  nlinarith [mul_le_mul_of_nonneg_left con k]

end NSInvEqAnd
end CoreLib.ModP
