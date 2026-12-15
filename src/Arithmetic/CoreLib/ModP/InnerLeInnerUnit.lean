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

section Sec49
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem dist_unit_pow_le (d : FinSystem.FintypeSubImp M N) (x y : M.F) :
    dist (d.unit2 (x ⊞₂ y)) (d.unit2 x ⊞₂ d.unit2 y) ^ 2 ≤ 2 * (inner_ (d.unit2 x) (d.unit2 y) - inner_ x y) := by
  have self (u v : M.F) : inner_ (u ⊞₂ v) u = nrm u ^ 2 + inner_ u v := by
    rw [inner_, dist_comm, dist_eq_nrm2, nrm_pow_eq_nrm_pow_add_nrm]; ring
  have h₁ := inner__le_inner__unit3 d (x ⊞₂ y) x
  have h₂ := inner__le_inner__unit3 d (x ⊞₂ y) y
  have h₃ := inner__add_inner__inner_ (d.unit2 (x ⊞₂ y)) (d.unit2 x) (d.unit2 y)
  rw [self] at h₁
  rw [eq70 x, self, eq70 y, inner__eq_inner_ y] at h₂
  rw [dist_pow_eq_pow_add, nrm_pow_eq_nrm_pow_add_nrm, nrm_unit_eq_nrm3, nrm_unit_eq_nrm3, nrm_unit_eq_nrm3, nrm_pow_eq_nrm_pow_add_nrm]
  linarith
variable (c : OppositePair M) {x x' : M.F} (hx : RFiltration.Pred64 c.z c.z' x) (hx' : RFiltration.Pred64 c.z c.z' x') (y : M.F)
include hx
theorem inner__le_inner__unit2 : inner_ y x ≤ inner_ (c.eq54.unit2 y) x := by
  simpa only [unit_eq6 c hx] using inner__le_inner__unit3 c.eq54 y x
include hx'
theorem sub_unit_le_sub : sub5 x x' (c.eq54.unit2 y) ≤ sub5 x x' y := by
  rw [sub5, sub5]; linarith [inner__le_inner__unit2 c hx y, inner__le_inner__unit2 c hx' y]
omit hx in
theorem inner__unit_le_inner_ (opposite2 : RFiltration.Opposite x x') : inner_ (c.eq54.unit2 y) x ≤ inner_ y x + sub5 x x' y := by
  rw [sub5]; linarith [inner__le_inner__unit2 c hx' y, opposite2.inner__inner__le (c.eq54.unit2 y)]
end Sec49

structure InvEqAnd (X : VecImpCovec a) (c : OppositePair M) : Prop where
  inv : ∀ g, a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) c.z = c.z ∧ a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) c.z' = c.z'
  pred5 : ∀ i ≤ 1, RFiltration.Pred64 c.z c.z' (X.f i) ∧ RFiltration.Pred64 c.z c.z' (X.h i)
namespace InvEqAnd
variable {X : VecImpCovec a} {c : OppositePair M} (h : InvEqAnd X c) {η : ℝ} (Φ : Imp2 X η)
include h
omit [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem unit_theoremG_succSucc_unit (g : GLfin p) (y : M.F) :
    a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) (c.eq54.unit2 y) = c.eq54.unit2 (a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) y) :=
  unit_eq_unit20 c _ _ c (h.inv g).1.symm (h.inv g).2.symm y
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem pred_and_pred3 (i : ℕ) (hi : i ≤ 2) : RFiltration.Pred64 c.z c.z' (X.f i) ∧ RFiltration.Pred64 c.z c.z' (X.h i) := by
  rcases hi.lt_or_eq with hi | rfl
  · exact h.pred5 i (by omega)
  have swap : theoremGLfinOne p succSucc_injectiveTheorem (theoremAtSwapTheorem p 0 1) = theoremAtSwapTheorem p 1 2 := theoremG_theoremAt_eq_theoremAt succSucc_injectiveTheorem 0 1
  obtain ⟨hz, hz'⟩ := h.inv (theoremAtSwapTheorem p 0 1)
  have hf := unit_theoremAt_eq2 X 1 2 1
  have hh := unit_theoremAt_eq X 1 2 1
  rw [swap] at hz hz'
  rw [Equiv.swap_apply_left] at hf hh
  rw [← hz, ← hz', ← hf, ← hh]
  exact ⟨(pred82 _ _).2 (h.pred5 1 le_rfl).1, (pred82 _ _).2 (h.pred5 1 le_rfl).2⟩
theorem aux25 (i : ℕ) (hi : i ≤ 2) : sub5 (X.f i) (X.h i) (c.eq54.unit2 Φ.H₀) ≤ η :=
  (sub_unit_le_sub c (h.pred_and_pred3 i hi).1 (h.pred_and_pred3 i hi).2 _).trans (Φ.aux25 i hi)
theorem abs_inner__zero_add_inner_ : |inner_ (c.eq54.unit2 Φ.H₀) (X.f 0) + inner_ (c.eq54.unit2 Φ.H₀) (X.f 1) - (p + 1) * nrm (X.f 0) ^ 2| ≤
    3 * η := by
  obtain ⟨f₀, h₀⟩ := h.pred5 0 zero_le_one
  obtain ⟨f₁, h₁⟩ := h.pred5 1 le_rfl
  have opposite2 : RFiltration.Opposite (X.f 1) (X.h 1) := X.aux482 (isFinCovec_coordFn 1) (by simp)
  obtain ⟨lo, hi⟩ := abs_le.1 Φ.absInner_Zero
  rw [abs_le]
  constructor <;> linarith [inner__le_inner__unit2 c f₀ Φ.H₀, inner__le_inner__unit2 c f₁ Φ.H₀, inner__unit_le_inner_ c h₀ Φ.H₀ X.opposite2,
    inner__unit_le_inner_ c h₁ Φ.H₀ opposite2, Φ.aux25 0 (by omega), Φ.aux25 1 (by omega)]
omit h in
theorem sub_zero_absInfty_le (s) : sub5 (X.f 0) (X.h 0) (Φ.H (absInftyEqGtOne s)) ≤ η ∧ nrm (Φ.H (absInftyEqGtOne s)) ≤ nrm X.fieldEqGt + η := by
  obtain ⟨g, hg⟩ := one_zero_eq_absInfty s
  rw [← hg, ← Φ.gLfinImpUnit g _ (ne_zero12 0)]
  refine ⟨?_, by rw [SysAction.unit2, nrm_eq_nrm16]; linarith [(abs_le.1 Φ.norm).2]⟩
  rw [← unit_theoremG_succSucc_zero2 X g, ← unit_theoremG_succSucc_zero X g]
  simpa only [sub5, SysAction.unit2, inner__eq_inner_15] using Φ.aux25 0 (by omega)
theorem dist_unit_absInfty_smul {t : ℝ≥0} (ht : t ≤ 1) (s) :
    dist (c.eq54.unit2 (Φ.H (absInftyEqGtOne s) ⊞₂ t • X.h 0)) (c.eq54.unit2 (Φ.H (absInftyEqGtOne s)) ⊞₂ t • X.h 0) ≤ √(2 * η) := by
  obtain ⟨f₀, h₀⟩ := h.pred5 0 zero_le_one
  have box := dist_unit_pow_le c.eq54 (Φ.H (absInftyEqGtOne s)) (t • X.h 0)
  have sumMemTheorem := inner__unit_le_inner_ c f₀ (Φ.H (absInftyEqGtOne s)) ((eq70 _ _).trans X.opposite2)
  have h6 := (sub_zero_absInfty_le Φ s).1
  have hη : 0 ≤ η := (abs_nonneg _).trans Φ.mean
  have ht' : (t : ℝ) ≤ 1 := ht
  rw [unit_smul_eq_smul3, unit_eq6 c h₀, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2] at box
  rw [sub5] at sumMemTheorem h6
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [t.coe_nonneg]
variable [IsAlgClosed K]
theorem aux38 (hM : M.totalOf = 1) : (p ^ 2 + p + 1) * (X.fn109 - p * nrm (X.f 0) ^ 2) ≤
    fn233 (fun s => c.eq54.unit2 (Φ.H (absInftyEqGtOne s)) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      (η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (nrm X.fieldEqGt + η + nrm (X.f 0)))) := by
  set t : ℝ≥0 := p / (p + 1)
  have ht : t ≤ 1 := div_le_one_of_le₀ le_self_add zero_le
  have count := Φ.aux38
  set T := fn233 fun s => Φ.H (absInftyEqGtOne s) ⊞₂ t • X.h 0
  set T' := fn233 fun s => c.eq54.unit2 (Φ.H (absInftyEqGtOne s)) ⊞₂ t • X.h 0
  have imp2 : T ≤ T' + (p + 1) * √(2 * η) := by
    refine (le_eq_gt_unit hM c.eq54 _).trans ((le_add_sum_dist2 _ _).trans (add_le_add le_rfl ?_))
    exact (Finset.sum_le_sum fun s _ => h.dist_unit_absInfty_smul Φ ht s).trans_eq (sum_onePoint_zMod_eq_add_one_mul _)
  have label (s) : nrm (Φ.H (absInftyEqGtOne s) ⊞₂ t • X.h 0) ≤ nrm X.fieldEqGt + η + nrm (X.f 0) := by
    have := dist_dist2 (Φ.H (absInftyEqGtOne s)) (t • X.h 0) 0 0
    rw [zero_eq, ← nrm, ← nrm, ← nrm, nrm_smul_eq_mul_nrm, X.nrm_eq_nrm6 (isFinCovec_coordFn 0)] at this
    linarith [(sub_zero_absInfty_le Φ s).2, mul_le_of_le_one_left (zero_le_nrm (X.f 0)) (show (t : ℝ) ≤ 1 from ht)]
  have bound : T ≤ (p + 1) * (nrm X.fieldEqGt + η + nrm (X.f 0)) :=
    (le_sum_nrm _).trans ((Finset.sum_le_sum fun s _ => label s).trans_eq (sum_onePoint_zMod_eq_add_one_mul _))
  have hT : 0 ≤ T := zero_le_nrm _
  have hu : 0 ≤ (p + 1) * √(2 * η) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left bound hu, mul_le_mul_of_nonneg_left imp2 hT, sq_nonneg (T - T')]
end InvEqAnd

theorem inner__le_inner__unit (c : OppositePair M) (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
    (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A) {n n' : N.F} (hn : RFiltration.Opposite n n')
    (hk : ∀ x, RFiltration.Pred64 n n' (FinSystem.fn101 φ hφ x)) (y : M.F) :
    inner_ (FinSystem.fn101 φ hφ y) n ≤ inner_ (FinSystem.fn101 φ hφ (c.eq54.unit2 y)) n := by
  obtain ⟨c', hz, hz'⟩ := eq_and_eq8 c φ hφ
  rw [unit_eq_unit20 c φ hφ c' hz hz']
  exact inner__le_inner__unit2 c' (pred_and_pred2 c'.opposite2 hn (hz ▸ hk _) (hz' ▸ hk _)).1 _

theorem le101 {E : ℝ → ℝ} (hE : Continuous E) (h0 : E 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, E η ≤ ε :=
  ((hE.tendsto' 0 0 h0).eventually (eventually_le_nhds hε)).filter_mono nhdsWithin_le_nhds

end NSInvEqAnd
end CoreLib.ModP
