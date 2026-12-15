module

public import Arithmetic.CoreLib.ModP.MapPtEmbEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
open ProjLine
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : FinSystem.{0} K} {a : SysAction (GLfin p) M}
open VecImpCovec
namespace NSInvEqAnd

def eqGt20 (u w : Vec p) (s : OnePoint (ZMod p)) : Vec p := s.elim w fun t => u + t • w
theorem absEq_eq_eqGt_zero (v : Vec p) : absEqGt2 v = eqGt20 (e p 0) (lmapDomainDefCovec succSucc_injectiveTheorem v) := funext fun s => by cases s <;> rfl
theorem absInfty_eq : absInftyEqGtOne = eqGt20 (e p 0) (e p 1) := funext fun s => by cases s <;> rfl
theorem absEq_zero_eq_absInfty : absEqGt2 (e p 0) = absInftyEqGtOne := by rw [absEq_eq_eqGt_zero, absInfty_eq, lmapDomain_eq, succSucc_eq_add_one]
theorem absInfty_zero_zMod_onePoint_zMod_eq_zero : absInftyEqGtOne ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [absInftyEqGtOne]
theorem one_eqGt_eq_eqGt (g : GLfin p) (u w : Vec p) (s) : g.1 (eqGt20 u w s) = eqGt20 (g.1 u) (g.1 w) s := by
  cases s <;> simp [eqGt20]
theorem coordFn_zero_lmapDomain_succSucc (v : Vec p) : coordFn p 0 (lmapDomainDefCovec succSucc_injectiveTheorem v) = 0 :=
  Finsupp.mapDomain_of_notMem_range v 0 (by simp)
theorem absEq_ne_zero {v : Vec p} (fn94 : v ≠ 0) (s) : absEqGt2 v s ≠ 0 := by
  cases s with
  | infty => exact fun h => fn94 (injective4 succSucc_injectiveTheorem (h.trans (map_zero _).symm))
  | coe s => exact fun h => by simpa [absEqGt2, coordFn_zero_lmapDomain_succSucc] using congrArg (coordFn p 0) h
theorem one_zero_eq2 {u : Vec p} {i : ℕ} (h : coordFn p i u = 1) : ∃ g : GLfin p, g.1 (e p 0) = u := by
  obtain ⟨g, hg⟩ := GLfin.eq339 ![u] ![coordFn p i] (by simp [isFinCovec_coordFn]) (by simp [h])
  exact ⟨g, (hg 0).1⟩
theorem one_zero_eq_absInfty (s : OnePoint (ZMod p)) : ∃ g : GLfin p, g.1 (e p 0) = absInftyEqGtOne s := by
  cases s with
  | infty => exact one_zero_eq2 (i := 1) (by simp [absInftyEqGtOne])
  | coe s => exact one_zero_eq2 (i := 0) (by simp [absInftyEqGtOne])
theorem one_zero_eq_and_one_eq {u w : Vec p} {i k : ℕ} (h₁ : coordFn p i u = 1) (h₂ : coordFn p i w = 0) (h₃ : coordFn p k u = 0)
    (h₄ : coordFn p k w = 1) : ∃ g : GLfin p, g.1 (e p 0) = u ∧ g.1 (e p 1) = w := by
  obtain ⟨g, hg⟩ := GLfin.eq339 ![u, w] ![coordFn p i, coordFn p k] (by simp [isFinCovec_coordFn])
    (by simp [h₁, h₂, h₃, h₄])
  exact ⟨g, (hg 0).1, (hg 1).1⟩
theorem theoremG_succSucc_one_absEq (g : GLfin p) (v : Vec p) (s) : (theoremGLfinOne p succSucc_injectiveTheorem g).1 (absEqGt2 v s) = absEqGt2 (g.1 v) s := by
  rw [absEq_eq_eqGt_zero, absEq_eq_eqGt_zero, one_eqGt_eq_eqGt, theoremG_one_lmapDomain_eq, theoremG_one_eq succSucc_injectiveTheorem g (by simp)]

theorem ne_and_ne_and_ne (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  cases s with
  | infty => exact ⟨(0 : ZMod p), (1 : ZMod p), by simp⟩
  | coe s => exact ⟨OnePoint.infty, (s + 1 : ZMod p), by simp⟩
theorem smul_infty_onePoint_eq {r : ZMod p} (hr : r ≠ 0) : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p) :=
  ⟨.mkOfDetNeZero !![r, 0; 0, 1] (by simpa using hr), by simp [OnePoint.smul_infty_eq_ite],
    fun s => by simp [OnePoint.smul_some_eq_ite]⟩
theorem smul_onePoint_zMod_eq : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
      γ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, s ≠ 0 → γ • (s : OnePoint (ZMod p)) = (s⁻¹ : ZMod p) :=
  ⟨.mkOfDetNeZero !![0, 1; 1, 0] (by simp), by simp [OnePoint.smul_infty_eq_ite],
    by simp [OnePoint.smul_some_eq_ite], fun s hs => by simp [OnePoint.smul_some_eq_ite, hs]⟩
theorem eq421 (s : OnePoint (ZMod p)) : ∃ (g : GLfin p) (γ : GL (Fin 2) (ZMod p)),
    γ • ((0 : ZMod p) : OnePoint (ZMod p)) = s ∧
      ∀ (Y : VecImpCovec a) c, a.unit2 g (Y.F (absInftyEqGtOne c)) = Y.F (absInftyEqGtOne (γ • c)) := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := ne_and_ne_and_ne ((0 : ZMod p) : OnePoint (ZMod p))
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := ne_and_ne_and_ne s
  obtain ⟨g, γ, π, hs, -, -, hπ, -, hg⟩ := GLfin.eq_and_eq_and_eq_and_eq h₁ h₂ h₃ h₁' h₂' h₃'
  refine ⟨g, γ, (hπ _).symm.trans hs, fun Y c => ?_⟩
  obtain ⟨⟨r, hr, eq⟩, -⟩ := hg c
  rw [Y.gLfinNeZeroImpUnit g _ (absInfty_ne_zero2 c), eq, Y.zModNeZeroImpSmul r _ hr, hπ]

variable (X : VecImpCovec a)
theorem unit_theoremG_succSucc_zero2 (g : GLfin p) : a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) (X.f 0) = X.f 0 := by
  rw [f, X.gLfinNeZeroImpUnit _ _ (ne_zero12 0), theoremG_one_eq succSucc_injectiveTheorem g (by simp)]
theorem unit_theoremG_succSucc_zero (g : GLfin p) : a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) (X.h 0) = X.h 0 :=
  (X.gLfinImpUnit _ _ (isFinCovec_coordFn 0)).trans (congrArg X.H (aux_theoremG_coordFn_eq succSucc_injectiveTheorem g (by simp)))
theorem unit_theoremAt_eq2 (i k n : ℕ) : a.unit2 (theoremAtSwapTheorem p i k) (X.f n) = X.f (Equiv.swap i k n) := by
  rw [f, X.gLfinNeZeroImpUnit _ _ (ne_zero12 n), theoremAtSwapTheorem, theoremAt_eq_one_eq]
theorem unit_theoremAt_eq (i k n : ℕ) : a.unit2 (theoremAtSwapTheorem p i k) (X.h n) = X.h (Equiv.swap i k n) :=
  (X.gLfinImpUnit _ _ (isFinCovec_coordFn n)).trans (congrArg X.H (aux_theoremAt_eq_coordFn _ _ n))
theorem absEq_smul_eq_absEq {r : ZMod p} (hr : r ≠ 0) {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p)) (v : Vec p) (s) :
    X.F (absEqGt2 (r • v) s) = X.F (absEqGt2 v (γ • s)) := by
  cases s with
  | infty => simp only [h₁, absEqGt2, _root_.map_smul, X.zModNeZeroImpSmul r _ hr]
  | coe s => simp only [h₂, absEqGt2, _root_.map_smul, _root_.smul_smul, mul_comm]
theorem unit_theoremAt_zero_one_eq_smul {γ : GL (Fin 2) (ZMod p)} (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (-1 * s : ZMod p)) (s) :
    a.unit2 (theoremAtSwapTheorem p 0 1) (X.aux44.fn203 s) = X.fn203 (γ • s) := by
  have form := isFinCovec_linearCombination (absInfty_ne_zero2 s)
  have vec := theoremCovec_ne_zero (isFinCovec_absInfty s)
  rw [fn203, fn203, eq_linearCombination, eq_theoremCovec2 X (isFinCovec_absInfty s), SysAction.unit2, smul_eq_smul42, eq551, eq70]
  change _ • (a.unit2 _ _ ⊞₂ a.unit2 _ _) = _
  rw [X.gLfinNeZeroImpUnit _ _ vec, X.gLfinImpUnit _ _ form]
  have he (n) : (theoremAtSwapTheorem p 0 1).1 (e p n) = e p (Equiv.swap 0 1 n) := theoremAt_eq_one_eq _ _ n
  have hs (n) : coordFn p n ∘ₗ (theoremAtSwapTheorem p 0 1).1.symm.toLinearMap = coordFn p (Equiv.swap 0 1 n) := aux_theoremAt_eq_coordFn _ _ n
  cases s with
  | infty => simp [h₁, absInftyEqGtOne, absInftyEqGtCoordFn, he, hs]
  | coe s =>
    have ne : s • e p 0 + (-1 : ZMod p) • e p 1 ≠ 0 := fun h => by simpa using congrArg (coordFn p 1) h
    have vec : theoremCovecIsFinCovec (absInftyEqGtCoordFn (s : OnePoint (ZMod p))) = s • e p 0 + (-1 : ZMod p) • e p 1 := by
      rw [← theoremCovec_linearCombination_eq ne, linearCombination_add_eq_linearCombination, linearCombination_smul_eq_smul, linearCombination_smul_eq_smul, linearCombination_eq_coordFn, linearCombination_eq_coordFn, neg_one_smul,
        ← sub_eq_add_neg]
      rfl
    have neg : (-1 : ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero
    rw [h₂, vec, ← X.zModNeZeroImpSmul (-1) (absInftyEqGtOne _) neg, ← X.zModNeZeroImpSmul2 (-1) (absInftyEqGtCoordFn _) neg]
    simp [absInftyEqGtOne, absInftyEqGtCoordFn, he, hs, linearCombination_add_eq_linearCombination, linearCombination_smul_eq_smul, LinearMap.add_comp, LinearMap.smul_comp, add_comm,
      sub_eq_add_neg]

theorem predDef_zero3 (i : ℕ) : X.PredDefEqv 0 (X.f i) := by
  refine X.zeroAnd13.pred44 (isFinCovec_coordFn 0) (by simp) (ne_zero12 i) ?_
  rcases eq_or_ne 0 i with rfl | hi
  · exact .inr ⟨1, (_root_.one_smul _ _).symm⟩
  · exact .inl (by simp [hi])
theorem predDef_zero2 (i : ℕ) : X.PredDefEqv 0 (X.h i) := by
  refine X.zeroAnd13.pred35 (isFinCovec_coordFn 0) (by simp) (isFinCovec_coordFn i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact .inr ⟨1, (_root_.one_smul _ _).symm⟩
  · exact .inl (by simp [hi])
theorem struct_zero6 (i : ℕ) : Struct39 (X.f 0) (X.h 0) (X.f i) := (X.opposite2.eq_pred_iff _).1 (predDef_zero3 X i)
theorem struct_zero7 (i : ℕ) : Struct39 (X.f 0) (X.h 0) (X.h i) := (X.opposite2.eq_pred_iff _).1 (predDef_zero2 X i)
theorem predDef_zero8 : X.PredDefEqv 0 X.V := (X.opposite2.eq_pred_iff _).2 (Struct39.box X.opposite2 (struct_zero6 X 0) (struct_zero6 X 1))
theorem predDef_zero7 : X.PredDefEqv 0 X.V' := (X.opposite2.eq_pred_iff _).2 (Struct39.box X.opposite2 (struct_zero7 X 0) (struct_zero7 X 1))
theorem pred_absInfty (s) : RFiltration.Pred64 X.V X.V' (X.F (absInftyEqGtOne s)) := (X.zeroAnd13.pred_and_pred_absInfty s).2.1
theorem struct_zero4 : Struct39 X.V X.V' (X.f 0) := by
  have := pred_absInfty X (0 : ZMod p)
  rw [absInfty_zero_zMod_onePoint_zMod_eq_zero] at this
  exact (X.opposite7.eq_pred_iff _).1 this
theorem struct_zero5 : Struct39 X.V X.V' (X.h 0) := (X.opposite7.eq_pred_iff _).1 (X.zeroAnd13.pred_and_pred_absInfty OnePoint.infty).2.2
theorem one_eq_zero8 : X.f 1 = X.h 0 ⊞₂ X.V := by
  rw [eq70, V, eq70 (X.f 0), Struct39.aux340 X.opposite2 (struct_zero6 X 1)]
theorem one_eq_zero7 : X.h 1 = X.f 0 ⊞₂ X.V' := by
  rw [eq70, V', eq70 (X.h 0), Struct39.aux340 ((eq70 _ _).trans X.opposite2) (struct_zero7 X 1).symm]
theorem inner__eq_zero25 (s) : inner_ X.V (X.fn203 s) = 0 := by
  have par (s) : Struct39 X.V X.V' (X.fn203 s) := (X.opposite7.eq_pred_iff _).1 (X.zeroAnd13.pred_and_pred_absInfty s).1
  have pair {s t} (h : s ≠ t) : inner_ X.V (X.fn203 s) + inner_ X.V (X.fn203 t) = 0 := by
    rw [← Struct39.inner__eq_inner__add_inner_2 X.opposite7 (par s) (par t), show X.fn203 s ⊞₂ X.fn203 t = 0 from X.opposite13 h, inner__zero_eq_zero3]
  obtain ⟨t, u, h₁, h₂, h₃⟩ := ne_and_ne_and_ne s
  linarith [pair h₁, pair h₂, pair h₃]
theorem inner__absInfty_eq_nrm (s) : inner_ (X.F (absInftyEqGtOne s)) X.V = nrm (X.f 0) ^ 2 := by
  have par : Struct39 X.V X.V' (X.fn203 s) := (X.opposite7.eq_pred_iff _).1 (X.zeroAnd13.pred_and_pred_absInfty s).1
  have h6 : nrm X.V ^ 2 = 2 * nrm (X.f 0) ^ 2 := by
    rw [V, nrm_pow_eq_nrm_pow_add_nrm, X.inner_ZeroOneEqZero, X.nrm_eq2 (ne_zero12 1)]; ring
  rw [← (X.one_div_ge_zero_smul_eq2 s).1, inner__eq_inner_, Struct39.inner__eq_inner__add_inner_2 X.opposite7 par ((struct50 X.opposite7).smul _), inner__eq_zero25,
    inner__smul_eq_mul_inner_2, inner__eq_nrm_pow2, h6]
  push_cast; ring
theorem inner__absInfty_eq_zero (s) : inner_ (X.F (absInftyEqGtOne s)) (X.f 2) = 0 := by
  obtain ⟨g, h₀, h₁⟩ : ∃ g : GLfin p, g.1 (e p 0) = absInftyEqGtOne s ∧ g.1 (e p 1) = e p 2 := by
    cases s with
    | infty => exact one_zero_eq_and_one_eq (i := 1) (k := 2) (by simp [absInftyEqGtOne]) (by simp) (by simp [absInftyEqGtOne]) (by simp)
    | coe s => exact one_zero_eq_and_one_eq (i := 0) (k := 2) (by simp [absInftyEqGtOne]) (by simp) (by simp [absInftyEqGtOne]) (by simp)
  rw [f, ← h₀, ← h₁, ← X.gLfinNeZeroImpUnit _ _ (ne_zero12 0), ← X.gLfinNeZeroImpUnit _ _ (ne_zero12 1), SysAction.unit2, SysAction.unit2, inner__eq_inner_15, X.inner_ZeroOneEqZero]
theorem inner__absInfty_eq_zero2 (s) : inner_ (X.F (absInftyEqGtOne s)) (X.h 2) = 0 := by
  classical
  rw [h, X.zeroAnd13.inner__eq_sub (isFinCovec_coordFn 2) (absInfty_ne_zero2 s), ite_eq_left (by cases s <;> simp [absInftyEqGtOne])]

end NSInvEqAnd
end CoreLib.ModP
