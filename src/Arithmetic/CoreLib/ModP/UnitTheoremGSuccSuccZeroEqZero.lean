module

public import Arithmetic.CoreLib.ModP.UnitTheoremGSuccSuccEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

section Central
variable {K : Type} [Field K] {G : Type} [Group G] {M : FinSystem.{0} K} {a : SysAction G M}

theorem SysAction.inner__unit_eq_inner_2 (a : SysAction G M) (g : G) (x y : M.F) : inner_ (a.unit2 g x) (a.unit2 g y) = inner_ x y := inner__eq_inner_15 _ _ x y

theorem SysAction.inner__unit_eq_inner_ {u : M.F} (hu : ∀ g, a.unit2 g u = u) (g : G) (x : M.F) : inner_ (a.unit2 g x) u = inner_ x u := by
  rw [← a.inner__unit_eq_inner_2 g x u, hu]

theorem Struct3.aux503 (hc : Struct3 a) {u : M.F} (hu : ∀ g, a.unit2 g u = u) :
    ∃ (N : FinSystem.{0} K) (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
      (h : ∀ ι [Fintype ι] (A : M.Sub ι), FinSystem.dimOf (M := N) (φ.app ι A) = FinSystem.dimOf A) (n n' : N.F),
      RFiltration.Opposite n n' ∧ nrm n = nrm u ∧ (∀ x, RFiltration.Pred64 n n' (FinSystem.fn101 φ (h Unit) x)) ∧
        ∀ x, inner_ (FinSystem.fn101 φ (h Unit) x) n = -inner_ x u := by
  obtain ⟨N, φ, h, u', opposite2, pred5⟩ := hc u hu
  refine ⟨N, φ, h, u', _, (eq70 _ _).trans opposite2, ?_, fun x t => (add_comm _ _).trans (pred5 x t), fun x => ?_⟩
  · rw [(nrm_eq_nrm_and opposite2).1, nrm_eq_nrm16]
  · have := (opposite2.eq_pred_iff _).1 (pred5 x)
    rw [inner__eq_inner_15] at this
    linarith

theorem Struct3.inner__le_inner__add (hc : Struct3 a) {u : M.F} (hu : ∀ g, a.unit2 g u = u) (x y : M.F) :
    inner_ (x ⊞₂ y) u ≤ inner_ x u + inner_ y u := by
  obtain ⟨N, φ, h, n, n', -, -, -, e⟩ := hc.aux503 hu
  have := inner__add_inner__inner_ n (FinSystem.fn101 φ (h Unit) x) (FinSystem.fn101 φ (h Unit) y)
  simp only [← eq551, inner__eq_inner_ n, e] at this
  linarith

theorem Struct3.isClosedConvex_abs_inner__le (hc : Struct3 a) {u : M.F} (hu : ∀ g, a.unit2 g u = u) {t : ℝ} (ht : 0 ≤ t) :
    IsClosedConvex {x | inner_ x u ≤ t} := by
  refine ⟨isClosed_le (continuous_eq_gt_inner__one.comp (continuous_id.prodMk continuous_const)) continuous_const,
    fun x hx y hy s hs => ?_, 0, by simpa using ht⟩
  have := hc.inner__le_inner__add hu ((1 - s).toNNReal • x) (s.toNNReal • y)
  rw [← geodPt_eq_one_sub_toNNReal_smul_toNNReal x y hs, inner__smul_eq_mul_inner_, inner__smul_eq_mul_inner_, Real.coe_toNNReal _ hs.1,
    Real.coe_toNNReal _ (sub_nonneg.2 hs.2)] at this
  have h₁ := mul_le_mul_of_nonneg_left (show inner_ x u ≤ t from hx) (sub_nonneg.2 hs.2)
  have h₂ := mul_le_mul_of_nonneg_left (show inner_ y u ≤ t from hy) hs.1
  change inner_ (geodPt x y s) u ≤ t
  linarith
end Central

section Sec123
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} K} {a : SysAction (GLfin p) M}

theorem theoremAt_one_eq (i j : ℕ) : (theoremAtSwapTheorem p i j).1 (e p i) = e p j := by
  rw [theoremAtSwapTheorem, theoremAt_eq_one_eq, Equiv.swap_apply_left]

theorem aux_theoremAt_coordFn_eq (i j : ℕ) : aux49 (theoremAtSwapTheorem p i j) (coordFn p i) = coordFn p j := by
  rw [theoremAtSwapTheorem, aux_theoremAt_eq_coordFn, Equiv.swap_apply_left]

theorem VecImpCovec.unit_theoremAt_eq2 (X : VecImpCovec a) (n : ℕ) : a.unit2 (theoremAtSwapTheorem p 0 n) (X.f 0) = X.f n := by
  rw [X.gLfinNeZeroImpUnit _ _ (ne_zero12 0), theoremAt_one_eq]

theorem VecImpCovec.unit_theoremAt_eq (X : VecImpCovec a) (n : ℕ) : a.unit2 (theoremAtSwapTheorem p 0 n) (X.h 0) = X.h n := by
  rw [X.gLfinImpUnit _ _ (isFinCovec_coordFn 0)]
  exact congrArg X.H (aux_theoremAt_coordFn_eq 0 n)

theorem GLfin.one_zero_eq2 {v : Vec p} (fn94 : v ≠ 0) : ∃ g : GLfin p, g.1 (e p 0) = v := by
  obtain ⟨φ, hφ, h⟩ := covec_isFinCovec_and_eq (fun _ : Fin 1 => v) (linearIndependent_unique_iff.2 fn94)
  obtain ⟨g, hg⟩ := GLfin.eq339 _ φ hφ h
  exact ⟨g, (hg 0).1⟩

theorem VecImpCovec.ne_zero_inner__le (X : VecImpCovec a) {u : M.F} (hu : ∀ g, a.unit2 g u = u) :
    (∀ v ≠ 0, inner_ (X.F v) u ≤ 0) ∧ inner_ (X.h 0) u ≤ 0 := by
  have norm := fun n => X.nrm_absZero_eq_gt_pow_eq_nrm (Function.Embedding.refl ℕ) n
  refine ⟨fun v fn94 => ?_, le_zero9 (x := X.h) (ξ := u) (fun n => (norm n).2.le) fun n => ?_⟩
  · obtain ⟨g, rfl⟩ := GLfin.one_zero_eq2 fn94
    rw [← X.gLfinNeZeroImpUnit g _ (ne_zero12 0), SysAction.inner__unit_eq_inner_ hu]
    refine le_zero9 (x := X.f) (ξ := u) (fun n => (norm n).1.le) fun n => ?_
    rw [← X.unit_theoremAt_eq2 n, SysAction.inner__unit_eq_inner_ hu]
  · rw [← X.unit_theoremAt_eq n, SysAction.inner__unit_eq_inner_ hu]

variable {w : M.F} (hw : ∀ g, a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) w = w)
include hw

theorem unit_eq_unit_theoremAt {g : GLfin p} {n : ℕ} (h : g.1 (e p 0) = e p n) (h' : aux49 g (coordFn p 0) = coordFn p n) :
    a.unit2 g w = a.unit2 (theoremAtSwapTheorem p 0 n) w := by
  obtain ⟨g', e⟩ := theoremG_succSucc_eq ((theoremAtSwapTheorem p 0 n)⁻¹ * g)
    ((theoremAtSwapTheorem p 0 n).1.symm_apply_eq.2 (h.trans (theoremAt_one_eq 0 n).symm)) (LinearMap.ext fun v => by
      have h₁ := LinearMap.congr_fun h' ((theoremAtSwapTheorem p 0 n).1 v)
      have h₂ := LinearMap.congr_fun (aux_theoremAt_coordFn_eq 0 n) ((theoremAtSwapTheorem p 0 n).1 v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h₁ h₂
      exact h₁.trans h₂.symm)
  rw [← mul_inv_cancel_left (theoremAtSwapTheorem p 0 n) g, SysAction.unit_mul_eq_unit, ← e, hw]

theorem unit_theoremAt_zero_eq {g : GLfin p} {m n : ℕ} (h : g.1 (e p m) = e p n) (h' : aux49 g (coordFn p m) = coordFn p n) :
    a.unit2 g (a.unit2 (theoremAtSwapTheorem p 0 m) w) = a.unit2 (theoremAtSwapTheorem p 0 n) w := by
  rw [← SysAction.unit_mul_eq_unit]
  exact unit_eq_unit_theoremAt hw ((congrArg g.1 (theoremAt_one_eq 0 m)).trans h)
    ((congrArg (aux49 g) (aux_theoremAt_coordFn_eq 0 m)).trans h')

theorem existsImp_eq_gt_unit : ExistsImpIsometry fun n => a.unit2 (theoremAtSwapTheorem p 0 n) w := fun i j =>
  ⟨a.unit2 (theoremAtSwapTheorem p i j), isometry5 _ _, smul_eq_smul42 _ _, fun n =>
    unit_theoremAt_zero_eq hw (theoremAt_eq_one_eq _ _ n) (aux_theoremAt_eq_coordFn _ _ n)⟩

theorem unit_eq_gt_unit_theoremAt_zero_eq (g : GLfin p) :
    a.unit2 g (eq16 fun n => a.unit2 (theoremAtSwapTheorem p 0 n) w) = eq16 fun n => a.unit2 (theoremAtSwapTheorem p 0 n) w := by
  refine (existsImp_eq_gt_unit hw).eq451 (isometry5 _ _) ?_
  filter_upwards [g.2, GLfin.aux_coordFn_eq_coordFn g] with n h h' using unit_theoremAt_zero_eq hw h h'

theorem inner__unit_theoremAt_zero {z : M.F} (hz : ∀ g, a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) z = z) :
    inner_ z (a.unit2 (theoremAtSwapTheorem p 0 1) w) ≤ inner_ z (eq16 fun n => a.unit2 (theoremAtSwapTheorem p 0 n) w) := by
  rw [inner__eq_inner_ z (eq16 _)]
  refine (existsImp_eq_gt_unit hw).le_inner_4 ((eventually_ge_atTop 1).mono fun n hn => le_of_eq ?_)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e : theoremGLfinOne p succSucc_injectiveTheorem (theoremAtSwapTheorem p 0 n) = theoremAtSwapTheorem p 1 (n + 1) := theoremG_theoremAt_eq_theoremAt succSucc_injectiveTheorem 0 n
  rw [← a.inner__unit_eq_inner_2 (theoremAtSwapTheorem p 1 (n + 1)), unit_theoremAt_zero_eq hw (theoremAt_one_eq 1 _) (aux_theoremAt_coordFn_eq 1 _), ← e, hz, inner__eq_inner_]
end Sec123

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FinSystem.{0} K} {a : SysAction (GLfin p) M} {X : VecImpCovec a} {ε : ℝ} (Φ : Imp2 X ε)

theorem Imp2.inner__zero_le_mul (hc : Struct3 a) (hΦ : Φ.Pred ε) {u : M.F} (hu : ∀ g, a.unit2 g u = u) :
    inner_ Φ.zero5 u ≤ ε * nrm u := by
  obtain ⟨hF, hH⟩ := X.ne_zero_inner__le hu
  have h₀ : inner_ Φ.H₀ u ≤ ε * nrm u := by
    obtain ⟨N, φ, h, n, n', opposite2, norm, pred5, e⟩ := hc.aux503 hu
    have pos := hΦ N φ h n n' opposite2 pred5
    simp only [e, norm] at pos
    have : 0 ≤ ∑ s, -inner_ (X.F (absInftyEqGtOne s)) u := Finset.sum_nonneg fun s _ => neg_nonneg.2 (hF _ (absInfty_ne_zero2 s))
    linarith
  have hb : inner_ Φ.b u ≤ ε * nrm u := by
    refine Φ.aux65.mem52 (hc.isClosedConvex_abs_inner__le hu (mul_nonneg ((abs_nonneg _).trans Φ.norm) (zero_le_nrm u)))
      (.of_forall fun n => ?_)
    have e : a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem (theoremAtSwapTheorem p 0 n)) Φ.H₀ = Φ.H (e p n) := by
      rw [Φ.gLfinImpUnit _ _ (ne_zero12 0), theoremAt_one_eq]
    rwa [Set.mem_ofPred_eq, ← e, SysAction.inner__unit_eq_inner_ hu]
  have := hc.inner__le_inner__add hu Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  rw [inner__smul_eq_mul_inner_] at this
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg (((p : ℝ≥0) + 1) / 2)) hH
  exact this.trans (by linarith)

theorem Imp2.unit_theoremG_succSucc_zero_eq_zero {ε' : ℝ} (Ψ : Imp2 X.aux44 ε') (g : GLfin p) : a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) Ψ.zero5 = Ψ.zero5 := by
  have := Ψ.unit_theoremG_succSucc_zero5 (fn119 p g)
  rwa [SysAction.comp_unit_eq_unit, theoremG_eq_theoremG, eq557] at this

end CoreLib.ModP
