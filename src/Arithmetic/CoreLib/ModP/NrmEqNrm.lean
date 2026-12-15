module

public import Arithmetic.CoreLib.ModP.Box

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} K} {a : SysAction (GLfin p) M}

theorem card_onePoint_zMod_eq_add_one : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  Fintype.card_option.trans (congrArg (· + 1) (ZMod.card p))
theorem ne_and_ne_and (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  classical
  obtain ⟨t, ht, u, hu, h⟩ := Finset.one_lt_card.1 (show 1 < (Finset.univ.erase s).card by
    have := (Fact.out : p.Prime).two_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, card_onePoint_zMod_eq_add_one]; omega)
  exact ⟨t, u, (Finset.ne_of_mem_erase ht).symm, (Finset.ne_of_mem_erase hu).symm, h⟩
theorem SysAction.dist_unit_eq_dist {G : Type} [Group G] (a : SysAction G M) (g : G) (x y : M.F) :
    dist (a.unit2 g x) (a.unit2 g y) = dist x y := (isometry5 _ _).dist_eq x y

namespace VecImpCovec
variable {X Y : VecImpCovec a}
theorem unit_eq_one_div (X : VecImpCovec a) (g : GLfin p) (s) :
    a.unit2 g (X.fn203 s) = (1 / 2 : ℝ≥0) • (X.F (g.1 (absInftyEqGtOne s)) ⊞₂ X.H (aux49 g (absInftyEqGtCoordFn s))) := by
  rw [← X.gLfinNeZeroImpUnit g _ (absInfty_ne_zero2 s), ← X.gLfinImpUnit g _ (isFinCovec_absInfty s), fn203, SysAction.unit2, smul_eq_smul42, eq551]
  rfl
theorem unit_eq2 (s s' : OnePoint (ZMod p)) :
    ∃ g : GLfin p, ∀ X : VecImpCovec a, a.unit2 g (X.fn203 s) = X.fn203 s' := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := ne_and_ne_and s
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := ne_and_ne_and s'
  obtain ⟨g, -, π, hs, -, -, -, -, h⟩ := GLfin.eq_and_eq_and_eq_and_eq h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨⟨r, hr, e⟩, r', hr', e'⟩ := h s
  exact ⟨g, fun X => by rw [unit_eq_one_div, e, e', X.zModNeZeroImpSmul r _ hr, X.zModNeZeroImpSmul2 r' _ hr', hs, fn203]⟩
theorem dist_eq_dist14 (X Y : VecImpCovec a) (s s') : dist (X.fn203 s) (Y.fn203 s) = dist (X.fn203 s') (Y.fn203 s') := by
  obtain ⟨g, h⟩ := unit_eq2 (a := a) s s'
  rw [← h, ← h, SysAction.dist_unit_eq_dist]
theorem nrm_pow_eq_nrm_pow_div (X : VecImpCovec a) (s) : nrm (X.fn203 s) ^ 2 = nrm (X.f 0) ^ 2 / 2 := by
  classical
  rw [← inner__eq_nrm_pow2, X.zeroAnd13.inner__eq_div_sub, ite_eq_left rfl, eq63, inner__eq_nrm_pow2]
theorem nrm_eq_nrm10 (X : VecImpCovec a) (s s') : nrm (X.fn203 s) = nrm (X.fn203 s') :=
  (sq_eq_sq₀ (zero_le_nrm _) (zero_le_nrm _)).1 (by rw [nrm_pow_eq_nrm_pow_div, nrm_pow_eq_nrm_pow_div])
theorem ZeroAndZero.inner__eq_div2 (h : ZeroAndZero X Y) (s) : inner_ (X.fn203 s) (Y.fn203 s) = eq63 X Y / 2 := by
  classical
  rw [h.inner__eq_div_sub, ite_eq_left rfl]
theorem ZeroAndZero.inner__eq_zero26 (h : ZeroAndZero X Y) (h0 : eq63 X Y = 0) (s t) : inner_ (X.fn203 s) (Y.fn203 t) = 0 := by
  classical
  rw [h.inner__eq_div_sub, h0]
  simp
theorem nrm_pow_eq_mul_nrm_zero_pow (X : VecImpCovec a) : nrm X.V ^ 2 = 2 * nrm (X.f 0) ^ 2 := by
  rw [V, nrm_pow_eq_nrm_pow_add_nrm, X.inner_ZeroOneEqZero, X.nrm_eq2 (ne_zero12 1)]
  ring
theorem inner__one_div_ge (X : VecImpCovec a) (s) : inner_ (X.fn203 s) ((1 / 2 : ℝ≥0) • X.V) = 0 := by
  have h := nrm_pow_eq_nrm_pow_add_nrm (X.fn203 s) ((1 / 2 : ℝ≥0) • X.V)
  rw [(X.one_div_ge_zero_smul_eq2 s).1, X.nrm_eq2 (absInfty_ne_zero2 s), nrm_pow_eq_nrm_pow_div, nrm_smul_eq_mul_nrm, mul_pow, nrm_pow_eq_mul_nrm_zero_pow] at h
  push_cast at h
  linarith
theorem dist_le_dist_zero (X Y : VecImpCovec a) (s) :
    dist (X.fn203 s) (Y.fn203 s) ≤ (dist (X.f 0) (Y.f 0) + dist (X.h 0) (Y.h 0)) / 2 := by
  have h₁ : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    have e : (theoremAtSwapTheorem p 0 1).1 (e p 0) = e p 1 := by simp [theoremAtSwapTheorem]
    rw [f, f, ← e, ← X.gLfinNeZeroImpUnit _ _ (ne_zero12 0), ← Y.gLfinNeZeroImpUnit _ _ (ne_zero12 0), SysAction.dist_unit_eq_dist]
  have h₂ := dist_dist2 (X.f 1) (X.h 0) (Y.f 1) (Y.h 0)
  rw [dist_eq_dist14 X Y s OnePoint.infty, fn203, fn203, MetricCone.dist_smul_eq_mul_dist]
  change _ * dist (X.f 1 ⊞₂ X.h 0) (Y.f 1 ⊞₂ Y.h 0) ≤ _
  push_cast
  linarith
theorem eq_unit3 (ι : ℕ ↪ ℕ) : ∃ g : GLfin p, ∀ (X : VecImpCovec a) s, (X.eq52 ι).fn203 s = a.unit2 g (X.fn203 s) := by
  obtain ⟨g, hg⟩ := GLfin.eq339 (p := p) (n := 2) (fun i => e p (ι i)) (fun i => coordFn p (ι i))
    (fun i => isFinCovec_coordFn _) fun i j => by simp [Fin.val_inj]
  have h₀ := hg 0
  have h₁ := hg 1
  simp only [Fin.val_zero, Fin.val_one] at h₀ h₁
  have fn94 : ∀ s, g.1 (absInftyEqGtOne s) = lmapDomainDefCovec ι (absInftyEqGtOne s) := by
    rintro (_ | s)
    · exact h₁.1.trans (lmapDomain_eq ι 1).symm
    · change g.1 (e p 0 + s • e p 1) = lmapDomainDefCovec ι (e p 0 + s • e p 1)
      rw [map_add, map_add, _root_.map_smul, _root_.map_smul, h₀.1, h₁.1, lmapDomain_eq, lmapDomain_eq]
  have hφ : ∀ s, aux49 g (absInftyEqGtCoordFn s) = fn174 ι (absInftyEqGtCoordFn s) := by
    rintro (_ | s)
    · exact h₀.2.trans (coordFn_eq_coordFn ι 0).symm
    · change aux49 g (s • coordFn p 0 - coordFn p 1) = fn174 ι (s • coordFn p 0 - coordFn p 1)
      rw [← coordFn_eq_coordFn] at h₀ h₁
      rw [aux49, fn174, LinearMap.sub_comp, LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.smul_comp]
      exact congrArg₂ (s • · - ·) h₀.2 h₁.2
  exact ⟨g, fun X s => by rw [unit_eq_one_div, fn94, hφ]; rfl⟩
end VecImpCovec

end CoreLib.ModP
