module

public import Arithmetic.CoreLib.ModP.Box
public import Arithmetic.CoreLib.RFiltration.InnerEqSubInner

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSAnd3
open MetricCone Convexity

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FinSystem.{0} K}

section Action
variable {Γ : Type} [Group Γ] (a : SysAction Γ M) (g : Γ)
theorem isometry_unit2 : Isometry (a.unit2 g) := isometry5 _ _
theorem inner__unit_eq_inner_6 (x y : M.F) : inner_ (a.unit2 g x) (a.unit2 g y) = inner_ x y := inner__eq_inner_15 _ _ x y
theorem nrm_unit_eq_nrm (x : M.F) : nrm (a.unit2 g x) = nrm x := nrm_eq_nrm16 _ _ x
theorem unit_eq_unit11 (x y : M.F) : a.unit2 g (x ⊞₂ y) = a.unit2 g x ⊞₂ a.unit2 g y := eq551 _ _ x y
theorem smul_eq_smul40 (t : ℝ≥0) (x : M.F) : a.unit2 g (t • x) = t • a.unit2 g x := smul_eq_smul42 _ _ t x
theorem unit_average_eq_average2 (x : M.F) : (a.unit2 g x).average = x.average := average_eq_average4 _ _ x
theorem pred_unit3 {x y z : M.F} (h : RFiltration.Pred64 x y z) : RFiltration.Pred64 (a.unit2 g x) (a.unit2 g y) (a.unit2 g z) :=
  (pred82 _ _).2 h
end Action

theorem one_zero_eq_and_aux_coordFn_zero {v : Vec p} {ψ : Covec p} (hψ : IsFinCovec p ψ) (h : ψ v = 1) :
    ∃ g : GLfin p, g.1 (e p 0) = v ∧ aux49 g (coordFn p 0) = ψ := by
  obtain ⟨g, hg⟩ := GLfin.eq339 ![v] ![ψ] (by simpa using hψ) (by simpa using h)
  exact ⟨g, hg 0⟩
theorem eq88 {v : Vec p} (fn94 : v ≠ 0) : ∃ ψ : Covec p, IsFinCovec p ψ ∧ ψ v = 1 := by
  obtain ⟨φ, hφ, h⟩ := covec_isFinCovec_and_eq ![v] (by simpa using fn94)
  exact ⟨φ 0, hφ 0, by simpa using h 0 0⟩
theorem eq421 {v : Vec p} (fn94 : v ≠ 0) : ∃ g : GLfin p, g.1 (e p 0) = v := by
  obtain ⟨ψ, hψ, h⟩ := eq88 fn94
  exact (one_zero_eq_and_aux_coordFn_zero hψ h).imp fun _ hg => hg.1
theorem aux382 {u v : Vec p} {φ ψ : Covec p} (hφ : IsFinCovec p φ) (hψ : IsFinCovec p ψ) (h₁ : φ u = 1)
    (h₂ : φ v = 0) (h₃ : ψ u = 0) (h₄ : ψ v = 1) :
    ∃ g : GLfin p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v ∧ aux49 g (coordFn p 1) = ψ := by
  obtain ⟨g, hg⟩ := GLfin.eq339 ![u, v] ![φ, ψ] (by simp [Fin.forall_fin_two, hφ, hψ])
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
theorem one_zero_eq_and_one_eq_and {j v : Vec p} {ψ : Covec p} (hj : j ≠ 0) (hψ : IsFinCovec p ψ) (h0 : ψ j = 0) (h : ψ v = 1) :
    ∃ g : GLfin p, g.1 (e p 0) = j ∧ g.1 (e p 1) = v ∧ aux49 g (coordFn p 1) = ψ := by
  obtain ⟨φ, hφ, h₁⟩ := eq88 hj
  have h₂ : (φ - φ v • ψ) j = 1 := by simp [h₁, h0]
  refine aux382 (φ := φ - φ v • ψ) ⟨fun h₃ => by simp [h₃] at h₂, ?_⟩ hψ h₂ (by simp [h]) h0 h
  filter_upwards [hφ.2, hψ.2] with n h₄ h₅
  simp [h₄, h₅]
theorem one_zero_eq_absInfty_and_one_eq {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    ∃ g : GLfin p, g.1 (e p 0) = absInftyEqGtOne s ∧ g.1 (e p 1) = absInftyEqGtOne t := by
  have h₁ : absInftyEqGtCoordFn t (absInftyEqGtOne s) ≠ 0 := fun h₀ => h (absInfty_eq_zero_iff_eq.1 h₀).symm
  have h₂ : absInftyEqGtCoordFn s (absInftyEqGtOne t) ≠ 0 := fun h₀ => h (absInfty_eq_zero_iff_eq.1 h₀)
  obtain ⟨g, hg₀, hg₁, -⟩ := aux382 (u := absInftyEqGtOne s) (v := absInftyEqGtOne t)
    ((isFinCovec_absInfty t).smul (inv_ne_zero h₁)) ((isFinCovec_absInfty s).smul (inv_ne_zero h₂))
    (by simp [h₁]) (by simp [absInfty_eq_zero_iff_eq]) (by simp [absInfty_eq_zero_iff_eq]) (by simp [h₂])
  exact ⟨g, hg₀, hg₁⟩
theorem lmapDomain_ne_zero (ι : ℕ ↪ ℕ) {v : Vec p} (fn94 : v ≠ 0) : lmapDomainDefCovec ι v ≠ 0 :=
  fun h => fn94 (injective4 ι (h.trans (map_zero _).symm))
theorem ne_zero19 {v : Vec p} {ψ : Covec p} (h : ψ v ≠ 0) : v ≠ 0 := fun h₀ => h (by rw [h₀, map_zero])
theorem zero_not_mem_range_succSucc : 0 ∉ Set.range succSucc_injectiveTheorem := by
  rintro ⟨n, hn⟩
  exact Nat.succ_ne_zero n hn
@[simp] theorem theoremAt_one_eq_swap (i j n : ℕ) : (theoremAtSwapTheorem p i j).1 (e p n) = e p (Equiv.swap i j n) := theoremAt_eq_one_eq _ _ n
@[simp] theorem aux_theoremAt_coordFn_eq_coordFn_swap (i j n : ℕ) : aux49 (theoremAtSwapTheorem p i j) (coordFn p n) = coordFn p (Equiv.swap i j n) :=
  aux_theoremAt_eq_coordFn _ _ n

variable {a : SysAction (GLfin p) M} (G : VecImpCovec a)
theorem unit_theoremG_succSucc_lmapDomain (g : GLfin p) {v} (fn94 : v ≠ 0) : a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) (G.F (lmapDomainDefCovec succSucc_injectiveTheorem v)) = G.F (lmapDomainDefCovec succSucc_injectiveTheorem (g.1 v)) := by
  rw [G.gLfinNeZeroImpUnit _ _ (lmapDomain_ne_zero succSucc_injectiveTheorem fn94), theoremG_one_lmapDomain_eq]
theorem unit_theoremG_succSucc_eq_succSucc_aux (g : GLfin p) {ψ} (hψ : IsFinCovec p ψ) :
    a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) (G.H (fn174 succSucc_injectiveTheorem ψ)) = G.H (fn174 succSucc_injectiveTheorem (aux49 g ψ)) := by
  rw [G.gLfinImpUnit _ _ (hψ.fn174 succSucc_injectiveTheorem), ← aux_theoremG_eq_aux]
theorem unit_theoremG_succSucc_add (g : GLfin p) (i : ℕ) : a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) (G.f (i + 1)) = G.F (lmapDomainDefCovec succSucc_injectiveTheorem (g.1 (e p i))) := by
  rw [← unit_theoremG_succSucc_lmapDomain G g (ne_zero12 i), lmapDomain_eq, succSucc_eq_add_one]
theorem unit_theoremG_succSucc_add_one_eq_succSucc (g : GLfin p) (i : ℕ) : a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) (G.h (i + 1)) = G.H (fn174 succSucc_injectiveTheorem (aux49 g (coordFn p i))) := by
  rw [← unit_theoremG_succSucc_eq_succSucc_aux G g (isFinCovec_coordFn i), coordFn_eq_coordFn, succSucc_eq_add_one]
theorem unit_theoremG_succSucc_zero4 (g : GLfin p) : a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) (G.f 0) = G.f 0 := by
  rw [G.gLfinNeZeroImpUnit _ _ (ne_zero12 0), theoremG_one_eq succSucc_injectiveTheorem g zero_not_mem_range_succSucc]
theorem unit_theoremG_succSucc_zero3 (g : GLfin p) : a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) (G.h 0) = G.h 0 :=
  (G.gLfinImpUnit _ _ (isFinCovec_coordFn 0)).trans (congrArg G.H (aux_theoremG_coordFn_eq succSucc_injectiveTheorem g zero_not_mem_range_succSucc))
theorem opposite9 (i : ℕ) : RFiltration.Opposite (G.f i) (G.h i) := G.aux482 (isFinCovec_coordFn i) (by simp)
theorem opposite_lmapDomain_succSucc {v : Vec p} {ψ : Covec p} (hψ : IsFinCovec p ψ) (h : ψ v ≠ 0) :
    RFiltration.Opposite (G.F (lmapDomainDefCovec succSucc_injectiveTheorem v)) (G.H (fn174 succSucc_injectiveTheorem ψ)) := G.aux482 (hψ.fn174 succSucc_injectiveTheorem) (by rwa [lmapDomain_eq2])
theorem lmapDomain_succSucc_inv_smul {v : Vec p} {ψ : Covec p} (h : ψ v ≠ 0) : G.F (lmapDomainDefCovec succSucc_injectiveTheorem ((ψ v)⁻¹ • v)) = G.F (lmapDomainDefCovec succSucc_injectiveTheorem v) := by
  rw [_root_.map_smul, G.zModNeZeroImpSmul _ _ (inv_ne_zero h)]
theorem predDef7 {i j : ℕ} (h : i ≠ j) : G.PredDefEqv i (G.f j) :=
  G.zeroAnd13.pred44 (isFinCovec_coordFn i) (by simp) (ne_zero12 j) (.inl (by simp [h]))
theorem _root_.CoreLib.ModP.VecImpCovec.ZeroAndZero.predDef3 {X : VecImpCovec a} (hc : X.ZeroAndZero G) {i j : ℕ} (h : j ≠ i) :
    G.PredDefEqv i (X.h j) := hc.pred35 (isFinCovec_coordFn i) (by simp) (isFinCovec_coordFn j) (.inl (by simp [h]))

theorem eq_zero73 (ι : ℕ ↪ ℕ) {ξ : M.F} {t : ℝ} (hk : ∀ i, G.PredDefEqv (ι i) ξ)
    (ht : ∀ i, inner_ ξ (G.h (ι i)) = t) : t = 0 := by
  have h₁ : t ≤ 0 := le_zero9 (ξ := ξ) (fun n => (G.nrm_absZero_eq_gt_pow_eq_nrm ι n).2.le) fun i => by
    rw [inner__eq_inner_, ht]
  have h₂ : -t ≤ 0 := le_zero9 (ξ := ξ) (fun n => (G.nrm_absZero_eq_gt_pow_eq_nrm ι n).1.le) fun i => by
    rw [inner__eq_inner_, ← ht i, (opposite9 G (ι i)).inner__eq_sub_inner_ (hk i), neg_neg]
  linarith

end CoreLib.ModP.NSAnd3
