module

public import Arithmetic.CoreLib.ModP.UnitTheoremGSuccSuccEq
public import Arithmetic.CoreLib.ModP.InnerUnitEqInner

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSAnd3
open MetricCone Convexity

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FinSystem.{0} K} {a : SysAction (GLfin p) M} {X G : VecImpCovec a} {ε : ℝ} (Φ : Imp2 X ε)

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem predDef6 {i : ℕ} {z : M.F} (h : sub5 (G.f i) (G.h i) z ≤ 0) : G.PredDefEqv i z :=
  (opposite9 G i).pred18 (neg_nonpos.1 h)
theorem unit_theoremG_succSucc_eq {g : GLfin p} {j : Vec p} (hg : g.1 (e p 0) = j) : a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) Φ.H₀ = Φ.H j := by
  rw [Φ.gLfinImpUnit _ _ (ne_zero12 0), hg]
theorem inner__eq_inner_8 {z : M.F} (hz : ∀ g, a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) z = z) {j : Vec p} (hj : j ≠ 0) :
    inner_ (Φ.H j) z = inner_ Φ.H₀ z := by
  obtain ⟨g, hg⟩ := eq421 hj
  rw [← unit_theoremG_succSucc_eq Φ hg, ← inner__unit_eq_inner_6 a (theoremGLfinOne p succSucc_injectiveTheorem g) Φ.H₀ z, hz]
theorem nrm_eq_nrm6 {j : Vec p} (hj : j ≠ 0) : nrm (Φ.H j) = nrm Φ.H₀ := by
  obtain ⟨g, hg⟩ := eq421 hj
  rw [← unit_theoremG_succSucc_eq Φ hg, nrm_unit_eq_nrm]
theorem inner__eq_nrm_pow3 {j : Vec p} (hj : j ≠ 0) : inner_ (Φ.H j) Φ.b = nrm Φ.b ^ 2 :=
  (inner__eq_inner_8 Φ Φ.unit_theoremG_succSucc_eq2 hj).trans (Φ.aux65.inner__eq_nrm_pow 0)
theorem inner__eq_inner_10 {z z' : M.F} (hz : ∀ g, a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) z = z) (hz' : ∀ g, a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) z' = z')
    (le : inner_ Φ.b z + inner_ Φ.b z' ≤ 0) (h : inner_ Φ.H₀ z + inner_ Φ.H₀ z' = 0) : inner_ Φ.b z = inner_ Φ.H₀ z := by
  have h₁ : inner_ Φ.H₀ z ≤ inner_ Φ.b z :=
    Φ.aux65.le_inner_4 (Eventually.of_forall fun n => (inner__eq_inner_8 Φ hz (ne_zero12 n)).ge)
  have h₂ : inner_ Φ.H₀ z' ≤ inner_ Φ.b z' :=
    Φ.aux65.le_inner_4 (Eventually.of_forall fun n => (inner__eq_inner_8 Φ hz' (ne_zero12 n)).ge)
  linarith
theorem average_eq_average : Φ.b.average = Φ.H₀.average := by
  have h : ∀ n, (Φ.H (e p n)).average = Φ.H₀.average := fun n => by
    obtain ⟨g, hg⟩ := eq421 (ne_zero12 (p := p) n)
    rw [← unit_theoremG_succSucc_eq Φ hg, unit_average_eq_average2]
  have key : ∀ c : ℝ, c * Φ.H₀.average ≤ c * Φ.b.average := fun c => by
    rw [← RFiltration.inner__const_eq_mul c Φ.b, inner__eq_inner_]
    exact Φ.aux65.le_inner_4 (Eventually.of_forall fun n => by rw [inner__eq_inner_, RFiltration.inner__const_eq_mul, h n])
  linarith [key 1, key (-1)]

theorem predDef_zero5 (h : G.PredDefEqv 0 Φ.H₀) {j : Vec p} (hj : j ≠ 0) : G.PredDefEqv 0 (Φ.H j) := by
  obtain ⟨g, hg⟩ := eq421 hj
  have := pred_unit3 a (theoremGLfinOne p succSucc_injectiveTheorem g) h
  rwa [unit_theoremG_succSucc_zero4, unit_theoremG_succSucc_zero3, unit_theoremG_succSucc_eq Φ hg] at this
theorem predDef_zero6 (h : G.PredDefEqv 0 Φ.H₀) : G.PredDefEqv 0 Φ.b :=
  Φ.aux65.mem52 (isClosedConvex_abs_pred (opposite9 G 0)) (Eventually.of_forall fun n => predDef_zero5 Φ h (ne_zero12 n))
theorem inner__zero_eq_inner_ (h : G.PredDefEqv 0 Φ.H₀) : inner_ Φ.b (G.f 0) = inner_ Φ.H₀ (G.f 0) :=
  inner__eq_inner_10 Φ (unit_theoremG_succSucc_zero4 G) (unit_theoremG_succSucc_zero3 G) ((opposite9 G 0).inner__inner__le _) ((opposite9 G 0).aux19 h)

section Pred62
variable (h : G.PredDefEqv 2 Φ.H₀)
include h
theorem pred_lmapDomain_succSucc_and {j v : Vec p} {ψ : Covec p} (hj : j ≠ 0) (hψ : IsFinCovec p ψ) (h0 : ψ j = 0) (fn94 : ψ v ≠ 0) :
    RFiltration.Pred64 (G.F (lmapDomainDefCovec succSucc_injectiveTheorem v)) (G.H (fn174 succSucc_injectiveTheorem ψ)) (Φ.H j) ∧ inner_ (Φ.H j) (G.H (fn174 succSucc_injectiveTheorem ψ)) = inner_ Φ.H₀ (G.h 2) := by
  obtain ⟨g, hg₀, hg₁, hg₂⟩ := one_zero_eq_and_one_eq_and (v := (ψ v)⁻¹ • v) hj hψ h0 (by simp [fn94])
  have h₁ := pred_unit3 a (theoremGLfinOne p succSucc_injectiveTheorem g) h
  have h₂ := inner__unit_eq_inner_6 a (theoremGLfinOne p succSucc_injectiveTheorem g) Φ.H₀ (G.h 2)
  rw [unit_theoremG_succSucc_add_one_eq_succSucc G g 1, hg₂, unit_theoremG_succSucc_eq Φ hg₀] at h₁ h₂
  rw [unit_theoremG_succSucc_add G g 1, hg₁, lmapDomain_succSucc_inv_smul G fn94] at h₁
  exact ⟨h₁, h₂⟩
theorem inner__eq_zero18 : inner_ Φ.H₀ (G.h 2) = 0 := by
  have key := fun i : ℕ => pred_lmapDomain_succSucc_and Φ h (v := e p (i + 1)) (ne_zero12 0) (isFinCovec_coordFn (i + 1)) (by simp)
    (by simp)
  simp only [lmapDomain_eq, coordFn_eq_coordFn] at key
  exact eq_zero73 G (succSucc_injectiveTheorem.trans succSucc_injectiveTheorem) (fun i => (key i).1) fun i => (key i).2
theorem pred_lmapDomain_succSucc_and2 {j v : Vec p} {ψ : Covec p} (hj : j ≠ 0) (hψ : IsFinCovec p ψ) (h0 : ψ j = 0) (fn94 : ψ v ≠ 0) :
    RFiltration.Pred64 (G.F (lmapDomainDefCovec succSucc_injectiveTheorem v)) (G.H (fn174 succSucc_injectiveTheorem ψ)) (Φ.H j) ∧ inner_ (Φ.H j) (G.H (fn174 succSucc_injectiveTheorem ψ)) = 0 :=
  (pred_lmapDomain_succSucc_and Φ h hj hψ h0 fn94).imp_right fun h₁ => h₁.trans (inner__eq_zero18 Φ h)
theorem pred_lmapDomain_succSucc {v : Vec p} {ψ : Covec p} (hψ : IsFinCovec p ψ) (fn94 : ψ v ≠ 0) :
    RFiltration.Pred64 (G.F (lmapDomainDefCovec succSucc_injectiveTheorem v)) (G.H (fn174 succSucc_injectiveTheorem ψ)) Φ.b := by
  refine Φ.aux65.mem52 (isClosedConvex_abs_pred (opposite_lmapDomain_succSucc G hψ fn94)) ?_
  filter_upwards [hψ.2] with n hn
  exact (pred_lmapDomain_succSucc_and2 Φ h (ne_zero12 n) hψ hn fn94).1
theorem predDef_add_one (i : ℕ) : G.PredDefEqv (i + 1) Φ.b := by
  simpa using pred_lmapDomain_succSucc Φ h (v := e p i) (isFinCovec_coordFn i) (by simp)
theorem inner__lmapDomain_succSucc_eq {v : Vec p} {ψ : Covec p} (hψ : IsFinCovec p ψ) (fn94 : ψ v ≠ 0) :
    inner_ Φ.b (G.F (lmapDomainDefCovec succSucc_injectiveTheorem v)) = 0 ∧ inner_ Φ.b (G.H (fn174 succSucc_injectiveTheorem ψ)) = 0 := by
  have move : ∀ {v : Vec p} {ψ : Covec p}, IsFinCovec p ψ → ψ v ≠ 0 → inner_ Φ.b (G.H (fn174 succSucc_injectiveTheorem ψ)) = inner_ Φ.b (G.h 1) :=
    fun {v ψ} hψ fn94 => by
      obtain ⟨g, -, hg⟩ := one_zero_eq_and_aux_coordFn_zero (v := (ψ v)⁻¹ • v) hψ (by simp [fn94])
      rw [← inner__unit_eq_inner_6 a (theoremGLfinOne p succSucc_injectiveTheorem g) Φ.b (G.h 1), Φ.unit_theoremG_succSucc_eq2, unit_theoremG_succSucc_add_one_eq_succSucc G g 0, hg]
  have h₁ : inner_ Φ.b (G.h 1) = 0 := eq_zero73 G succSucc_injectiveTheorem (predDef_add_one Φ h) fun i => by
    simpa using move (v := e p i) (isFinCovec_coordFn i) (by simp)
  have h₂ := (opposite_lmapDomain_succSucc G hψ fn94).inner__eq_sub_inner_ (pred_lmapDomain_succSucc Φ h hψ fn94)
  rw [move hψ fn94, h₁] at h₂ ⊢
  exact ⟨neg_eq_zero.1 h₂.symm, rfl⟩
theorem inner__add_one_eq (i : ℕ) : inner_ Φ.b (G.f (i + 1)) = 0 ∧ inner_ Φ.b (G.h (i + 1)) = 0 := by
  simpa using inner__lmapDomain_succSucc_eq Φ h (v := e p i) (isFinCovec_coordFn i) (by simp)
end Pred62

end CoreLib.ModP.NSAnd3
