module

public import Arithmetic.CoreLib.ModP.NrmStarOne
public import Arithmetic.CoreLib.ModP.ClsFintypeSub
import Arithmetic.CoreLib.ModP.InnerUnitEqInner
import Arithmetic.CoreLib.ModP.NrmUnitEqNrm

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {a₂ : SysAction (GLfin p) N}
open VecImpCovec
def sub5 (x x' z : M.F) : ℝ := -(inner_ z x + inner_ z x')
structure Imp2 (X : VecImpCovec a) (ε : ℝ) where
  H : Vec p → M.F
  gLfinImpUnit : ∀ (g : GLfin p) j, j ≠ 0 → a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) (H j) = H (g.1 j)
  zModNeZeroImpSmul2 : ∀ (c : ZMod p) j, c ≠ 0 → H (c • j) = H j
  tail : ∀ A, dist (H (e p 0)) ((H (e p 0)).aux11 A) ≤ dist X.fieldEqGt (X.fieldEqGt.aux11 A) + ε
  norm : |nrm (H (e p 0)) - nrm X.fieldEqGt| ≤ ε
  mean : |(H (e p 0)).average| ≤ ε
  aux25 : ∀ i ≤ 2, sub5 (X.f i) (X.h i) (H (e p 0)) ≤ ε
  absInner_Zero : |inner_ (H (e p 0)) (X.f 0) + inner_ (H (e p 0)) (X.f 1) - (p + 1) * nrm (X.f 0) ^ 2| ≤ ε
  aux38 : (p ^ 2 + p + 1) * (X.fn109 - p * nrm (X.f 0) ^ 2) ≤
    fn233 (fun s => H (absInftyEqGtOne s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 + ε
namespace Imp2
variable {X : VecImpCovec a} {ε : ℝ} (Φ : Imp2 X ε)
abbrev H₀ : M.F := Φ.H (e p 0)
def b : M.F := eq16 fun n => Φ.H (e p n)
def zero5 : M.F := Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.h 0
def sig : M.F := Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V'
def g : ℝ := inner_ Φ.H₀ (X.f 0) - (p + 1) * nrm (X.f 0) ^ 2 / 2
def Def4 (G : VecImpCovec a) (η : ℝ) : Prop := ∀ i ≤ 2, sub5 (G.f i) (G.h i) Φ.H₀ ≤ η
def Pred63 (η : ℝ) (Z : M.F) : Prop :=
  X.PredDefEqv 0 Z → ∑ s, inner_ (X.F (absInftyEqGtOne s)) Z - η * nrm Z ≤ inner_ Φ.H₀ Z
def VarT (η : ℝ) (Y : VecImpCovec a) : Prop :=
  X.PredDefEqv 0 (Y.f 0) → Y.fn109 ≤ X.fn109 + 2 * (p + 1) * inner_ Φ.H₀ (Y.f 0 ⊞₂ X.h 0) +
    2 * ((p + 1) * nrm (Y.f 0 ⊞₂ X.h 0)) ^ 2 + η * (1 + nrm (Y.f 0 ⊞₂ X.h 0)) ^ 2
def Pred (η : ℝ) : Prop :=
  ∀ (N : FinSystem.{0} K) (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), FinSystem.dimOf (M := N) (φ.app ι A) = FinSystem.dimOf A) (n n' : N.F), RFiltration.Opposite n n' →
    (∀ x, RFiltration.Pred64 n n' (FinSystem.fn101 φ (h Unit) x)) →
    ∑ s, inner_ (FinSystem.fn101 φ (h Unit) (X.F (absInftyEqGtOne s))) n - η * nrm n ≤ inner_ (FinSystem.fn101 φ (h Unit) Φ.H₀) n
theorem aux65 : ExistsImpIsometry fun n => Φ.H (e p n) := fun i j =>
  ⟨a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem (theoremAtSwapTheorem p i j)), NSAnd3.isometry_unit2 a _, NSAnd3.smul_eq_smul40 a _, fun n => by
    rw [Φ.gLfinImpUnit _ _ (ne_zero12 n), NSAnd3.theoremAt_one_eq_swap]⟩
theorem unit_theoremG_succSucc_eq2 (g : GLfin p) : a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) Φ.b = Φ.b := by
  refine Φ.aux65.eq451 (NSAnd3.isometry_unit2 a _) ?_
  filter_upwards [g.2] with n hn
  rw [Φ.gLfinImpUnit _ _ (ne_zero12 n), hn]
theorem unit_theoremG_succSucc_zero5 (g : GLfin p) : a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) Φ.zero5 = Φ.zero5 := by
  rw [zero5, NSAnd3.unit_eq_unit11, NSAnd3.smul_eq_smul40, Φ.unit_theoremG_succSucc_eq2, NSAnd3.unit_theoremG_succSucc_zero3]
variable [IsAlgClosed K] (hM : M.totalOf = 1)
open NSDistUnitAux
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
include hM in
theorem eq491 (i : HomTov747052DimOf a a₂) : ∃ Φ' : Imp2 (X.fn266 i) ε, ∀ j, Φ'.H j = i.unit2 (Φ.H j) := by
  refine ⟨{
    H j := i.unit2 (Φ.H j)
    gLfinImpUnit g j hj := by rw [← i.unit_eq_unit16, Φ.gLfinImpUnit g j hj]
    zModNeZeroImpSmul2 c j hc := by rw [Φ.zModNeZeroImpSmul2 c j hc]
    tail A := by
      rw [fieldEq_eq_unit_fieldEq, dist_unit_aux_eq, dist_unit_aux_eq]
      exact Φ.tail A
    norm := by
      rw [fieldEq_eq_unit_fieldEq, nrm_unit_eq_nrm2, nrm_unit_eq_nrm2]
      exact Φ.norm
    mean := by
      rw [unit_average_eq_average3]
      exact Φ.mean
    aux25 n hn := by simpa only [sub5, eq_unit6, eq_unit7, inner__unit_eq_inner_4] using Φ.aux25 n hn
    absInner_Zero := by simpa only [eq_unit6, inner__unit_eq_inner_4, nrm_unit_eq_nrm2] using Φ.absInner_Zero
    aux38 := ?_ }, fun _ => rfl⟩
  simpa only [eq529, eq_unit6, eq_unit7, nrm_unit_eq_nrm2, ← unit_smul_eq_smul, ← unit_eq_unit10, eq_gt_eq13] using Φ.aux38
def map (i : HomTov747052DimOf a a₂) : Imp2 (X.fn266 i) ε := (Φ.eq491 hM i).choose
theorem map_eq_unit (i : HomTov747052DimOf a a₂) (j) : (Φ.map hM i).H j = i.unit2 (Φ.H j) := (Φ.eq491 hM i).choose_spec j
theorem map_eq_unit2 (i : HomTov747052DimOf a a₂) : (Φ.map hM i).b = i.unit2 Φ.b := by
  rw [b, b, Φ.aux65.eq_comp2 (isometry_unit i)]
  exact congrArg eq16 (funext fun n => Φ.map_eq_unit hM i _)
theorem map_zero_eq_unit (i : HomTov747052DimOf a a₂) : (Φ.map hM i).zero5 = i.unit2 Φ.zero5 := by
  rw [zero5, zero5, map_eq_unit2, unit_eq_unit10, unit_smul_eq_smul]
  rfl
theorem sig_eq_sig (i : HomTov747052DimOf a a₂) : (Φ.map hM i).sig = i.unit2 Φ.sig := by
  rw [sig, sig, H₀, map_eq_unit, unit_eq_unit10, unit_smul_eq_smul, eq_unit]
theorem map_def (i : HomTov747052DimOf a a₂) {G η} (h : Φ.Def4 G η) : (Φ.map hM i).Def4 (G.fn266 i) η := fun n hn => by
  simpa only [sub5, map_eq_unit, eq_unit6, eq_unit7, inner__unit_eq_inner_4] using h n hn
end Imp2
def Imp2.And3 {X : VecImpCovec a₂} (Φ : Imp2 X 0) (i : HomTov747052DimOf a a₂) : Prop :=
  (∀ Z, Φ.Pred63 0 (i.unit2 Z)) ∧ ∀ Y : VecImpCovec a, Φ.VarT 0 (Y.fn266 i)

end CoreLib.ModP
