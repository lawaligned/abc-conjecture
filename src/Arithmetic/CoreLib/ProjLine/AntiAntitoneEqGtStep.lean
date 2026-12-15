module

public import Arithmetic.CoreLib.ProjLine.ConstEqEqEqInner
import Arithmetic.CoreLib.ProjLine.ActOnZeroEq
import Arithmetic.CoreLib.ProjLine.InnerIndicUnitEq
import Arithmetic.CoreLib.ProjLine.RelLeMulDimOf

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

def Pred54 (A B S : M.Sub Unit) : Prop := S = (S ⊓ A) ⊔ (S ⊓ B)

namespace SatIsSaturatedNamespace
set_option linter.unusedSectionVars false
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SatIsSaturatedNamespace M) (c : OppositePair M)
include hg
theorem dimOf_eq4 : FinSystem.dimOf (𝔟.fn275 g c) = 𝔟.fn262 := NSDimOfEq.dimOf_eq4 hg 𝔟 c
omit hg in
theorem le242 {𝔟 h6 : SatIsSaturatedNamespace M} (h : 𝔟 ≤ h6) : 𝔟.fn275 g c ≤ h6.fn275 g c := NSDimOfEq.le242 h g c
theorem const_eq_unit (S : M.Sub Unit) : (const S).fn275 g c = c.eq50 Unit S := NSDimOfEq.const_eq_unit hg c S
theorem pred89 : RFiltration.Pred37 c.z c.z' (𝔟.fn275 g c) := NSDimOfEq.pred89 𝔟 g c
theorem sub_sub_add_one_eq (j : ℕ) (hj : j ≤ 2 * c.R) :
    (𝔟.fn275 g c ⊓ c.z.step (c.R - j)) ⊔ c.z.step (c.R - j + 1) = 𝔟.fn237 g c.z c.R j := by
  rw [NSDimOfEq.step_eq_eqGt c.z (m := c.R - j) (by simp), NSDimOfEq.step_eq_eqGt c.z (m := c.R - j + 1) (by simp)]
  exact NSDimOfEq.sub_sub_add_one_eq 𝔟 g c ⟨j, Nat.lt_succ_of_le hj⟩
theorem eq542 {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (c' : OppositePair M)
    (m : ℤ) (hz : c'.z = c.z.aux30 m) (hz' : c'.z' = c.z'.aux30 (-m)) : 𝔟.fn275 g' c' = 𝔟.fn275 g c :=
  (NSDimOfEq.eq479 hz hz' hg' 𝔟).trans (NSDimOfEq.eq358 hg hg' h 𝔟 c)
theorem eq518 (hz : c.z = 0) : 𝔟.fn275 g c = 𝔟.eq20 (subZeroOne g) := NSDimOfEq.eq518 hg 𝔟 hz
theorem eq531 (γ : GL (Fin 2) K) : (𝔟.fn217 γ).fn275 (g * γ) c = 𝔟.fn275 g c := by
  simp only [fn275, fn237, mul_eq15]
theorem eq541 {N : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
    (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A) (c' : OppositePair N)
    (hz : c'.z = FinSystem.fn101 φ hφ c.z) (hz' : c'.z' = FinSystem.fn101 φ hφ c.z') :
    (𝔟.hom φ).fn275 g c' = φ.app Unit (𝔟.fn275 g c) := NSDimOfEq.eq541 φ hg 𝔟 c hφ c' hz hz'
omit hg in
theorem pull_ptMatrix_eq_ptMatrix_one (Λ : Struct34 K) (s : OnePoint K) :
    (𝔟.pull Λ).fn275 (ptMatrix s) (c.smul Λ.q) = 𝔟.fn275 (ptMatrix (Λ.up 1 s)) c := NSDimOfEq.pull_ptMatrix_eq_ptMatrix_one 𝔟 c Λ s
theorem eqEq_sub_eqEq_le_inner_ (y : M.F) :
    𝔟.eqEq3 g y - 𝔟.eqEq3 g c.z ≤ inner_ (RFiltration.indic (𝔟.fn275 g c)) (c.eq54.unit2 y ⊞₂ c.z') := NSDimOfEq.eqEq_sub_eqEq_le_inner_ hg 𝔟 c y
theorem spread_le_mul_dimOf (c' : OppositePair M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, Pred54 A B (c.z.step a) ∧ Pred54 A B (c.z'.step a) ∧ Pred54 A B (c'.z.step a) ∧
      Pred54 A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    ModularVal.spread (𝔟.fn275 g c) (𝔟.fn275 g c') ≤ 4 * FinSystem.dimOf B :=
  NSDimOfEq.spread_le_mul_dimOf hg 𝔟 c c' hAB (fun a => by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Pred54] using hs a) he
end SatIsSaturatedNamespace

theorem Struct21.antiAntitone_eq_gt_step9 (b : Struct21 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : OppositePair M) :
    AntiAntitoneStep fun a => (b.step a).fn275 g c :=
  b.antiAntitone_eq_gt_step2 (·.fn275 g c) (fun _ _ h => SatIsSaturatedNamespace.le242 c h) ((SatIsSaturatedNamespace.const_eq_unit hg c _).trans (c.top_eq_top2 _))
    ((SatIsSaturatedNamespace.const_eq_unit hg c _).trans (c.bot_eq_bot3 _))
def Struct21.fn275 (b : Struct21 M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (c : OppositePair M) : M.F :=
  (b.antiAntitone_eq_gt_step9 hg c).unit2
end ProjLine
end CoreLib
