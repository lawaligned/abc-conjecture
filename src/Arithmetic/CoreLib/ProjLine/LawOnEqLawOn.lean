module

public import Arithmetic.CoreLib.ProjLine.AntiAntitoneEqGtStep
public import Arithmetic.CoreLib.ProjLine.InnerLeInnerAnd
import Arithmetic.CoreLib.ProjLine.EqEqGenAddSub
import Arithmetic.CoreLib.ProjLine.Lemmas

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] [Infinite K] {Λ : Struct34 K} {M : FinSystem.{0} K}

namespace Pred36
theorem sub_unit_eq_and (j : ℕ) (s : OnePoint K) (c : OppositePair M) : ∃ F : Pred36 Λ M →o M.Sub Unit, (∀ x, val (F x) = val x) ∧
    F ⊤ = ⊤ ∧ ∀ i 𝔟 h, F (gen Λ (j + i) 𝔟 h) = 𝔟.fn275 (ptMatrix (Λ.fn21 (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (NSEqGenAdd.sub_unit_eqGen j s c).imp fun _ h => ⟨h.val, h.top, h.gen⟩
def eq47 (j : ℕ) (s : OnePoint K) (c : OppositePair M) : Pred36 Λ M →o M.Sub Unit := (sub_unit_eq_and j s c).choose
theorem eq402 (j : ℕ) (s : OnePoint K) (c : OppositePair M) (x : Pred36 Λ M) : val (eq47 j s c x) = val x :=
  (sub_unit_eq_and j s c).choose_spec.1 x
theorem top_pred_eq_top2 (j : ℕ) (s : OnePoint K) (c : OppositePair M) : eq47 j s c (⊤ : Pred36 Λ M) = ⊤ :=
  (sub_unit_eq_and j s c).choose_spec.2.1
theorem gen_add_eq_ptMatrix (j : ℕ) (s : OnePoint K) (c : OppositePair M) (i : ℕ) (𝔟 : SatIsSaturatedNamespace M) (h : 𝔟.BddAboveRangeEq) :
    eq47 j s c (gen Λ (j + i) 𝔟 h) = 𝔟.fn275 (ptMatrix (Λ.fn21 (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (sub_unit_eq_and j s c).choose_spec.2.2 i 𝔟 h
private theorem eqGen_eq (j : ℕ) (s : OnePoint K) (c : OppositePair M) : NSEqGenAdd.EqGenAdd j s c (eq47 (Λ := Λ) j s c) :=
  ⟨eq402 j s c, gen_add_eq_ptMatrix j s c⟩
end Pred36

namespace DefEqEq
def fn275 (ξ : DefEqEq Λ M) (j : ℕ) (s : OnePoint K) (c : OppositePair M) : M.F :=
  RFiltration.pushforward (Pred36.eq47 j s c) (Pred36.eq402 j s c) (Pred36.top_pred_eq_top2 j s c) ξ
variable (ξ η : DefEqEq Λ M) (j : ℕ) (s : OnePoint K) (c : OppositePair M)
theorem lawOn_eq_lawOn8 : (ξ.fn275 j s c).lawOn = ξ.lawOn := RFiltration.pushforward_lawOn_eq_lawOn _ _ _ ξ
theorem nrm_eq_nrm11 : nrm (ξ.fn275 j s c) = nrm ξ := (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ ξ ξ).2
theorem inner__le_inner_7 : inner_ ξ η ≤ inner_ (ξ.fn275 j s c) (η.fn275 j s c) := (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ ξ η).1
theorem dist_le_dist6 : dist (ξ.fn275 j s c) (η.fn275 j s c) ≤ dist ξ η := by
  simpa [fn275] using (RFiltration.lipschitzWith_one_pushforward _ (Pred36.eq402 j s c) (Pred36.top_pred_eq_top2 j s c)).dist_le_mul ξ η
theorem smul_eq_smul41 (a : ℝ≥0) : fn275 (a • ξ) j s c = a • ξ.fn275 j s c := RFiltration.pushforward_smul_eq_smul _ _ _ a ξ
theorem eq_unit8 (y : M.F) : (fn274 Λ y).fn275 j s c = c.eq54.unit2 y :=
  RFiltration.ext (funext fun _ => (Pred36.eqGen_eq j s c).fn274 _)
theorem pred89 : RFiltration.Pred64 c.z c.z' (ξ.fn275 j s c) := fun _ => (Pred36.eqGen_eq j s c).pred5 _
theorem eq518 (hz : c.z = 0) : ξ.fn275 j s c = ξ.eq20 s := RFiltration.ext (funext fun _ => (Pred36.eqGen_eq j s c).trivObj hz _)
theorem add_one_smul_eq : ξ.fn275 (j + 1) s (c.smul Λ.q) = ξ.fn275 j s c :=
  RFiltration.ext (funext fun _ => (Pred36.eqGen_eq _ s _).eq301 (Pred36.eqGen_eq j s c).aux42 _)
theorem eq542 (c' : OppositePair M) (m : ℤ) (hz : c'.z = c.z.aux30 m) (hz' : c'.z' = c.z'.aux30 (-m)) :
    ξ.fn275 j s c' = ξ.fn275 j s c :=
  RFiltration.ext (funext fun _ => (Pred36.eqGen_eq j s c').eq301 ((Pred36.eqGen_eq j s c).congr m hz hz') _)
theorem _root_.CoreLib.ProjLine.Struct21.projLine_eq_ptMatrix_one_ne_zero (b : Struct21 M) :
    (b.projLineCoreLib Λ j).fn275 j s c = b.fn275 (ptMatrix (Λ.fn21 j s)) (by rw [ptMatrix_det_eq_one]; exact one_ne_zero) c :=
  RFiltration.ext (funext fun a => (Pred36.eqGen_eq j s c).gen_eq_ptMatrix (b.step a) (b.deg a))
theorem eq531 [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.fn217 γ).fn275 j s c = ξ.fn275 j (γ • s) c :=
  RFiltration.ext (funext fun _ => (Pred36.eqGen_eq j _ c).fn217 γ (Pred36.eqGen_eq j s c) rfl _)
theorem eq541 {N : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
    (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A) (c' : OppositePair N)
    (hz : c'.z = FinSystem.fn101 φ hφ c.z) (hz' : c'.z' = FinSystem.fn101 φ hφ c.z') :
    (ξ.hom φ hφ).fn275 j s c' = FinSystem.fn101 φ hφ (ξ.fn275 j s c) :=
  RFiltration.ext (funext fun _ => (Pred36.eqGen_eq j s c).hom φ hφ (Pred36.eqGen_eq j s c') hz hz' _)
theorem eqEq_sub_eqEq_le_inner_ (y : M.F) : eqEq3 s y ξ - eqEq3 s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    inner_ (c.eq54.unit2 y ⊞₂ (Λ.Q j)⁻¹ • c.z') (ξ.fn275 j s c) := (Pred36.eqGen_eq j s c).eqEq_sub_eqEq_le3 y ξ
theorem spread_le_mul_dimOf (c' : OppositePair M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, Pred54 A B (c.z.step a) ∧ Pred54 A B (c.z'.step a) ∧ Pred54 A B (c'.z.step a) ∧
      Pred54 A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (a : ℝ) :
    ModularVal.spread ((ξ.fn275 j s c).step a) ((ξ.fn275 j s c').step a) ≤ 4 * FinSystem.dimOf B :=
  (Pred36.eqGen_eq j s c).spread2 (Pred36.eqGen_eq j s c') hAB hs he _
theorem pred66 {n n' : M.F} (hn : RFiltration.Opposite n n') (hξ : ∀ t, RFiltration.Pred64 n n' (ξ.eq20 t))
    (hz : RFiltration.Pred64 n n' c.z) (hz' : RFiltration.Pred64 n n' c.z') : RFiltration.Pred64 n n' (ξ.fn275 j s c) :=
  fun a => (Pred36.eqGen_eq j s c).pred43 hn hz hz' fun t => hξ t a
end DefEqEq
end ProjLine
end CoreLib
