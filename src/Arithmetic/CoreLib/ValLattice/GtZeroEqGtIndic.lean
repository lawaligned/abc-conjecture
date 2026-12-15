module

public import Arithmetic.CoreLib.RFiltration.PushforwardSmulEqSmul
import Arithmetic.CoreLib.NSEq.TendstoEqGtIntegralLawOnIntegralLawOn

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

open MetricCone
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, ValLattice (L i)] {N : Type u} [ValLattice N]
def RFiltration.GtZeroExistsZero (𝒰 : Ultrafilter I) (x : ∀ i, RFiltration (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).aux11 A) ≤ ε
namespace ValLattice.Struct29
variable (U : ValLattice.Struct29 𝒰 L N)
theorem antiAntitone_eq_gt_iInf {x : ∀ i, RFiltration (L i)} (h : RFiltration.GtZeroExistsZero 𝒰 x) :
    AntiAntitoneStep fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := NSEq18.antiAntitone_iInf U h
open Classical in
def eq25 (x : ∀ i, RFiltration (L i)) : RFiltration N :=
  if h : RFiltration.GtZeroExistsZero 𝒰 x then RFiltration.ofData (fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b) (U.antiAntitone_eq_gt_iInf h) else 0
variable {x y : ∀ i, RFiltration (L i)}
theorem stepEq (h : RFiltration.GtZeroExistsZero 𝒰 x) (a : ℝ) : (U.eq25 x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  rw [eq25, dite_eq_left h]
private theorem aux495 (h : RFiltration.GtZeroExistsZero 𝒰 x) : NSEq18.Eq12 U x (U.eq25 x) := ⟨h, U.stepEq h⟩
private theorem eq521 {z : RFiltration N} (h : NSEq18.Eq12 U x z) : RFiltration.GtZeroExistsZero 𝒰 x ∧ U.eq25 x = z := ⟨h.gtZero, (U.aux495 h.gtZero).eq301 h⟩
theorem eq470 (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : U.eq25 x = U.eq25 y := by
  by_cases hx : RFiltration.GtZeroExistsZero 𝒰 x
  · exact (U.eq521 ((U.aux495 hx).congr h)).2.symm
  · have hy : ¬ RFiltration.GtZeroExistsZero 𝒰 y := fun hy => hx (NSEq18.GtZeroExistsZero.congr hy (h.mono fun _ e => e.symm))
    rw [eq25, eq25, dite_eq_right hx, dite_eq_right hy]
theorem tendsto_eq_gt_inner__inner_ (hx : RFiltration.GtZeroExistsZero 𝒰 x) (hy : RFiltration.GtZeroExistsZero 𝒰 y) :
    Tendsto (fun i => inner_ (x i) (y i)) 𝒰 (𝓝 (inner_ (U.eq25 x) (U.eq25 y))) := (U.aux495 hx).tendsto_eq_gt_inner__inner_ (U.aux495 hy)
theorem tendsto_eq_gt_dist2 (hx : RFiltration.GtZeroExistsZero 𝒰 x) (hy : RFiltration.GtZeroExistsZero 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.eq25 x) (U.eq25 y))) := (U.aux495 hx).tendsto_eq_gt_dist2 (U.aux495 hy)
theorem tendsto_eq_gt_nrm2 (hx : RFiltration.GtZeroExistsZero 𝒰 x) : Tendsto (fun i => nrm (x i)) 𝒰 (𝓝 (nrm (U.eq25 x))) :=
  (U.aux495 hx).tendsto_eq_gt_nrm2
theorem tendsto_eq_gt_average2 (hx : RFiltration.GtZeroExistsZero 𝒰 x) : Tendsto (fun i => (x i).average) 𝒰 (𝓝 (U.eq25 x).average) :=
  (U.aux495 hx).tendsto_eq_gt_average2
theorem _root_.CoreLib.RFiltration.GtZeroExistsZero.aux166 (A : ℝ≥0) (h : ∀ᶠ i in (𝒰 : Filter I), (x i).aux11 A = x i) : RFiltration.GtZeroExistsZero 𝒰 x :=
  fun _ hε => ⟨A, h.mono fun _ e => by rw [e, dist_self]; exact hε.le⟩
theorem _root_.CoreLib.RFiltration.GtZeroExistsZero.aux474 (h : ∀ ε > 0, ∃ y, RFiltration.GtZeroExistsZero 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) :
    RFiltration.GtZeroExistsZero 𝒰 x := NSEq18.GtZeroExistsZero.aux474 h
theorem _root_.CoreLib.RFiltration.GtZeroExistsZero.aux461 {L' : I → Type u} [∀ i, ValLattice (L' i)] {x' : ∀ i, RFiltration (L' i)} (hx : RFiltration.GtZeroExistsZero 𝒰 x)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).lawOn = (x i).lawOn) : RFiltration.GtZeroExistsZero 𝒰 x' := NSEq18.GtZeroExistsZero.aux461 hx h
theorem _root_.CoreLib.RFiltration.GtZeroExistsZero.gtZero15 {μ : Measure ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), (x i).lawOn = μ) :
    RFiltration.GtZeroExistsZero 𝒰 x := NSEq18.GtZeroExistsZero.gtZero15 h
theorem eq_gt_eq_gt_eq2 (hx : RFiltration.GtZeroExistsZero 𝒰 x) (hy : RFiltration.GtZeroExistsZero 𝒰 y) :
    RFiltration.GtZeroExistsZero 𝒰 (fun i => x i ⊞₂ y i) ∧ U.eq25 (fun i => x i ⊞₂ y i) = U.eq25 x ⊞₂ U.eq25 y :=
  U.eq521 ((U.aux495 hx).box (U.aux495 hy))
theorem eq_gt_smul2 (hx : RFiltration.GtZeroExistsZero 𝒰 x) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    RFiltration.GtZeroExistsZero 𝒰 (fun i => t i • x i) ∧ U.eq25 (fun i => t i • x i) = τ • U.eq25 x := U.eq521 ((U.aux495 hx).smul ht)
theorem gtZero_eq_gt_aux (hx : RFiltration.GtZeroExistsZero 𝒰 x) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    RFiltration.GtZeroExistsZero 𝒰 (fun i => (x i).aux30 (c i)) ∧
      U.eq25 (fun i => (x i).aux30 (c i)) = (U.eq25 x).aux30 γ := U.eq521 ((U.aux495 hx).aux30 hc)
theorem gtZero_eq_gt_indic (S : ∀ i, L i) :
    RFiltration.GtZeroExistsZero 𝒰 (fun i => RFiltration.indic (S i)) ∧ U.eq25 (fun i => RFiltration.indic (S i)) = RFiltration.indic (U.cls S) :=
  U.eq521 (.indic U S)
theorem eq_gt9 (c : ℝ) : RFiltration.GtZeroExistsZero 𝒰 (fun i => (RFiltration.const c : RFiltration (L i))) ∧
    U.eq25 (fun _ => RFiltration.const c) = RFiltration.const c := U.eq521 (.const U c)
theorem eq_gt_aux_eq_aux (hx : RFiltration.GtZeroExistsZero 𝒰 x) (A : ℝ≥0) : U.eq25 (fun i => (x i).aux11 A) = (U.eq25 x).aux11 A :=
  (U.eq521 ((U.aux495 hx).aux11 A)).2
theorem pushforward_eq_gt_pushforward2 {L' : I → Type u} [∀ i, ValLattice (L' i)] {N' : Type u} [ValLattice N'] (U' : ValLattice.Struct29 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (fn94 : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : RFiltration.GtZeroExistsZero 𝒰 x) : RFiltration.pushforward F hV hT (U.eq25 x) = U'.eq25 fun i => RFiltration.pushforward (f i) (fn94 i) (ht i) (x i) :=
  (U'.eq521 ((U.aux495 hx).pushforward U' f fn94 ht F hV hT hF)).2.symm
theorem pushforward_eq_gt_pushforward {L₀ : Type*} [ValLattice L₀] (f : ∀ i, L₀ →o L i) (fn94 : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : RFiltration L₀) :
    RFiltration.pushforward F hV hT z = U.eq25 fun i => RFiltration.pushforward (f i) (fn94 i) (ht i) z :=
  (U.eq521 (.aux140 f fn94 ht F hV hT hF z)).2.symm
theorem and16 (C : ℝ) (_h : ∀ i, totalOf (L i) ≤ C) : ∃ lim : (∀ i, RFiltration (L i)) → RFiltration N,
    ∀ x y, (∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).aux11 A) ≤ ε ∧ dist (y i) ((y i).aux11 A) ≤ ε) →
      inner_ (lim x) (lim y) = fn139 𝒰 (fun i => inner_ (x i) (y i)) ∧ lim (fun i => x i ⊞₂ y i) = lim x ⊞₂ lim y ∧
      ∀ a, (lim x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  refine ⟨U.eq25, fun x y h => ?_⟩
  have hx : RFiltration.GtZeroExistsZero 𝒰 x := fun ε hε => (h ε hε).imp fun _ e => e.mono fun _ e => e.1
  have hy : RFiltration.GtZeroExistsZero 𝒰 y := fun ε hε => (h ε hε).imp fun _ e => e.mono fun _ e => e.2
  exact ⟨(eq_eq5 (U.tendsto_eq_gt_inner__inner_ hx hy)).symm, (U.eq_gt_eq_gt_eq2 hx hy).2, U.stepEq hx⟩
end ValLattice.Struct29

end CoreLib
