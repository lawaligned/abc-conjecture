module

public import Arithmetic.CoreLib.JetTheory.MeasurableSetInvRange

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace CoreLib.JetTheory.NSAbsExistsImp
open MetricCone CoreLib.ModP
variable {K : Type} [Field K] {M : FinSystem.{0} K} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def absIndicatorOne {X : Type} (S : Set (X → K)) : Set (Set X) := {E | E.indicator 1 ∈ Submodule.span K S}

theorem mul_mem_span {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) {f g : X → K}
    (hf : f ∈ Submodule.span K S) (hg : g ∈ Submodule.span K S) : f * g ∈ Submodule.span K S := by
  have h := Submodule.mul_mem_mul hf hg
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact mul a ha b hb

theorem isSetRing_absIndicator {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) :
    IsSetRing (absIndicatorOne S) where
  empty_mem := by
    show _ ∈ Submodule.span K S
    rw [Set.indicator_empty]
    exact Submodule.zero_mem _
  union_mem := by
    intro E F hE hF
    have e : (E ∪ F).indicator (1 : X → K) = E.indicator 1 + F.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext x
      by_cases h₁ : x ∈ E <;> by_cases h₂ : x ∈ F <;> simp [h₁, h₂]
    show _ ∈ Submodule.span K S
    rw [e]
    exact Submodule.sub_mem _ (Submodule.add_mem _ hE hF) (mul_mem_span mul hE hF)
  sdiff_mem := by
    intro E F hE hF
    have e : (E \ F).indicator (1 : X → K) = E.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext x
      by_cases h₁ : x ∈ E <;> by_cases h₂ : x ∈ F <;> simp [h₁, h₂]
    show _ ∈ Submodule.span K S
    rw [e]
    exact Submodule.sub_mem _ hE (mul_mem_span mul hE hF)

variable {C : MeasureFinIsFiniteMeasure X (M.Sub Unit)} {x y : M.F} {c : ℝ}

theorem measurableSet_and_struct_variableImp {S : Set (X → K)} (simp : ∀ f ∈ S, MeasurableSetInvRange f) (sh : ∀ f ∈ S, Struct55 (variableImpTheorem C f) x y c)
    {f : X → K} (hf : f ∈ Submodule.span K S) : MeasurableSetInvRange f ∧ Struct55 (variableImpTheorem C f) x y c := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact ⟨simp f hf, sh f hf⟩
  | zero =>
    have h0 : MeasurableSetInvRange (0 : X → K) := MeasurableSetInvRange.const 0
    refine ⟨h0, ?_⟩
    have : variableImpTheorem C (0 : X → K) = 0 := by simpa using variableImp_smul_eq_smul (C := C) (0 : K) h0
    rw [this]
    exact Struct55.trivObj
  | add f g _ _ hf hg =>
    refine ⟨hf.1.map₂ hg.1 (· + ·), ?_⟩
    rw [variableImp_add_eq_variableImp hf.1 hg.1]
    exact hf.2.add hg.2
  | smul a f _ hf =>
    refine ⟨hf.1.map (a • ·), ?_⟩
    rw [variableImp_smul_eq_smul a hf.1]
    exact hf.2.smul a

theorem struct_variableImp_comp {S : Set (X → K)} (one : 1 ∈ S) (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    (simp : ∀ f ∈ S, MeasurableSetInvRange f) (sh : ∀ f ∈ S, Struct55 (variableImpTheorem C f) x y c)
    {r : X → Y} (hr : Measurable[.generateFrom (absIndicatorOne S)] r) {g : Y → K} (hg : MeasurableSetInvRange g) :
    Struct55 (variableImpTheorem C (g ∘ r)) x y c := by
  refine struct_variableImp (isSetRing_absIndicator mul) ?_ ?_ ?_ ?_ fun k => hr (hg.field91 k)
  · show _ ∈ Submodule.span K S
    rw [Set.indicator_univ]
    exact Submodule.subset_span one
  · intro E hE
    have h := (measurableSet_and_struct_variableImp simp sh hE).1.field91 1
    convert h using 1
    ext a
    by_cases ha : a ∈ E <;> simp [ha]
  · exact fun E hE => (measurableSet_and_struct_variableImp simp sh hE).2
  · exact hg.abs3.mono (Set.range_comp_subset_range r g)

theorem measurable_generateFrom_absIndicator {X : Type} {S : Set (X → K)} {r : X → Y}
    (h : ∀ T, MeasurableSet T → (r ⁻¹' T).indicator 1 ∈ S) : Measurable[.generateFrom (absIndicatorOne S)] r :=
  fun T hT => MeasurableSpace.measurableSet_generateFrom (Submodule.subset_span (h T hT))

theorem inv_one_eq_variableImp {f : X → Kˣ} (hf : MeasurableSetInvRange f) {u : (LabelledNetwork M)ˣ} (hu : u.1 = variableImpTheorem C fun a => f a) :
    u⁻¹.1 = variableImpTheorem C fun a => ((f a)⁻¹ : Kˣ) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [hu, ← variableImp_mul_eq_variableImp (hf.map Units.val) (hf.map fun t => ((t⁻¹ : Kˣ) : K)), ← variableImp_one_eq_one (C := C)]
  congr 1
  funext a
  simp

theorem measurable_mulPow (p D : ℕ) : Measurable (mulPowTheorem p D) := (measurable_id.mul_const _).floor

theorem measurableSet_mulPow2 (p D : ℕ) : MeasurableSetInvRange (mulPowTheorem p D) := MeasurableSetInvRange.measurableSet3 (measurable_mulPow p D)

theorem mulPow_add_one_div {p : ℕ} {D : ℕ} (hp : (p : ℝ) ^ D ≠ 0) (a : ℝ) :
    mulPowTheorem p D (a + 1 / (p : ℝ) ^ D) = mulPowTheorem p D a + 1 := by
  rw [mulPowTheorem, mulPowTheorem, add_mul, one_div_mul_cancel hp, Int.floor_add_one]

def truncMod (p D : ℕ) (a : ℝ) : ℝ := a - mulPowTheorem p D a * (1 / (p : ℝ) ^ D)

theorem measurable_truncMod (p D : ℕ) : Measurable (truncMod p D) :=
  measurable_id.sub (((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp (measurable_mulPow p D)).mul_const _)

theorem periodic_truncMod_one_div (p D : ℕ) : Function.Periodic (truncMod p D) (1 / (p : ℝ) ^ D) := by
  intro a
  by_cases hp : (p : ℝ) ^ D = 0
  · simp [hp]
  · rw [truncMod, truncMod, mulPow_add_one_div hp]
    push_cast
    ring

theorem truncMod_eq {β : Type} {p D : ℕ} {f : ℝ → β} (hf : Function.Periodic f (1 / (p : ℝ) ^ D)) (a : ℝ) :
    f (truncMod p D a) = f a := hf.sub_int_mul_eq _

end CoreLib.JetTheory.NSAbsExistsImp
