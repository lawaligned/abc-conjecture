module

public import Arithmetic.CoreLib.ModP.Lemmas14
public import Arithmetic.CoreLib.ModP.IInfGeZero
public import Arithmetic.CoreLib.ModP.MapRangePDigitZero
import Arithmetic.CoreLib.ModP.ClosedIsClosedSmul
import Arithmetic.CoreLib.ModP.PeriodicMulAddOne
import Arithmetic.CoreLib.RFiltration.Lemmas2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable (p : ℕ) [Fact p.Prime]

abbrev Fbar : Type := AlgebraicClosure (ZMod p)
def AdmissibleWt (γ : ℝ → ℝ≥0) : Prop := Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)
def restrictIcoOne : Measure ℝ := (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity fun μ => ENNReal.ofReal μ⁻¹
def eqGtEq5 {M : FinSystem.{0} (Fbar p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (s : OnePoint (ZMod p)) : M.F :=
  frobLimit p (N.map (ptEmb p)) (fun v => z (Function.invFun (ptEmb p) v)) (ptEmb p s)
def SupportSubsetRange (i : ℕ) (d : Vec p) : Prop := d.support ⊆ Finset.range i
def LtSingleOne (i : ℕ) (φ : Covec p) : Prop := ∀ l < i, φ (Finsupp.single l 1) = 0
def absInftyEq3 (d d' : Vec p) : OnePoint (ZMod p) → Vec p
  | OnePoint.infty => d'
  | (s : ZMod p) => d + s • d'

structure FinSystemZeroFbarMassTotalOf (M : FinSystem.{0} (Fbar p)) where
  M₀ : FinSystem.{0} (Fbar p)
  mass : M₀.totalOf = 1
  a : SysAction (GLfin p) M₀
  X : VecImpCovec a
  B : MeasureFinIsFiniteMeasureSuppIco X
  φ : M₀.toLatticeSystem.Hom M.toLatticeSystem
  dimOf : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), FinSystem.dimOf (M := M) (φ.app ι S) = FinSystem.dimOf S

variable {p} {M M' : FinSystem.{0} (Fbar p)}
structure ConeClosedIsClosed (𝒦 : Set M.F) : Prop where
  cone : ZeroZero 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z s, (∀ v ∈ N, z v ∈ 𝒦) → eqGtEq5 p N z s ∈ 𝒦
structure ZeroMemSmul (𝒦 : Set (M.F × M'.F)) : Prop where
  zero : (0, 0) ∈ 𝒦
  smul : ∀ (c : ℝ≥0) x x', (x, x') ∈ 𝒦 → (c • x, c • x') ∈ 𝒦
  box : ∀ x x' y y', (x, x') ∈ 𝒦 → (y, y') ∈ 𝒦 → (x ⊞₂ y, x' ⊞₂ y') ∈ 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z z' s, (∀ v ∈ N, (z v, z' v) ∈ 𝒦) → (eqGtEq5 p N z s, eqGtEq5 p N z' s) ∈ 𝒦
set_option linter.unusedVariables false in
theorem coneClosed_abs_zero_le (hM : M.totalOf = 1) (u : M.F) : ConeClosedIsClosed {x | 0 ≤ inner_ u x} where
  cone := (zeroZero_abs_zero_le u).1
  closed := (zeroZero_abs_zero_le u).2
  fib N z s hz := by
    refine le_trans ?_ ((sum_mem_inner__le2 p _ _ _ u).trans_eq (inner__eq_inner_ _ _))
    refine Finset.sum_nonneg fun v fn94 => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 fn94
    rw [Function.leftInverse_invFun (ptEmb p).injective, inner__eq_inner_]
    exact hz w hw
set_option linter.unusedVariables false in
theorem coneClosed_abs_pred (hM : M.totalOf = 1) {n n' : M.F} (h : RFiltration.Opposite n n') : ConeClosedIsClosed {x | RFiltration.Pred64 n n' x} where
  cone := ⟨(h.eq_pred_iff _).2 (struct_zero3 n n'), fun c x hx => (h.eq_pred_iff _).2 (Struct39.smul ((h.eq_pred_iff x).1 hx) c),
    fun x hx y hy => (h.eq_pred_iff _).2 (Struct39.box h ((h.eq_pred_iff x).1 hx) ((h.eq_pred_iff y).1 hy))⟩
  closed := (isClosedConvex_abs_pred h).closed
  fib N z s hz := pred_frobLimit2 p _ _ _ h fun v fn94 => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 fn94
    rw [Function.leftInverse_invFun (ptEmb p).injective]
    exact hz w hw
private theorem ConeClosedIsClosed.aux165 {𝒦 : Set M.F} (h : ConeClosedIsClosed 𝒦) : ZeroMemSmul {x : M.F × M'.F | x.1 ∈ 𝒦} :=
  ⟨h.cone.zero, fun c x _ => h.cone.smul c x, fun _ _ _ _ hx hy => h.cone.box _ hx _ hy,
    h.closed.preimage continuous_fst, fun N z _ s => h.fib N z s⟩
private theorem ZeroMemSmul.closedIs {𝒦 : Set (M.F × M'.F)} (h : ZeroMemSmul 𝒦) : ClosedIsClosedSmul p 𝒦 :=
  ⟨h.closed, fun c x => h.smul c x.1 x.2, fun _ hx _ hy => h.box _ _ _ _ hx hy,
    fun z z' s hz => h.fib Finset.univ z z' s fun v _ => hz v⟩

section Sec74
set_option linter.unusedSectionVars false
theorem AdmissibleWt.const (c : ℝ≥0) : AdmissibleWt p fun _ => c := ImpGeZeroDivMeasurable.measurable_eq_gt_and c
theorem AdmissibleWt.add {γ γ' : ℝ → ℝ≥0} (h : AdmissibleWt p γ) (h' : AdmissibleWt p γ') : AdmissibleWt p (γ + γ') :=
  ImpGeZeroDivMeasurable.measurable_eq_gt_one ⟨γ, h⟩ ⟨γ', h'⟩
theorem AdmissibleWt.mul {γ γ' : ℝ → ℝ≥0} (h : AdmissibleWt p γ) (h' : AdmissibleWt p γ') : AdmissibleWt p (γ * γ') := by
  obtain ⟨C, hC⟩ := h.2
  obtain ⟨C', hC'⟩ := h'.2
  refine ⟨h.1.mul h'.1, C * C', ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact mul_le_mul' (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)
theorem AdmissibleWt.smul {γ : ℝ → ℝ≥0} (h : AdmissibleWt p γ) (c : ℝ≥0) : AdmissibleWt p (c • γ) := ImpGeZeroDivMeasurable.measurable_eq_gt_mul c ⟨γ, h⟩
omit [Fact p.Prime] in
private theorem AdmissibleWt.aux217 {γ γ' : ℝ → ℝ≥0} (h : AdmissibleWt p γ) (h' : Measurable γ') (le : ∀ μ, γ' μ ≤ γ μ) :
    AdmissibleWt p γ' := by
  obtain ⟨C, hC⟩ := h.2
  refine ⟨h', C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (le μ).trans (hC ⟨μ, hμ, rfl⟩)
theorem AdmissibleWt.aux36 {γ γ' : ℝ → ℝ≥0} (h : AdmissibleWt p γ) (h' : Measurable γ') : AdmissibleWt p (γ - γ') :=
  h.aux217 (h.1.sub h') fun _ => tsub_le_self
theorem AdmissibleWt.min {γ γ' : ℝ → ℝ≥0} (h : AdmissibleWt p γ) (h' : Measurable γ') : AdmissibleWt p (γ ⊓ γ') :=
  h.aux217 (h.1.inf h') fun _ => inf_le_left
theorem AdmissibleWt.indicator2 {γ : ℝ → ℝ≥0} (h : AdmissibleWt p γ) {I : Set ℝ} (hI : MeasurableSet I) :
    AdmissibleWt p (I.indicator γ) := h.aux217 (h.1.indicator hI) (Set.indicator_le_self I γ)
theorem AdmissibleWt.fn177 : AdmissibleWt p Real.toNNReal := by
  refine ⟨measurable_real_toNNReal, Real.toNNReal p, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_toNNReal hμ.2.le
private def AdmissibleWt.namespaceFinSystemVariable {γ : ℝ → ℝ≥0} (h : AdmissibleWt p γ) : ImpGeZeroDivMeasurable (p := p) := ⟨γ, h⟩
end Sec74

namespace FinSystemZeroFbarMassTotalOf
variable (B : FinSystemZeroFbarMassTotalOf p M)
open Classical in
def F (γ : ℝ → ℝ≥0) (d : Vec p) : M.F :=
  if h : AdmissibleWt p γ then FinSystem.fn101 B.φ (B.dimOf Unit) ((B.B.field44 ⟨γ, h⟩).F d) else 0
open Classical in
def H (γ : ℝ → ℝ≥0) (φ : Covec p) : M.F :=
  if h : AdmissibleWt p γ then FinSystem.fn101 B.φ (B.dimOf Unit) ((B.B.field44 ⟨γ, h⟩).H φ) else 0
def m : Measure ℝ := B.B.m
instance : IsFiniteMeasure B.m := B.B.fin
theorem ico_one_eq_zero2 : B.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := B.B.supp
include B in
theorem totalOf_eq : M.totalOf = 1 := by
  rw [← B.mass, FinSystem.totalOf, FinSystem.totalOf, ← B.dimOf Unit ⊤]
  exact congrArg FinSystem.dimOf (B.φ.app Unit).map_top'.symm
private theorem eq533 {γ} (hγ : AdmissibleWt p γ) (d) :
    B.F γ d = FinSystem.fn101 B.φ (B.dimOf Unit) ((B.B.field44 hγ.namespaceFinSystemVariable).F d) := dite_eq_left hγ
private theorem eq69 {γ} (hγ : AdmissibleWt p γ) (φ) :
    B.H γ φ = FinSystem.fn101 B.φ (B.dimOf Unit) ((B.B.field44 hγ.namespaceFinSystemVariable).H φ) := dite_eq_left hγ
theorem one_eq16 {d} (hd : d ≠ 0) : B.F 1 d = FinSystem.fn101 B.φ (B.dimOf Unit) (B.X.F d) :=
  (B.eq533 (AdmissibleWt.const 1) d).trans (congrArg _ (B.B.one.F hd))
theorem one_eq11 {φ} (hφ : IsFinCovec p φ) : B.H 1 φ = FinSystem.fn101 B.φ (B.dimOf Unit) (B.X.H φ) :=
  (B.eq69 (AdmissibleWt.const 1) φ).trans (congrArg _ (B.B.one.H hφ))
variable {γ γ' : ℝ → ℝ≥0} (hγ : AdmissibleWt p γ) (hγ' : AdmissibleWt p γ')
include hγ
theorem smul_eq5 {c : ZMod p} (hc : c ≠ 0) (d) : B.F γ (c • d) = B.F γ d := by
  rw [B.eq533 hγ, B.eq533 hγ, VecImpCovec.zModNeZeroImpSmul _ c d hc]
theorem zModNeZeroImpSmul (c : ℝ≥0) {d} (hd : d ≠ 0) : B.F (c • γ) d = c • B.F γ d := by
  rw [B.eq533 (hγ.smul c), B.eq533 hγ, (B.B.smul c hγ.namespaceFinSystemVariable (hγ.smul c).namespaceFinSystemVariable fun _ => rfl).F hd,
    VecImpCovec.smul_eq_smul12, smul_eq_smul42]
theorem zModNeZeroImpSmul2 (c : ℝ≥0) {φ} (hφ : IsFinCovec p φ) : B.H (c • γ) φ = c • B.H γ φ := by
  rw [B.eq69 (hγ.smul c), B.eq69 hγ, (B.B.smul c hγ.namespaceFinSystemVariable (hγ.smul c).namespaceFinSystemVariable fun _ => rfl).H hφ,
    VecImpCovec.smul_eq_smul19, smul_eq_smul42]
theorem opposite2 {d φ} (hφ : IsFinCovec p φ) (h : φ d ≠ 0) : RFiltration.Opposite (B.F γ d) (B.H γ φ) := by
  rw [B.eq533 hγ, B.eq69 hγ, opposite10]
  exact VecImpCovec.aux482 _ hφ h
theorem zeroAddOneEqZero {d d'} (h : LinearIndependent (ZMod p) ![d, d']) :
    B.F γ (d + d') ⊞₂ B.F γ d' = B.F γ d ⊞₂ B.F γ d' := by
  simp only [B.eq533 hγ, ← eq551, VecImpCovec.add_eq2 _ h]
include hγ'
theorem add_eq15 {d} (hd : d ≠ 0) : B.F (γ + γ') d = B.F γ d ⊞₂ B.F γ' d := by
  rw [B.eq533 (hγ.add hγ'), B.eq533 hγ, B.eq533 hγ', ← eq551,
    (B.B.add hγ.namespaceFinSystemVariable hγ'.namespaceFinSystemVariable (hγ.add hγ').namespaceFinSystemVariable fun _ => rfl).F hd]
theorem add_eq14 {φ} (hφ : IsFinCovec p φ) : B.H (γ + γ') φ = B.H γ φ ⊞₂ B.H γ' φ := by
  rw [B.eq69 (hγ.add hγ'), B.eq69 hγ, B.eq69 hγ', ← eq551,
    (B.B.add hγ.namespaceFinSystemVariable hγ'.namespaceFinSystemVariable (hγ.add hγ').namespaceFinSystemVariable fun _ => rfl).H hφ]
theorem inner__eq3 {d} (hd : d ≠ 0) : inner_ (B.F γ d) (B.F γ' d) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [B.eq533 hγ, B.eq533 hγ', inner__eq_inner_15, (B.B.zeroAnd11 _ _).inner__eq3 hd, B.B.inner__eq]
  rfl
theorem inner__eq_zero13 {d d'} (h : LinearIndependent (ZMod p) ![d, d']) : inner_ (B.F γ d) (B.F γ' d') = 0 := by
  rw [B.eq533 hγ, B.eq533 hγ', inner__eq_inner_15, (B.B.zeroAnd11 _ _).inner__eq_zero16 h]
theorem inner__eq_sub {d φ} (hφ : IsFinCovec p φ) (h : φ d ≠ 0) :
    inner_ (B.F γ d) (B.H γ' φ) = -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have hd : d ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  rw [B.eq533 hγ, B.eq69 hγ', inner__eq_inner_15, (B.B.zeroAnd11 _ _).inner__eq_sub hφ hd, ite_eq_right h, B.B.inner__eq]
  rfl
theorem inner__eq_zero17 {d φ} (hφ : IsFinCovec p φ) (hd : d ≠ 0) (h : φ d = 0) : inner_ (B.F γ d) (B.H γ' φ) = 0 := by
  rw [B.eq533 hγ, B.eq69 hγ', inner__eq_inner_15, (B.B.zeroAnd11 _ _).inner__eq_sub hφ hd, ite_eq_left h]
theorem inner__eq4 {φ} (hφ : IsFinCovec p φ) : inner_ (B.H γ φ) (B.H γ' φ) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [B.eq69 hγ, B.eq69 hγ', inner__eq_inner_15, (B.B.zeroAnd11 _ _).inner__eq4 hφ, B.B.inner__eq]
  rfl
theorem inner__eq_zero12 {φ φ'} (hφ : IsFinCovec p φ) (hφ' : IsFinCovec p φ') (h : LinearIndependent (ZMod p) ![φ, φ']) :
    inner_ (B.H γ φ) (B.H γ' φ') = 0 := by
  rw [B.eq69 hγ, B.eq69 hγ', inner__eq_inner_15, (B.B.zeroAnd11 _ _).inner__eq_zero14 hφ hφ' h]
theorem eq323 (h : γ =ᵐ[B.m] γ') {d} (hd : d ≠ 0) : B.F γ d = B.F γ' d := by
  rw [B.eq533 hγ, B.eq533 hγ', (B.B.eqv_field (γ := hγ.namespaceFinSystemVariable) (γ' := hγ'.namespaceFinSystemVariable) h).F hd]
omit hγ hγ'
theorem aux379 {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ → Vec p) (φ : σ → Covec p)
    (hφ : ∀ α, IsFinCovec p (φ α)) (h : ∀ α β, φ α (d β) = if α = β then 1 else 0) : ∃ 𝒦 : Set M.F, ZeroMemSmulGeZero 𝒦 ∧
      (∀ γ α, AdmissibleWt p γ → B.F γ (d α) ∈ 𝒦 ∧ B.H γ (φ α) ∈ 𝒦) ∧
      ∀ γ α, AdmissibleWt p γ → ∀ x ∈ 𝒦, RFiltration.Pred64 (B.F γ (d α)) (B.H γ (φ α)) x := by
  have hd : ∀ α, φ α (d α) ≠ 0 := fun α => by simp [h]
  have comm : RFiltration.Struct48 (fun q : ImpGeZeroDivMeasurable (p := p) × σ => B.F q.1.1 (d q.2)) fun q => B.H q.1.1 (φ q.2) := by
    refine ⟨fun q => B.opposite2 q.1.2 (hφ _) (hd _), fun ⟨γ, α⟩ ⟨γ', β⟩ => ?_⟩
    simp only [B.eq533 γ.2, B.eq533 γ'.2, B.eq69 γ.2, B.eq69 γ'.2, pred82]
    refine ⟨(B.B.zeroAnd11 _ _).pred44 (hφ α) (hd α) (fun h0 => hd β (by rw [h0, map_zero])) ?_,
      (B.B.zeroAnd11 _ _).pred35 (hφ α) (hd α) (hφ β) ?_⟩
    all_goals obtain rfl | h6 := eq_or_ne α β
    · exact .inr ⟨1, (one_smul _ _).symm⟩
    · exact .inl (by simp [h, h6])
    · exact .inr ⟨1, (one_smul _ _).symm⟩
    · exact .inl (by simp [h, h6.symm])
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := comm.zeroMem_and_mem_and_mem_and_mem
  exact ⟨𝒦, h₁, fun γ α hγ => h₂ (⟨γ, hγ⟩, α), fun γ α hγ => h₃ (⟨γ, hγ⟩, α)⟩
private def pull (B' : FinSystemZeroFbarMassTotalOf p M') (𝒦 : Set (M.F × M'.F)) (g : GLfin p) : Set (B.M₀.F × B'.M₀.F) :=
  {x | (FinSystem.fn101 B.φ (B.dimOf Unit) (B.a.unit2 1 x.1), FinSystem.fn101 B'.φ (B'.dimOf Unit) (B'.a.unit2 g x.2)) ∈ 𝒦}
private theorem closedIs_pull (B' : FinSystemZeroFbarMassTotalOf p M') {𝒦 : Set (M.F × M'.F)} (z1 : ZeroMemSmul 𝒦) (g : GLfin p) :
    ClosedIsClosedSmul p (B.pull B' 𝒦 g) := (z1.closedIs.pullback B.φ (B.dimOf Unit) B'.φ (B'.dimOf Unit)).actOn 1 g
private theorem field_namespaceFin_field_namespaceFin_mem_pull (B' : FinSystemZeroFbarMassTotalOf p M') {𝒦 : Set (M.F × M'.F)} (g : GLfin p) {γ} (hγ : AdmissibleWt p γ) {d}
    (hd : d ≠ 0) : ((B.B.field44 hγ.namespaceFinSystemVariable).F d, (B'.B.field44 hγ.namespaceFinSystemVariable).F d) ∈ B.pull B' 𝒦 g ↔
      (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦 := by
  simp only [pull, Set.mem_ofPred_eq, SysAction.unit_one_eq, VecImpCovec.gLfinNeZeroImpUnit _ g d hd, eq533 _ hγ]
private theorem field_namespaceFin_field_namespaceFin (B' : FinSystemZeroFbarMassTotalOf p M') {𝒦 : Set (M.F × M'.F)} (g : GLfin p) {γ} (hγ : AdmissibleWt p γ) {φ}
    (hφ : IsFinCovec p φ) : ((B.B.field44 hγ.namespaceFinSystemVariable).H φ, (B'.B.field44 hγ.namespaceFinSystemVariable).H φ) ∈ B.pull B' 𝒦 g ↔
      (B.H γ φ, B'.H γ (aux49 g φ)) ∈ 𝒦 := by
  simp only [pull, Set.mem_ofPred_eq, SysAction.unit_one_eq, VecImpCovec.gLfinImpUnit _ g φ hφ, eq69 _ hγ]
private theorem mem_pull (B' : FinSystemZeroFbarMassTotalOf p M') {𝒦 : Set (M.F × M'.F)} (g : GLfin p) {d} (hd : d ≠ 0)
    (h : (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦) : (B.X.F d, B'.X.F d) ∈ B.pull B' 𝒦 g := by
  rw [← B.B.one.F hd, ← B'.B.one.F hd]
  exact (B.field_namespaceFin_field_namespaceFin_mem_pull B' g (AdmissibleWt.const 1) hd).2 h
private theorem mem_pull2 (B' : FinSystemZeroFbarMassTotalOf p M') {𝒦 : Set (M.F × M'.F)} (g : GLfin p) {φ} (hφ : IsFinCovec p φ)
    (h : (B.H 1 φ, B'.H 1 (aux49 g φ)) ∈ 𝒦) : (B.X.H φ, B'.X.H φ) ∈ B.pull B' 𝒦 g := by
  rw [← B.B.one.H hφ, ← B'.B.one.H hφ]
  exact (B.field_namespaceFin_field_namespaceFin B' g (AdmissibleWt.const 1) hφ).2 h
private theorem aux371 (B' : FinSystemZeroFbarMassTotalOf p M') {𝒦 : Set (M.F × M'.F)} (z1 : ZeroMemSmul 𝒦) (g : GLfin p) (i : ℕ)
    (hF : ∀ d, ¬ SupportSubsetRange p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, IsFinCovec p φ → LtSingleOne p i φ → (B.H 1 φ, B'.H 1 (aux49 g φ)) ∈ 𝒦) {γ} (hγ : AdmissibleWt p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, IsFinCovec p φ → LtSingleOne p i φ → (B.H γ φ, B'.H γ (aux49 g φ)) ∈ 𝒦 := by
  obtain ⟨h₁, h₂⟩ := (B.closedIs_pull B' z1 g).all B.mass B'.mass B.B B'.B (i := i)
    (fun φ hφ hi => B.mem_pull2 B' g hφ (hH φ hφ hi))
    (fun d hd => B.mem_pull B' g (fun h0 => hd (by simp [h0])) (hF d hd)) hγ.namespaceFinSystemVariable
  exact ⟨fun d hd => (B.field_namespaceFin_field_namespaceFin_mem_pull B' g hγ hd).1 (h₁ d hd), fun φ hφ hi => (B.field_namespaceFin_field_namespaceFin B' g hγ hφ).1 (h₂ φ hφ hi)⟩
theorem cone2 {𝒦 : Set M.F} (z1 : ConeClosedIsClosed 𝒦) (i : ℕ) (hF : ∀ d, ¬ SupportSubsetRange p i d → B.F 1 d ∈ 𝒦)
    (hH : ∀ φ, IsFinCovec p φ → LtSingleOne p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : AdmissibleWt p γ) :
    (∀ d, d ≠ 0 → B.F γ d ∈ 𝒦) ∧ ∀ φ, IsFinCovec p φ → LtSingleOne p i φ → B.H γ φ ∈ 𝒦 :=
  B.aux371 B z1.aux165 1 i hF hH hγ
theorem mem43 {𝒦 : Set M.F} (z1 : ConeClosedIsClosed 𝒦) (i : ℕ) (d₀ : Vec p) (h₀ : d₀ ≠ 0) (hi : SupportSubsetRange p i d₀)
    (hF : ∀ (c : ZMod p) (d : Vec p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → B.F 1 (c • d₀ + d) ∈ 𝒦)
    (hH : ∀ φ, IsFinCovec p φ → LtSingleOne p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : AdmissibleWt p γ) : B.F γ d₀ ∈ 𝒦 := by
  refine (B.field_namespaceFin_field_namespaceFin_mem_pull B (𝒦 := {x | x.1 ∈ 𝒦}) 1 hγ h₀).1 ?_
  refine (B.closedIs_pull B z1.aux165 1).fn215 B.mass B.mass B.B B.B (i := i)
    (fun φ hφ hi => B.mem_pull2 B 1 hφ (hH φ hφ hi)) h₀ hi
    (fun c d hd hd' => B.mem_pull B 1 (fun h0 => ?_) (hF c d hd hd')) hγ.namespaceFinSystemVariable
  obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
  have hl₀ : d₀ l = 0 := by
    by_contra h
    exact (Finset.mem_range.1 (hi (Finsupp.mem_support_iff.2 h))).not_ge (hd' l hl)
  exact Finsupp.mem_support_iff.1 hl (by simpa [hl₀] using DFunLike.congr_fun h0 l)
theorem mem59 (B' : FinSystemZeroFbarMassTotalOf p M') {𝒦 : Set (M.F × M'.F)} (z1 : ZeroMemSmul 𝒦) (g : GLfin p) (i : ℕ)
    (hF : ∀ d, ¬ SupportSubsetRange p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, IsFinCovec p φ → LtSingleOne p i φ → (B.H 1 φ, B'.H 1 (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦) {γ} (hγ : AdmissibleWt p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, IsFinCovec p φ → LtSingleOne p i φ → (B.H γ φ, B'.H γ (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦 :=
  B.aux371 B' z1 g i hF hH hγ
def IsFinCovecImpNe (y : M.F) : Prop := ∀ d φ, IsFinCovec p φ → φ d ≠ 0 → RFiltration.Pred64 (B.F 1 d) (B.H 1 φ) y
private theorem absZero_eq_gt_dimOf (x : ℕ → B.M₀.F) (n : ℕ) :
    absZeroEq14 (fun i => FinSystem.fn101 B.φ (B.dimOf Unit) (x i)) n = FinSystem.fn101 B.φ (B.dimOf Unit) (absZeroEq14 x n) := by
  induction n with
  | zero => exact (zero_eq_zero29 _ _).symm
  | succ n ih => rw [absZeroEq14, absZeroEq14, ih, eq551]
private theorem IsFinCovecImpNe.one_one {B : FinSystemZeroFbarMassTotalOf p M} {y : M.F} (h : B.IsFinCovecImpNe y) :
    (∀ d, d ≠ 0 → inner_ y (B.F 1 d) = 0) ∧ ∀ φ, IsFinCovec p φ → inner_ y (B.H 1 φ) = 0 := by
  have sum : ∀ d φ, IsFinCovec p φ → φ d ≠ 0 → inner_ y (B.F 1 d) + inner_ y (B.H 1 φ) = 0 := fun d φ hφ hd =>
    ((B.opposite2 (AdmissibleWt.const 1) hφ hd).eq_pred_iff y).1 (h d φ hφ hd)
  have diag : ∀ n, inner_ y (B.F 1 (e p n)) + inner_ y (B.H 1 (coordFn p n)) = 0 := fun n =>
    sum _ _ (isFinCovec_coordFn n) (by simp)
  have statement_eq : ∀ n, inner_ y (B.F 1 (e p n)) = inner_ y (B.F 1 (e p 0)) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    have h₀ : (coordFn p 0 + coordFn p n) (e p 0) ≠ 0 := by simp [hn]
    have hφ : IsFinCovec p (coordFn p 0 + coordFn p n) := ⟨fun h0 => h₀ (by simp [h0]), by
      filter_upwards [eventually_gt_atTop n] with m hm
      simp [hm.ne, (Nat.zero_lt_of_lt hm).ne]⟩
    linarith [sum _ _ hφ h₀, sum (e p n) _ hφ (by simp [hn.symm])]
  have h6 := B.X.nrm_absZero_eq_gt_pow_eq_nrm (Function.Embedding.refl ℕ)
  have le : inner_ y (B.F 1 (e p 0)) ≤ 0 := by
    refine le_zero9 (x := fun i => B.F 1 (e p i)) (ξ := y) (C := nrm (B.X.f 0) ^ 2) (fun n => ?_)
      fun i => by rw [inner__eq_inner_ _ y, statement_eq i]
    simp only [B.one_eq16 (ne_zero12 _), B.absZero_eq_gt_dimOf, nrm_eq_nrm16]
    exact (h6 n).1.le
  have ge : -inner_ y (B.F 1 (e p 0)) ≤ 0 := by
    refine le_zero9 (x := fun i => B.H 1 (coordFn p i)) (ξ := y) (C := nrm (B.X.f 0) ^ 2) (fun n => ?_)
      fun i => by rw [inner__eq_inner_ _ y]; linarith [statement_eq i, diag i]
    simp only [B.one_eq11 (isFinCovec_coordFn _), B.absZero_eq_gt_dimOf, nrm_eq_nrm16]
    exact (h6 n).2.le
  refine ⟨fun d hd => ?_, fun φ hφ => ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
    linarith [sum d _ (isFinCovec_coordFn l) (Finsupp.mem_support_iff.1 hl), diag l, statement_eq l]
  · obtain ⟨l, hl⟩ := hφ.aux463
    linarith [sum _ φ hφ hl, statement_eq l]
theorem IsFinCovecImpNe.field44 {B : FinSystemZeroFbarMassTotalOf p M} {y : M.F} (h : B.IsFinCovecImpNe y) {γ} (hγ : AdmissibleWt p γ) :
    (∀ d, d ≠ 0 → inner_ y (B.F γ d) = 0) ∧ (∀ φ, IsFinCovec p φ → inner_ y (B.H γ φ) = 0) ∧
      ∀ d φ, IsFinCovec p φ → φ d ≠ 0 → RFiltration.Pred64 (B.F γ d) (B.H γ φ) y := by
  obtain ⟨h₁, h₂⟩ := B.cone2 (coneClosed_abs_zero_le B.totalOf_eq y) 0 (fun d hd => (h.one_one.1 d fun h0 => hd (by simp [SupportSubsetRange, h0])).ge)
    (fun φ hφ _ => (h.one_one.2 φ hφ).ge) hγ
  have zero : ∀ d φ, IsFinCovec p φ → φ d ≠ 0 → inner_ y (B.F γ d) = 0 ∧ inner_ y (B.H γ φ) = 0 := fun d φ hφ hd => by
    have hF : 0 ≤ inner_ y (B.F γ d) := h₁ d fun h0 => hd (by rw [h0, map_zero])
    have hH : 0 ≤ inner_ y (B.H γ φ) := h₂ φ hφ fun l hl => absurd hl l.not_lt_zero
    constructor <;> linarith [(B.opposite2 hγ hφ hd).inner__inner__le y]
  refine ⟨fun d hd => ?_, fun φ hφ => ?_, fun d φ hφ hd => ((B.opposite2 hγ hφ hd).eq_pred_iff y).2 ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
    exact (zero d _ (isFinCovec_coordFn l) (Finsupp.mem_support_iff.1 hl)).1
  · obtain ⟨l, hl⟩ := hφ.aux463
    exact (zero _ φ hφ hl).2
  · rw [(zero d φ hφ hd).1, (zero d φ hφ hd).2, add_zero]
theorem isFin4 {y : M.F} (hF : ∀ d, d ≠ 0 → 0 ≤ inner_ y (B.F 1 d)) (hH : ∀ φ, IsFinCovec p φ → 0 ≤ inner_ y (B.H 1 φ)) :
    B.IsFinCovecImpNe y := fun d φ hφ hd => by
  have opposite2 := B.opposite2 (AdmissibleWt.const 1) hφ hd
  exact (opposite2.eq_pred_iff y).2 (le_antisymm (opposite2.inner__inner__le y)
    (add_nonneg (hF d fun h0 => hd (by rw [h0, map_zero])) (hH φ hφ)))
theorem coneClosed_abs_isFin : ConeClosedIsClosed {y | B.IsFinCovecImpNe y} := by
  have h : ∀ d φ, IsFinCovec p φ → φ d ≠ 0 → ConeClosedIsClosed {y | RFiltration.Pred64 (B.F 1 d) (B.H 1 φ) y} := fun d φ hφ hd =>
    coneClosed_abs_pred B.totalOf_eq (B.opposite2 (AdmissibleWt.const 1) hφ hd)
  refine ⟨⟨fun d φ hφ hd => (h d φ hφ hd).cone.zero,
    fun c x hx d φ hφ hd => (h d φ hφ hd).cone.smul c x (hx d φ hφ hd),
    fun x hx y hy d φ hφ hd => (h d φ hφ hd).cone.box x (hx d φ hφ hd) y (hy d φ hφ hd)⟩, ?_,
    fun N z s hz d φ hφ hd => (h d φ hφ hd).fib N z s fun v fn94 => hz v fn94 d φ hφ hd⟩
  simp only [IsFinCovecImpNe, Set.ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun hd =>
    (h d φ hφ hd).closed
def nrmUnivEq (l : ℝ≥0) : ℝ :=
  nrm (eqGtEq5 p Finset.univ (fun v => l • B.F 1 (absInftyEq3 p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) OnePoint.infty) ^ 2
private theorem nrmUniv_eq_smul (l : ℝ≥0) : B.nrmUnivEq l = (l • B.X).fn109 := by
  have line : ∀ v, absInftyEq3 p (Finsupp.single 0 1) (Finsupp.single 1 1) v = absInftyEqGtOne v := fun v => by
    induction v using OnePoint.rec <;> rfl
  rw [VecImpCovec.fn109, VecImpCovec.fieldEqGt, ← nrm_eq_nrm16 B.φ (B.dimOf Unit), ← field_eq_gt_eq_field]
  simp only [nrmUnivEq, line, B.one_eq16 (absInfty_ne_zero2 _), VecImpCovec.smul_eq_smul12, smul_eq_smul42]
  rfl
theorem nrmUniv_eq_add_one {l : ℝ≥0} (hl : 0 < l) : B.nrmUnivEq l = (p + 1) ^ 2 * l ^ 2 / 2 * B.m.real Set.univ +
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  have mass : nrm (B.X.f 0) ^ 2 = B.m.real Set.univ := by
    rw [← B.B.one.1, ← inner__eq_nrm_pow2]
    simpa [ImpGeZeroDivMeasurable.const, m] using B.B.inner__eq (.const 1) (.const 1)
  rw [nrmUniv_eq_smul, VecImpCovec.eq_add_one_pow B.mass, ← VecImpCovec.nrm_star_eq_smul B.mass B.X l OnePoint.infty,
    B.B.nrm_star_infty_pow B.mass l hl, VecImpCovec.f, VecImpCovec.smul_eq_smul12, nrm_smul_eq_mul_nrm, mul_pow, mass, m]
  ring
theorem eq371 (B' : FinSystemZeroFbarMassTotalOf p M') (hm : B.m Set.univ = B'.m Set.univ) (h : ∀ l, B.nrmUnivEq l ≤ B'.nrmUnivEq l) :
    B.m = B'.m := by
  refine eq117 B.ico_one_eq_zero2 B'.ico_one_eq_zero2 hm fun l hl => ?_
  have le := h l
  rwa [B.nrmUniv_eq_add_one hl, B'.nrmUniv_eq_add_one hl, Measure.real, Measure.real, hm, add_le_add_iff_left] at le
end FinSystemZeroFbarMassTotalOf

end CoreLib.ModP
