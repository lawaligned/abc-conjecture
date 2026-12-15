module

public import Arithmetic.CoreLib.ModP.AndUnitZeroEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSEqEq
open MetricCone Convexity

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open VecImpCovec

theorem eq151 {G : Type} [Group G] {M N : FinSystem.{0} K} {a : SysAction G M} {b : SysAction G N} {i j : HomTov747052DimOf a b}
    (h : ∀ ι [Fintype ι] A, i.hom.app ι A = j.hom.app ι A) : i = j := by
  obtain ⟨φ, _, _⟩ := i
  obtain ⟨ψ, _, _⟩ := j
  obtain rfl : φ = ψ := LatticeSystem.Hom.ext h
  rfl

theorem ge_zero_denseRange_and (m : Measure ℝ) [IsFiniteMeasure m] :
    ∃ l : ℕ → ℝ≥0, DenseRange l ∧ ∀ n, ZeroLtAndAbsEq p m (l n) := by
  have dense : Dense {l : ℝ≥0 | ZeroLtAndAbsEq p m l} := dense_iff_exists_between.2 fun s t h => by
    obtain ⟨x, hx, h₁, h₂⟩ := (((ge_zero_abs_not_zeroLt_countable (p := p) m).image NNReal.toReal).dense_compl ℝ).exists_between
      (NNReal.coe_lt_coe.2 h)
    lift x to ℝ≥0 using s.2.trans h₁.le
    exact ⟨x, by_contra fun hn => hx ⟨x, hn, rfl⟩, h₁, h₂⟩
  obtain ⟨t, sub, count, ht⟩ := dense.exists_countable_dense_subset
  obtain ⟨l, rfl⟩ := count.exists_eq_range ht.nonempty
  exact ⟨l, ht, fun n => sub ⟨n, rfl⟩⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem compatEq {σ : Struct47 K p} {Y P γ δ} (hY : σ.Struct57 Y γ) (hP : σ.Struct57 P δ) (hc : ZeroAndZero Y P) (hu : P.NrmStarOne)
    (h : CompatEqSection (σ.B.field44 γ) (σ.B.field44 δ)) : CompatEqSection Y P := by
  refine ⟨hc, hu, (sq_eq_sq₀ (zero_le_nrm _) dist_nonneg).1 ?_⟩
  change Y.S ^ 2 = field32 Y P ^ 2
  rw [σ.pow_eq_integralMul2 hY, ← σ.B.field_pow_eq_integralMul σ.S.tgt.one, h.eq, field_pow_eq_add h.compat, field_pow_eq_add hc, (hY.Pred33.zeroAnd11 hP.Pred33 hc).2,
    hY.Pred33.1, hP.Pred33.1, FintypeSubApp.unit2, FintypeSubApp.unit2, nrm_unit_eq_nrm3, nrm_unit_eq_nrm3]

structure Over (σ τ : Struct47 K p) (E : Ext σ.S τ.S) : Prop where
  X : τ.X = σ.X.fn266 E.i
  field44 : ∀ γ, τ.B.field44 γ = (σ.B.field44 γ).fn266 E.i'
theorem over_push (σ : Struct47 K p) {T} (E : Ext σ.S T) : Over σ (σ.push E) E :=
  ⟨rfl, σ.B.map_field_eq_field σ.S.tgt.one _⟩
omit [IsAlgClosed K] in
theorem Over.struct3 {σ τ : Struct47 K p} {E : Ext σ.S τ.S} (h : Over σ τ E) {Y γ} (hY : σ.Struct57 Y γ) :
    τ.Struct57 (Y.fn266 E.i) γ :=
  ⟨h.X ▸ (zeroAnd_iff_zeroAnd2 E.i).2 hY.compat, h.field44 γ ▸ E.aux462 hY.Pred33⟩

theorem ext_over_and_vecImp (s : ℕ → Struct47 K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S)
    (h : ∀ n, Over (s n) (s (n + 1)) (E n)) :
    ∃ (Ω : Struct47 K p) (L : ∀ n, Ext (s n).S Ω.S), (∀ n, Over (s n) Ω (L n)) ∧
      ∀ n (Y : VecImpCovec (s n).S.src.a), (Y.fn266 (E n).i).fn266 (L (n + 1)).i = Y.fn266 (L n).i := by
  obtain ⟨T, L, hL⟩ := ext_fintype_add_one_app_eq_app (fun n => (s n).S) E
  have src : ∀ n (Y : VecImpCovec (s n).S.src.a), (Y.fn266 (E n).i).fn266 (L (n + 1)).i = Y.fn266 (L n).i := fun n Y =>
    congrArg Y.fn266 (eq151 (i := (E n).i.trans (L (n + 1)).i) (hL n).1)
  have tgt : ∀ n (Y : VecImpCovec (s n).S.tgt.a), (Y.fn266 (E n).i').fn266 (L (n + 1)).i' = Y.fn266 (L n).i' := fun n Y =>
    congrArg Y.fn266 (eq151 (i := (E n).i'.trans (L (n + 1)).i') (hL n).2)
  refine ⟨(s 0).push (L 0), L, fun n => ?_, src⟩
  induction n with
  | zero => exact over_push _ _
  | succ n ih => exact ⟨by rw [ih.X, (h n).X, src], fun γ => by rw [ih.field44, (h n).field44, tgt]⟩

end CoreLib.ModP.NSEqEq
