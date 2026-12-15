module

public import Arithmetic.CoreLib.ModP.AdmissibleWtComp
public import Arithmetic.CoreLib.ModP.OneLmapDomainEqLmapDomain

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSExistsVarPath
open MetricCone VecImpCovec
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} K} {a : SysAction (GLfin p) M} {L : Type}

theorem linearIndependent_zMod3 {i j : ℕ} (h : i ≠ j) : LinearIndependent (ZMod p) ![e p i, e p j] :=
  LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa [h] using congrArg (coordFn p i) hst, by simpa [h.symm] using congrArg (coordFn p j) hst⟩

theorem predDef_predDef {X Y : VecImpCovec a} (h : ZeroAndZero X Y) (i j : ℕ) : Y.PredDefEqv i (X.f j) ∧ Y.PredDefEqv i (X.h j) := by
  rcases eq_or_ne i j with rfl | ne
  · exact ⟨h.pred44 (isFinCovec_coordFn i) (by simp) (ne_zero12 i) (.inr ⟨1, (one_smul _ _).symm⟩),
      h.pred35 (isFinCovec_coordFn i) (by simp) (isFinCovec_coordFn i) (.inr ⟨1, (one_smul _ _).symm⟩)⟩
  · exact ⟨h.pred44 (isFinCovec_coordFn i) (by simp) (ne_zero12 j) (.inl (by simp [ne])),
      h.pred35 (isFinCovec_coordFn i) (by simp) (isFinCovec_coordFn j) (.inl (by simp [ne.symm]))⟩

section Block
variable [Fintype L] {t : L → ℕ ↪ ℕ} (ht : Pred24 t) {δ : GLfin p →* GLfin p} (hδ : MemOneEq t Finset.univ δ)
include ht hδ
theorem gLfin_comp_eq_gt (X : VecImpCovec a) (l : L) :
    GLfinNeZero (a.comp δ) (fun d => X.F (lmapDomainDefCovec (t l) d)) fun φ => X.H (fn174 (t l) φ) :=
  { gLfin_comp_theoremG_eq X (t l) with
    gLfinNeZeroImpUnit g d hd := by rw [SysAction.comp_unit_eq_unit, X.gLfinNeZeroImpUnit _ _ (lmapDomain_ne_zero hd), (hδ g).1 l (Finset.mem_univ l)]
    gLfinImpUnit g φ hφ := (X.gLfinImpUnit _ _ (hφ.fn174 _)).trans (congrArg X.H (hδ.aux49 ht g l φ)) }
def fn246 (X : VecImpCovec a) (l : L) : VecImpCovec (a.comp δ) := (gLfin_comp_eq_gt ht hδ X l).fn279
theorem eq468 (X : VecImpCovec a) (l : L) (i : ℕ) : (fn246 ht hδ X l).f i = X.f (t l i) := eq436 X (t l) i
theorem eq509 (X : VecImpCovec a) (l : L) (i : ℕ) : (fn246 ht hδ X l).h i = X.h (t l i) := eq459 X (t l) i
theorem zeroAnd12 {X Y : VecImpCovec a} (h : ZeroAndZero X Y) (l l' : L) : ZeroAndZero (fn246 ht hδ X l) (fn246 ht hδ Y l') := by
  simp only [ZeroAndZero, PredDefEqv, eq468, eq509]
  exact ⟨(predDef_predDef h _ _).1, (predDef_predDef h _ _).2, (predDef_predDef h _ _).1, (predDef_predDef h _ _).2⟩
theorem eq_zero107 [DecidableEq L] {X Y : VecImpCovec a} (h : ZeroAndZero X Y) (l l' : L) :
    eq63 (fn246 ht hδ X l) (fn246 ht hδ Y l') = if l = l' then eq63 X Y else 0 := by
  rw [eq63, eq468, eq468]
  split_ifs with e
  · exact e ▸ h.inner__eq3 (ne_zero12 _)
  · exact h.inner__eq_zero16 (linearIndependent_zMod3 fun e' => Set.disjoint_left.1 (ht e) ⟨0, rfl⟩ ⟨0, e'.symm⟩)
end Block

section Products
variable {X : Type} [MetricSpace X] [MetricCone X] [Convexity X] {m : Measure ℝ} [IsFiniteMeasure m]
  (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {f : ImpGeZeroDivMeasurable (p := p) → X}
  (hf : ∀ γ γ', inner_ (f γ) (f γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
include supp hf
theorem eq359 {γ γ' arg49 : ImpGeZeroDivMeasurable} (h : ∀ μ, arg49.1 μ = γ.1 μ + γ'.1 μ) : f arg49 = f γ ⊞₂ f γ' := by
  have add : ∀ η, inner_ (f η) (f arg49) = inner_ (f η) (f γ) + inner_ (f η) (f γ') := fun η => by
    rw [hf, hf, hf, ← integral_add (integrable_eq_gt_mul2 supp η.2 γ.2) (integrable_eq_gt_mul2 supp η.2 γ'.2)]
    simp only [h, NNReal.coe_add, mul_add]
  have sq : nrm (f γ ⊞₂ f γ') ^ 2 = nrm (f arg49) ^ 2 := by
    rw [nrm_pow_eq_nrm_pow_add_nrm, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, add, inner__eq_inner_ (f arg49), inner__eq_inner_ (f arg49), add, add,
      inner__eq_inner_ (f γ') (f γ)]
    ring
  exact eq298 ((sq_le_sq₀ (zero_le_nrm _) (zero_le_nrm _)).1 sq.ge) (by rw [sq, ← inner__eq_nrm_pow2, add])
omit supp [Fact p.Prime] [IsFiniteMeasure m] in
theorem eq_smul {c : ℝ≥0} {γ γ' : ImpGeZeroDivMeasurable} (h : ∀ μ, γ'.1 μ = c * γ.1 μ) : f γ' = c • f γ := by
  have mul : ∀ η, inner_ (f η) (f γ') = c * inner_ (f η) (f γ) := fun η => by
    rw [hf, hf, ← integral_const_mul]
    simp only [h, NNReal.coe_mul, mul_left_comm]
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_pow_eq_pow_add, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, inner__smul_eq_inner_, inner__smul_eq_mul_inner_2, mul, inner__eq_inner_ (f γ'), mul]
  ring
end Products

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def eqGtZeroTransEq (P : ImpGeZeroDivMeasurable (p := p) → VecImpCovec a) (m : Measure ℝ) [fin : IsFiniteMeasure m]
    (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : ∀ γ γ', ZeroAndZero (P γ) (P γ'))
    (hip : ∀ γ γ', eq63 (P γ) (P γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
    (field124 : ∀ (I : Set ℝ) (γ : ImpGeZeroDivMeasurable), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) → (P γ).NrmStarOne) :
    MeasureFinIsFiniteMeasureSuppIco (P (.const 1)) :=
  have x2 := fun γ γ' => ((hc γ γ').inner__eq4 (isFinCovec_coordFn 0)).trans (hip γ γ')
  { m := m, fin := fin, supp := supp, field44 := P, inner__eq := hip, one := ⟨rfl, rfl⟩, setImpGeOne := field124
    add γ γ' _ h := ⟨hc γ γ', eq359 supp hip h, eq359 supp x2 h⟩
    smul _ _ _ h := ⟨eq_smul hip h, eq_smul x2 h⟩ }

variable [IsAlgClosed K]
private theorem eq_map_eq_gt (hM : M.totalOf = 1) (X₀ : VecImpCovec a) (Y : L → VecImpCovec a) (hc : ∀ i j, ZeroAndZero (Y i) (Y j))
    {s : List L} (hs : s.Nodup) : ∃ Z : VecImpCovec a, (∀ d, Z.F d = (s.map fun i => (Y i).F d).foldr (· ⊞₂ ·) 0) ∧
      (∀ φ, Z.H φ = (s.map fun i => (Y i).H φ).foldr (· ⊞₂ ·) 0) ∧
      (∀ V, (∀ i, ZeroAndZero (Y i) V) → ZeroAndZero Z V ∧ eq63 Z V = (s.map fun i => eq63 (Y i) V).sum) ∧
      ((∀ i j, i ≠ j → eq63 (Y i) (Y j) = 0) → (∀ i, (Y i).NrmStarOne) → Z.NrmStarOne) := by
  induction s with
  | nil =>
    refine ⟨(0 : ℝ≥0) • X₀, by simp, by simp, fun V _ => ⟨?_, by simp [eq63, VecImpCovec.f]⟩, fun _ _ => zero_ge_zero_smul_nrmStar hM X₀⟩
    have : V.PredDefEqv 0 0 := (V.opposite2.eq_pred_iff 0).2 (by simp)
    simp only [ZeroAndZero, smul_eq_smul12, smul_eq_smul19, MetricCone.zero_ge_zero_smul, this, and_self]
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.1 hs
    obtain ⟨Z, hF, hH, hV, hU⟩ := ih hs
    obtain ⟨h6, h8⟩ := hV (Y i) fun j => hc j i
    have sum := box3 h6.symm
    refine ⟨(Y i).box Z h6.symm, fun d => congrArg ((Y i).F d ⊞₂ ·) (hF d), fun φ => congrArg ((Y i).H φ ⊞₂ ·) (hH φ),
      fun V h => ⟨sum.zeroAnd11 (h i) (hV V h).1, ?_⟩, fun neImpImp field124 => NrmStarOne.aux16 hM sum ?_ (field124 i) (hU neImpImp field124)⟩
    · rw [sum.eq63 (h i) (hV V h).1, (hV V h).2, List.map_cons, List.sum_cons]
    · rw [eq63, inner__eq_inner_]
      refine h8.trans (List.sum_eq_zero fun x hx => ?_)
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact neImpImp j i fun e => hi (e ▸ hj)

theorem eq_eq_eq [Fintype L] (hM : M.totalOf = 1) (X₀ : VecImpCovec a) (Y : L → VecImpCovec a)
    (hc : ∀ i j, ZeroAndZero (Y i) (Y j)) : ∃ Z : VecImpCovec a, (∀ d, Z.F d = bigSum Finset.univ fun i => (Y i).F d) ∧
      (∀ φ, Z.H φ = bigSum Finset.univ fun i => (Y i).H φ) ∧
      (∀ V, (∀ i, ZeroAndZero (Y i) V) → ZeroAndZero Z V ∧ eq63 Z V = ∑ i, eq63 (Y i) V) ∧
      ((∀ i j, i ≠ j → eq63 (Y i) (Y j) = 0) → (∀ i, (Y i).NrmStarOne) → Z.NrmStarOne) := by
  simpa only [Finset.sum_map_toList, bigSum] using eq_map_eq_gt hM X₀ Y hc (Finset.nodup_toList Finset.univ)

end CoreLib.ModP.NSExistsVarPath
