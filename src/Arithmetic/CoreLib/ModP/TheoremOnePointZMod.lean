module

public import Arithmetic.CoreLib.ModP.Eqv2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSMemIcoOne
open MetricCone Convexity

section State
variable {K : Type} [Field K] {M N P : FinSystem.{0} K}
def eqMap_leEq (M : FinSystem.{0} K) : FinSystem.FintypeSubImp M M where
  eq53 _ _ := OrderHom.id
  dimOfEqDimOf _ _ _ := rfl
  top_eq _ _ := rfl
  map_le _ _ := le_rfl
  le_comap _ _ := le_rfl
  field86 _ _ := rfl
def eqCompEq (d : FinSystem.FintypeSubImp M N) (d' : FinSystem.FintypeSubImp N P) : FinSystem.FintypeSubImp M P where
  eq53 ι _ := (d'.eq53 ι).comp (d.eq53 ι)
  dimOfEqDimOf ι _ A := (d'.dimOfEqDimOf ι _).trans (d.dimOfEqDimOf ι A)
  top_eq ι _ := by simp [d.top_eq, d'.top_eq]
  map_le t A := (d'.map_le t _).trans ((d'.eq53 _).mono (d.map_le t A))
  le_comap t B := ((d'.eq53 _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  field86 A B := by simp [d.field86, d'.field86]
theorem eqComp_unit_eq_unit (d : FinSystem.FintypeSubImp M N) (d' : FinSystem.FintypeSubImp N P) (x) :
    (eqCompEq d d').unit2 x = d'.unit2 (d.unit2 x) := rfl

structure Struct43 (𝒢 : Set (M.F × M.F)) : Type 1 where
  N : FinSystem.{0} K
  d : FinSystem.FintypeSubImp M N
  opposite2 : ∀ g ∈ 𝒢, RFiltration.Opposite (d.unit2 g.1) (d.unit2 g.2)
variable {𝒢 : Set (M.F × M.F)}
@[reducible] def Struct43.init (h : ∀ g ∈ 𝒢, RFiltration.Opposite g.1 g.2) : Struct43 𝒢 := ⟨M, eqMap_leEq M, h⟩
theorem Struct43.init_unit_eq (h : ∀ g ∈ 𝒢, RFiltration.Opposite g.1 g.2) (x) : (Struct43.init h).d.unit2 x = x := rfl

theorem Struct43.unit_eq_unit8 (σ : Struct43 𝒢) {n n' x : M.F} (h : (n, n') ∈ 𝒢) (hx : RFiltration.Pred64 n n' x) :
    σ.d.unit2 (x ⊞₂ n) = σ.d.unit2 x ⊞₂ σ.d.unit2 n ∧ σ.d.unit2 (x ⊞₂ n') = σ.d.unit2 x ⊞₂ σ.d.unit2 n' :=
  have h₁ := pred_unit_and_inner_ σ.d (σ.opposite2 _ h) hx
  ⟨unit_eq_unit14 σ.d h₁.2.1.le, unit_eq_unit14 σ.d h₁.2.2.le⟩

theorem Struct43.inner__unit_le_inner__unit_and_inner_ (σ : Struct43 𝒢) {V : M.F} (hV : ∀ g ∈ 𝒢, RFiltration.Pred64 g.1 g.2 V) :
    ∃ τ : Struct43 𝒢, (∀ x y, inner_ (σ.d.unit2 x) (σ.d.unit2 y) ≤ inner_ (τ.d.unit2 x) (τ.d.unit2 y)) ∧
      (∀ z, inner_ (τ.d.unit2 z) (τ.d.unit2 V) = inner_ (σ.d.unit2 z) (σ.d.unit2 V)) ∧
      ∀ z x, inner_ (τ.d.unit2 z) (τ.d.unit2 x ⊞₂ τ.d.unit2 V) =
        inner_ (τ.d.unit2 z) (τ.d.unit2 x) + inner_ (τ.d.unit2 z) (τ.d.unit2 V) := by
  obtain ⟨N, c, V', hc⟩ := FinSystem.oppositeInner σ.N (σ.d.unit2 V)
  have opposite2 : ∀ g ∈ 𝒢, RFiltration.Opposite ((eqCompEq σ.d c).unit2 g.1) ((eqCompEq σ.d c).unit2 g.2) := fun g hg => by
    rw [eqComp_unit_eq_unit, eqComp_unit_eq_unit]
    exact (opposite_unit_and_pred_unit_and_pred hc (σ.opposite2 g hg) (pred_unit_and_inner_ σ.d (σ.opposite2 g hg) (hV g hg)).1).1
  refine ⟨⟨N, eqCompEq σ.d c, opposite2⟩, fun x y => ?_, fun z => ?_, fun z x => ?_⟩ <;> simp only [eqComp_unit_eq_unit]
  · exact inner__le_inner__unit3 c _ _
  · exact hc.inner__eq _
  · exact Struct39.inner__add_inner__inner_ hc.opposite2 ((hc.opposite2.eq_pred_iff _).1 (hc.pred5 (σ.d.unit2 x)))
      ((hc.opposite2.eq_pred_iff _).1 (hc.pred5 (σ.d.unit2 z)))

theorem pred83 {L : Type*} [ValLattice L] {n n' x y : RFiltration L} (h : RFiltration.Opposite n n') (hx : RFiltration.Pred64 n n' x)
    (hy : RFiltration.Pred64 n n' y) : RFiltration.Pred64 n n' (x ⊞₂ y) :=
  (h.eq_pred_iff _).2 (Struct39.box h ((h.eq_pred_iff _).1 hx) ((h.eq_pred_iff _).1 hy))
end State

section Frames
variable {p : ℕ} [Fact p.Prime]
def fn241 : OnePoint (ZMod p) → Vec p
  | OnePoint.infty => e p 0
  | (_ : ZMod p) => -e p 1
def absInftyEq2 : OnePoint (ZMod p) → Covec p
  | OnePoint.infty => coordFn p 1
  | (_ : ZMod p) => coordFn p 0
theorem absInfty_eq_one (s : OnePoint (ZMod p)) : absInftyEqGtCoordFn s (fn241 s) = 1 := by
  induction s using OnePoint.rec <;> simp [absInftyEqGtCoordFn, fn241]
theorem absInfty_ne_zero3 (s : OnePoint (ZMod p)) : absInftyEqGtCoordFn s (fn241 s) ≠ 0 := by
  rw [absInfty_eq_one]; exact one_ne_zero
theorem ne_zero42 (s : OnePoint (ZMod p)) : fn241 s ≠ 0 := fun h => absInfty_ne_zero3 s (by rw [h, map_zero])
theorem absInfty_eq_zero (s : OnePoint (ZMod p)) : absInftyEqGtCoordFn s (absInftyEqGtOne s) = 0 := absInfty_eq_zero_iff_eq.2 rfl
theorem absInfty_zero_zMod_onePoint_zMod_eq_zero : absInftyEqGtOne ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [absInftyEqGtOne]

theorem one_zero_eq_absInfty2 (s : OnePoint (ZMod p)) :
    ∃ g : GLfin p, g.1 (e p 0) = absInftyEqGtOne s ∧ g.1 (e p 1) = fn241 s ∧ aux49 g (coordFn p 1) = absInftyEqGtCoordFn s := by
  have hf : IsFinCovec p (absInftyEq2 s) := by induction s using OnePoint.rec <;> exact isFinCovec_coordFn _
  obtain ⟨g, hg⟩ := GLfin.eq339 ![absInftyEqGtOne s, fn241 s] ![absInftyEq2 s, absInftyEqGtCoordFn s]
    (fun i => by fin_cases i; exacts [hf, isFinCovec_absInfty s]) (fun i j => by
      induction s using OnePoint.rec <;> fin_cases i <;> fin_cases j <;> simp [absInftyEq2, absInftyEqGtCoordFn, absInftyEqGtOne, fn241])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
def theoremOnePointZMod (s : OnePoint (ZMod p)) : GLfin p := (one_zero_eq_absInfty2 s).choose
theorem theoremOne_one_zero_eq (s : OnePoint (ZMod p)) : (theoremOnePointZMod s).1 (e p 0) = absInftyEqGtOne s := (one_zero_eq_absInfty2 s).choose_spec.1
theorem theoremOne_one_eq (s : OnePoint (ZMod p)) : (theoremOnePointZMod s).1 (e p 1) = fn241 s := (one_zero_eq_absInfty2 s).choose_spec.2.1
theorem aux_theoremOne_coordFn_one (s : OnePoint (ZMod p)) : aux49 (theoremOnePointZMod s) (coordFn p 1) = absInftyEqGtCoordFn s :=
  (one_zero_eq_absInfty2 s).choose_spec.2.2

theorem span_zMod_zero_one (s : OnePoint (ZMod p)) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {absInftyEqGtOne s, fn241 s} := by
  induction s using OnePoint.rec with
  | infty => rw [Set.pair_comm]; rfl
  | coe s =>
    change _ = Submodule.span (ZMod p) {e p 0 + s • e p 1, -e p 1}
    refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      simp only [SetLike.mem_coe, Submodule.mem_span_pair]
    · exact ⟨⟨1, s, by simp⟩, ⟨0, -1, by simp⟩⟩
    · exact ⟨⟨1, s, by simp⟩, ⟨0, -1, by simp⟩⟩
theorem linearIndependent_zMod_zero_one : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  exact ⟨by simpa using congrArg (coordFn p 0) h, by simpa using congrArg (coordFn p 1) h⟩

variable {K : Type} [Field K] {M : FinSystem.{0} K} {a : SysAction (GLfin p) M}
open VecImpCovec
theorem eq494 (X : VecImpCovec a) (s : OnePoint (ZMod p)) : X.V = X.F (absInftyEqGtOne s) ⊞₂ X.F (fn241 s) :=
  X.eq195 linearIndependent_zMod_zero_one (span_zMod_zero_one s)
theorem eq398 {X Y : VecImpCovec a} (h : Eqv X Y) : X.V = Y.V := by
  rw [V, V, f, f, h.F (ne_zero12 0), h.F (ne_zero12 1)]
theorem smul_eq_smul31 (t : ℝ≥0) (X : VecImpCovec a) : (t • X).V = t • X.V := (smul_eq_smul t _ _).symm
theorem eq396 {X Y Z : VecImpCovec a} (h : Eq4 X Y Z) : Z.V = X.V ⊞₂ Y.V := by
  have opposite2 : ∀ i, RFiltration.Opposite (Y.f i) (Y.h i) := fun i => Y.aux482 (isFinCovec_coordFn i) (by simp)
  have par : ∀ {W : VecImpCovec a}, ZeroAndZero W Y → ∀ i j, Struct39 (Y.f i) (Y.h i) (W.f j) := fun hW i j =>
    ((opposite2 i).eq_pred_iff _).1 (hW.pred44 (isFinCovec_coordFn i) (by simp) (ne_zero12 j) (by
      rcases eq_or_ne i j with rfl | hij
      · exact .inr ⟨1, by simp⟩
      · exact .inl (by simp [hij])))
  have h6 : ∀ i, Struct39 (Y.f i) (Y.h i) (X.f 0 ⊞₂ X.f 1) := fun i => Struct39.box (opposite2 i) (par h.1 i 0) (par h.1 i 1)
  rw [V, V, V, f, f, h.F (ne_zero12 0), h.F (ne_zero12 1),
    ← Struct39.eq520 (opposite2 1) (Struct39.box (opposite2 1) (par h.1 1 0) (par Y.zeroAnd13 1 0)) (par h.1 1 1),
    ← Struct39.eq520 (opposite2 1) (h6 1) (par Y.zeroAnd13 1 0), eq70 (X.f 0 ⊞₂ Y.f 0) (X.f 1),
    ← Struct39.eq520 (opposite2 0) (par h.1 0 1) (par h.1 0 0), eq70 (X.f 1)]
theorem dist_le_mul4 {X Y : VecImpCovec a} (h : ZeroAndZero X Y) : dist X.V Y.V ≤ 2 * dist (X.f 0) (Y.f 0) := by
  have h₁ : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_pow_eq_pow_add, dist_pow_eq_pow_add, X.nrm_eq2 (ne_zero12 1), Y.nrm_eq2 (ne_zero12 1),
      h.inner__eq3 (ne_zero12 1)]
  rw [V, V]
  linarith [dist_dist2 (X.f 0) (X.f 1) (Y.f 0) (Y.f 1)]
open Classical in
theorem nrm_pow_eq_nrm_pow_div (X : VecImpCovec a) (s : OnePoint (ZMod p)) : nrm (X.fn203 s) ^ 2 = nrm (X.f 0) ^ 2 / 2 := by
  rw [← inner__eq_nrm_pow2, X.zeroAnd13.inner__eq_div_sub, ite_eq_left rfl, eq63, inner__eq_nrm_pow2]
end Frames

end CoreLib.ModP.NSMemIcoOne
