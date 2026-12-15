module

public import Arithmetic.CoreLib.ModP.ZeroZModOnePointZMod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSEqv
open MetricCone Convexity VecImpCovec NSNeImpNe
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N}

theorem one_zero_eq_inv {d : Vec p} {φ : Covec p} (hφ : IsFinCovec p φ) (hd : φ d ≠ 0) :
    ∃ g : GLfin p, g.1 (e p 0) = (φ d)⁻¹ • d ∧ aux49 g (coordFn p 0) = φ := by
  obtain ⟨g, hg⟩ := GLfin.eq339 ![(φ d)⁻¹ • d] ![φ] (by simpa using hφ) (by simp [hd])
  exact ⟨g, hg 0⟩

theorem zero_mem_and_zero (Y : VecImpCovec a) {𝒦 : Set M.F} (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (n : ℕ) (h : ∀ l > n, ∀ s, a.unit2 (theoremAtSwapTheorem p 1 l) (Y.fn203 s) ∈ 𝒦) :
    Y.f 0 ∈ 𝒦 ∧ Y.h 0 ∈ 𝒦 := by
  have lim : ∀ s z, Tendsto (absZeroEq7 fun l => a.unit2 (theoremAtSwapTheorem p 1 (l + n + 1)) (Y.fn203 s)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • z)) → z ∈ 𝒦 := fun s z hz => by
    have fn230 := hc.mem_of_tendsto hz (.of_forall fun k =>
      absZero_mem (memIcc2 hs hb) k fun l _ => h _ (by omega) s)
    simpa [← mul_smul] using hs 2 _ fn230
  exact ⟨lim _ _ (Y.tendsto_absZero_eq_gt_unit_theoremAt_one n).1, lim _ _ (Y.tendsto_absZero_eq_gt_unit_theoremAt_one n).2⟩

theorem smul_mem_abs_zero (u : M.F) (c : ℝ≥0) : ∀ z ∈ {z | 0 ≤ inner_ z u}, c • z ∈ {z | 0 ≤ inner_ z u} := fun z hz => by
  rw [Set.mem_ofPred_eq, inner__smul_eq_mul_inner_]
  exact mul_nonneg c.2 hz
theorem mem_abs_zero_le (u : M.F) : ∀ z ∈ {z | 0 ≤ inner_ z u}, ∀ w ∈ {z | 0 ≤ inner_ z u}, z ⊞₂ w ∈ {z | 0 ≤ inner_ z u} :=
  fun _ hz _ hw => mem47 (isClosedConvex_abs_zero_le u).2 (smul_mem_abs_zero u) hz hw

theorem inner__eq_zero26 (X : VecImpCovec a) (g : GLfin p) {u : M.F}
    (h : ∀ s t, s ≠ t → inner_ u (X.F (g.1 (absInftyEqGtOne s))) + inner_ u (X.H (aux49 g (absInftyEqGtCoordFn t))) = 0) (s) :
    inner_ u (a.unit2 g (X.fn203 s)) = 0 := by
  have pair : ∀ s t, s ≠ t → inner_ u (a.unit2 g (X.fn203 s)) + inner_ u (a.unit2 g (X.fn203 t)) = 0 := fun s t hst => by
    refine le_antisymm (RFiltration.Opposite.inner__inner__le ((opposite10 _ _).2 (X.opposite13 hst)) u) ?_
    rw [unit_eq_one_div, unit_eq_one_div, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, ← mul_add]
    refine mul_nonneg (NNReal.coe_nonneg _) ?_
    linarith [h s t hst, h t s hst.symm, inner__add_inner__inner_ u (X.F (g.1 (absInftyEqGtOne s))) (X.H (aux49 g (absInftyEqGtCoordFn s))),
      inner__add_inner__inner_ u (X.F (g.1 (absInftyEqGtOne t))) (X.H (aux49 g (absInftyEqGtCoordFn t)))]
  obtain ⟨t, v, h₁, h₂, h₃⟩ := ne_and_ne_and s
  linarith [pair _ _ h₁, pair _ _ h₂, pair _ _ h₃]

theorem zero_eq7 (g : GLfin p) {n : ℕ} (hn : ∀ i < n, aux49 g (coordFn p 0) (e p i) = 0) :
    ∃ N, ∀ l > N, ∀ s, ∀ i < n, aux49 (g * theoremAtSwapTheorem p 1 l) (absInftyEqGtCoordFn s) (e p i) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (GLfin.aux_coordFn_eq_coordFn g)
  refine ⟨N + n, fun l hl s i hi => ?_⟩
  have mul : ∀ j, aux49 (g * theoremAtSwapTheorem p 1 l) (coordFn p j) = aux49 g (coordFn p (Equiv.swap 1 l j)) := fun j => by
    rw [← aux_theoremAt_eq_coordFn _ (swap_eq 1 l)]
    rfl
  have h₀ : aux49 (g * theoremAtSwapTheorem p 1 l) (coordFn p 0) (e p i) = 0 := by
    rw [mul, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega), hn i hi]
  have h₁ : aux49 (g * theoremAtSwapTheorem p 1 l) (coordFn p 1) (e p i) = 0 := by
    rw [mul, Equiv.swap_apply_left, hN l (by omega), coordFn_eq_one_zero, ite_eq_right (by omega)]
  rcases s with _ | s
  · exact h₀
  · change s • aux49 (g * theoremAtSwapTheorem p 1 l) (coordFn p 0) (e p i) - aux49 (g * theoremAtSwapTheorem p 1 l) (coordFn p 1) (e p i) = 0
    rw [h₀, h₁, _root_.smul_zero, sub_zero]

section Descent
variable (i : HomTov747052DimOf a b)
theorem injective_unit : Function.Injective i.unit2 := (isometry5 _ _).injective
theorem unit_mem_range_unit {z : N.F} (h : z ∈ Set.range i.unit2) (g : GLfin p) : b.unit2 g z ∈ Set.range i.unit2 := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨_, i.unit_eq_unit16 g x⟩
theorem isClosed_range_unit : IsClosed (Set.range i.unit2) := (isometry5 _ _).isClosedEmbedding.isClosed_range
theorem smul_mem_unit (c : ℝ≥0) : ∀ z ∈ Set.range i.unit2, c • z ∈ Set.range i.unit2 := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, smul_eq_smul42 _ _ c x⟩
theorem mem_unit5 : ∀ z ∈ Set.range i.unit2, ∀ w ∈ Set.range i.unit2, z ⊞₂ w ∈ Set.range i.unit2 := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ⟨_, eq551 _ _ x y⟩
variable {Y : VecImpCovec b} (hf : Y.f 0 ∈ Set.range i.unit2) (hh : Y.h 0 ∈ Set.range i.unit2)
include hf in
theorem mem_range_unit {v : Vec p} (fn94 : v ≠ 0) : Y.F v ∈ Set.range i.unit2 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 fn94
  obtain ⟨g, hg, -⟩ := one_zero_eq_inv (d := v) (isFinCovec_coordFn j) hj
  rw [← Y.zModNeZeroImpSmul _ v (inv_ne_zero hj), show (v j)⁻¹ • v = g.1 (e p 0) from hg.symm, ← Y.gLfinNeZeroImpUnit g _ (ne_zero12 0)]
  exact unit_mem_range_unit i hf g
include hh in
theorem mem_range_unit2 {φ : Covec p} (hφ : IsFinCovec p φ) : Y.H φ ∈ Set.range i.unit2 := by
  obtain ⟨v, fn94⟩ := DFunLike.ne_iff.1 hφ.1
  obtain ⟨g, -, hg⟩ := one_zero_eq_inv (d := v) hφ fn94
  rw [← hg, ← Y.gLfinImpUnit g _ (isFinCovec_coordFn 0)]
  exact unit_mem_range_unit i hh g
include hf hh in
theorem gLfin_eq_gt_invFun :
    GLfinNeZero a (fun v => Function.invFun i.unit2 (Y.F v)) fun φ => Function.invFun i.unit2 (Y.H φ) := by
  have F : ∀ {v}, v ≠ 0 → i.unit2 (Function.invFun i.unit2 (Y.F v)) = Y.F v := fun fn94 =>
    Function.invFun_eq (mem_range_unit i hf fn94)
  have H : ∀ {φ}, IsFinCovec p φ → i.unit2 (Function.invFun i.unit2 (Y.H φ)) = Y.H φ := fun hφ =>
    Function.invFun_eq (mem_range_unit2 i hh hφ)
  have inner__eq : ∀ x y, inner_ x y = inner_ (i.unit2 x) (i.unit2 y) := fun x y => (inner__eq_inner_15 _ _ x y).symm
  have box : ∀ x y, i.unit2 (x ⊞₂ y) = i.unit2 x ⊞₂ i.unit2 y := eq551 _ _
  have F₀ := F (ne_zero12 0)
  have F₁ := F (ne_zero12 1)
  have H₀ := H (isFinCovec_coordFn 0)
  have H₁ := H (isFinCovec_coordFn 1)
  have F₀₁ : e p 0 + e p 1 ≠ 0 := absInfty_one_zMod_onePoint (p := p) ▸ absInfty_ne_zero2 _
  have i1 : IsFinCovec p (coordFn p 0 + coordFn p 1) := by simpa [linearCombination_add_eq_linearCombination] using isFinCovec_linearCombination F₀₁
  refine ⟨fun g d hd => injective_unit i ?_, fun g φ hφ => injective_unit i ?_, fun c d hc => by rw [Y.zModNeZeroImpSmul c d hc],
    fun c φ hc => by rw [Y.zModNeZeroImpSmul2 c φ hc], ?_, ?_, ?_, ?_, ?_, injective_unit i ?_, injective_unit i ?_⟩
  · rw [i.unit_eq_unit16, F hd, F (g.1.map_ne_zero_iff.2 hd), Y.gLfinNeZeroImpUnit g d hd]
  · rw [i.unit_eq_unit16, H hφ, H (hφ.aux49 g), Y.gLfinImpUnit g φ hφ]
  · exact (average_eq_average4 _ (i.dimOf Unit) _).symm.trans (F₀.symm ▸ Y.mean :)
  · exact (opposite10 _ (i.dimOf Unit)).1 (F₀.symm ▸ H₀.symm ▸ Y.opposite2 :)
  · rw [inner__eq, F₀, F₁, Y.inner_ZeroOneEqZero]
  · rw [inner__eq, F₀, H₁, Y.inner_ZeroCoordFnOneEq]
  · rw [inner__eq, H₀, H₁, Y.inner_CoordFnZeroCoordFnOne]
  · rw [box, box, F F₀₁, F₀, F₁, Y.zeroAddOneEqZero]
  · rw [box, box, H i1, H₀, H₁, Y.coordFnZeroAddCoordFnOne]
end Descent
theorem eqv9 (i : HomTov747052DimOf a b) {Y : VecImpCovec b} (h : ∀ s, Y.fn203 s ∈ Set.range i.unit2) :
    ∃ Z : VecImpCovec a, (Z.fn266 i).Eqv Y := by
  obtain ⟨hf, hh⟩ := zero_mem_and_zero Y (isClosed_range_unit i) (smul_mem_unit i) (mem_unit5 i) 0
    fun l _ s => unit_mem_range_unit i (h s) _
  exact ⟨(gLfin_eq_gt_invFun i hf hh).fn279, Function.invFun_eq hf, Function.invFun_eq hh⟩

end CoreLib.ModP.NSEqv
