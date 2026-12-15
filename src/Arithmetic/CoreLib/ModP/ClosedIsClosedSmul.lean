module

public import Arithmetic.CoreLib.ModP.InnerIndicFieldEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N M' N' : FinSystem.{0} K}

variable (p) in
structure ClosedIsClosedSmul (𝒦 : Set (M.F × N.F)) : Prop where
  closed : IsClosed 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦
  fib : ∀ (z : OnePoint (ZMod p) → M.F) (z' : OnePoint (ZMod p) → N.F) s, (∀ v, (z v, z' v) ∈ 𝒦) →
    (field19 z (ptEmb p s), field19 z' (ptEmb p s)) ∈ 𝒦

theorem field_eq_gt_eq_field (φ : M.toLatticeSystem.Hom N.toLatticeSystem) (h : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A)
    (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) :
    field19 (fun v => FinSystem.fn101 φ h (z v)) t = FinSystem.fn101 φ h (field19 z t) :=
  frobLimit_eq_gt_eq2 p _ (fun v => z (Function.invFun (ptEmb p) v)) t φ h

namespace ClosedIsClosedSmul
variable {𝒦 : Set (M.F × N.F)} (c3 : ClosedIsClosedSmul p 𝒦)
include c3
theorem pullback (φ : M'.toLatticeSystem.Hom M.toLatticeSystem) (h : ∀ A : M'.Sub Unit, FinSystem.dimOf (M := M) (φ.app Unit A) = FinSystem.dimOf A)
    (ψ : N'.toLatticeSystem.Hom N.toLatticeSystem) (k : ∀ A : N'.Sub Unit, FinSystem.dimOf (M := N) (ψ.app Unit A) = FinSystem.dimOf A) :
    ClosedIsClosedSmul p {x : M'.F × N'.F | (FinSystem.fn101 φ h x.1, FinSystem.fn101 ψ k x.2) ∈ 𝒦} where
  closed := c3.closed.preimage ((isometry5 φ h).continuous.prodMap (isometry5 ψ k).continuous)
  smul c x hx := by simpa only [Set.mem_ofPred_eq, smul_eq_smul42] using c3.smul c _ hx
  box x hx y hy := by simpa only [Set.mem_ofPred_eq, eq551] using c3.box _ hx _ hy
  fib z z' s hz := by simpa only [Set.mem_ofPred_eq, field_eq_gt_eq_field] using c3.fib _ _ s hz

theorem absZero_mem {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) (n : ℕ) :
    (absZeroEq7 x n, absZeroEq7 y n) ∈ 𝒦 := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
    rw [absZeroEq7, absZeroEq7, geodPt_eq_one_sub_toNNReal_smul_toNNReal _ _ ht, geodPt_eq_one_sub_toNNReal_smul_toNNReal _ _ ht]
    exact c3.box (_, _) (c3.smul _ (absZeroEq7 x n, absZeroEq7 y n) ih) (_, _) (c3.smul _ (x _, y _) (h (n + 1)))

theorem mem51 {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) {u : M.F} {v : N.F}
    (hx : Tendsto (absZeroEq7 x) atTop (𝓝 ((1 / 2 : ℝ≥0) • u)))
    (hy : Tendsto (absZeroEq7 y) atTop (𝓝 ((1 / 2 : ℝ≥0) • v))) : (u, v) ∈ 𝒦 := by
  have fn230 := c3.closed.mem_of_tendsto (hx.prodMk_nhds hy) (Eventually.of_forall (c3.absZero_mem h))
  simpa [← mul_smul] using c3.smul 2 _ fn230

variable {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N}
theorem actOn (g g' : GLfin p) : ClosedIsClosedSmul p {x : M.F × N.F | (a.unit2 g x.1, b.unit2 g' x.2) ∈ 𝒦} :=
  c3.pullback _ (a.dimOf g Unit) _ (b.dimOf g' Unit)

variable [IsAlgClosed K] (hM : M.totalOf = 1) (hN : N.totalOf = 1) {X : VecImpCovec a} {X' : VecImpCovec b}
  (B : MeasureFinIsFiniteMeasureSuppIco X) (B' : MeasureFinIsFiniteMeasureSuppIco X')
include hM hN
theorem fn206 (g : GLfin p) (hF : ∀ s, (X.F (g.1 (absInftyEqGtOne s)), X'.F (g.1 (absInftyEqGtOne s))) ∈ 𝒦)
    (hH : ∀ s, (X.H (aux49 g (absInftyEqGtCoordFn s)), X'.H (aux49 g (absInftyEqGtCoordFn s))) ∈ 𝒦) (γ s) :
    (a.unit2 g ((B.field44 γ).fn203 s), b.unit2 g ((B'.field44 γ).fn203 s)) ∈ 𝒦 := by
  have h := c3.actOn (a := a) (b := b) g g
  have fn203 : ∀ s, (X.fn203 s, X'.fn203 s) ∈ {x : M.F × N.F | (a.unit2 g x.1, b.unit2 g x.2) ∈ 𝒦} := fun s => by
    refine h.smul _ (_, _) (h.box (_, _) ?_ (_, _) ?_)
    · simpa only [Set.mem_ofPred_eq, VecImpCovec.gLfinNeZeroImpUnit _ g _ (absInfty_ne_zero2 s)] using hF s
    · simpa only [Set.mem_ofPred_eq, VecImpCovec.gLfinImpUnit _ g _ (isFinCovec_absInfty s)] using hH s
  exact B.mem59 hM hN B' _ h.closed h.smul h.box fn203
    (fun l s => h.fib _ _ s fun v => h.smul l _ (fn203 v)) γ s

theorem fn116 (g : GLfin p) (n : ℕ)
    (hF : ∀ m > n, ∀ s, (X.F ((g * theoremAtSwapTheorem p 1 m).1 (absInftyEqGtOne s)), X'.F ((g * theoremAtSwapTheorem p 1 m).1 (absInftyEqGtOne s))) ∈ 𝒦)
    (hH : ∀ m > n, ∀ s, (X.H (aux49 (g * theoremAtSwapTheorem p 1 m) (absInftyEqGtCoordFn s)), X'.H (aux49 (g * theoremAtSwapTheorem p 1 m) (absInftyEqGtCoordFn s))) ∈ 𝒦)
    (γ) : ((B.field44 γ).F (g.1 (e p 0)), (B'.field44 γ).F (g.1 (e p 0))) ∈ 𝒦 ∧
      ((B.field44 γ).H (aux49 g (coordFn p 0)), (B'.field44 γ).H (aux49 g (coordFn p 0))) ∈ 𝒦 := by
  have h := c3.actOn (a := a) (b := b) g g
  have fn203 : ∀ s l, (a.unit2 (theoremAtSwapTheorem p 1 (l + n + 1)) ((B.field44 γ).fn203 s), b.unit2 (theoremAtSwapTheorem p 1 (l + n + 1))
      ((B'.field44 γ).fn203 s)) ∈ {x : M.F × N.F | (a.unit2 g x.1, b.unit2 g x.2) ∈ 𝒦} := fun s l => by
    simpa only [Set.mem_ofPred_eq, ← SysAction.unit_mul_eq_unit] using
      c3.fn206 hM hN B B' _ (hF (l + n + 1) (by omega)) (hH (l + n + 1) (by omega)) γ s
  constructor
  · simpa only [Set.mem_ofPred_eq, VecImpCovec.gLfinNeZeroImpUnit _ g _ (ne_zero12 0)] using
      h.mem51 (fn203 _) ((B.field44 γ).tendsto_absZero_eq_gt_unit_theoremAt_one n).1 ((B'.field44 γ).tendsto_absZero_eq_gt_unit_theoremAt_one n).1
  · simpa only [Set.mem_ofPred_eq, VecImpCovec.gLfinImpUnit _ g _ (isFinCovec_coordFn 0)] using
      h.mem51 (fn203 _) ((B.field44 γ).tendsto_absZero_eq_gt_unit_theoremAt_one n).2 ((B'.field44 γ).tendsto_absZero_eq_gt_unit_theoremAt_one n).2
end ClosedIsClosedSmul

private theorem zMod_mul_theoremAt_one (g : GLfin p) {m : ℕ} (hm : 0 < m) (h : g.1 (e p m) = e p m)
    (h' : aux49 g (coordFn p m) = coordFn p m) :
    (∀ s : ZMod p, (g * theoremAtSwapTheorem p 1 m).1 (absInftyEqGtOne s) = g.1 (e p 0) + s • e p m) ∧
    (g * theoremAtSwapTheorem p 1 m).1 (absInftyEqGtOne OnePoint.infty) = e p m ∧
    (∀ s : ZMod p, aux49 (g * theoremAtSwapTheorem p 1 m) (absInftyEqGtCoordFn s) = s • aux49 g (coordFn p 0) - coordFn p m) ∧
    aux49 (g * theoremAtSwapTheorem p 1 m) (absInftyEqGtCoordFn OnePoint.infty) = aux49 g (coordFn p 0) := by
  have s0 : Equiv.swap 1 m 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have v : ∀ i, (g * theoremAtSwapTheorem p 1 m).1 (e p i) = g.1 (e p (Equiv.swap 1 m i)) := fun i => by
    rw [← theoremAt_eq_one_eq _ (swap_eq 1 m)]; rfl
  have f : ∀ i, aux49 (g * theoremAtSwapTheorem p 1 m) (coordFn p i) = aux49 g (coordFn p (Equiv.swap 1 m i)) := fun i => by
    rw [← aux_theoremAt_eq_coordFn _ (swap_eq 1 m)]; rfl
  refine ⟨fun s => ?_, ?_, fun s => ?_, ?_⟩
  · change (g * theoremAtSwapTheorem p 1 m).1 (e p 0 + s • e p 1) = _
    rw [map_add, _root_.map_smul, v, v, s0, Equiv.swap_apply_left, h]
  · change (g * theoremAtSwapTheorem p 1 m).1 (e p 1) = _
    rw [v, Equiv.swap_apply_left, h]
  · change s • aux49 (g * theoremAtSwapTheorem p 1 m) (coordFn p 0) - aux49 (g * theoremAtSwapTheorem p 1 m) (coordFn p 1) = _
    rw [f, f, s0, Equiv.swap_apply_left, h']
  · change aux49 (g * theoremAtSwapTheorem p 1 m) (coordFn p 0) = _
    rw [f, s0]

theorem ClosedIsClosedSmul.paired {𝒦 : Set (M.F × N.F)} (c3 : ClosedIsClosedSmul p 𝒦) {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N}
    [IsAlgClosed K] (hM : M.totalOf = 1) (hN : N.totalOf = 1) {X : VecImpCovec a} {X' : VecImpCovec b}
    (B : MeasureFinIsFiniteMeasureSuppIco X) (B' : MeasureFinIsFiniteMeasureSuppIco X') {d : Vec p} {φ : Covec p} (hφ : IsFinCovec p φ) (hd : φ d = 1)
    (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦)
    (hH : ∀ᶠ m in atTop, ∀ s : ZMod p, (X.H (s • φ - coordFn p m), X'.H (s • φ - coordFn p m)) ∈ 𝒦)
    (h6 : (X.H φ, X'.H φ) ∈ 𝒦) (γ) :
    ((B.field44 γ).F d, (B'.field44 γ).F d) ∈ 𝒦 ∧ ((B.field44 γ).H φ, (B'.field44 γ).H φ) ∈ 𝒦 := by
  obtain ⟨g, hg⟩ := GLfin.eq339 (n := 1) (fun _ => d) (fun _ => φ) (fun _ => hφ) fun i j => by
    rw [hd, Subsingleton.elim i j, ite_eq_left rfl]
  obtain ⟨rfl, rfl⟩ : g.1 (e p 0) = d ∧ aux49 g (coordFn p 0) = φ := hg 0
  have field35 : ∀ᶠ m in atTop, g.1 (e p m) = e p m := g.2
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((field35.and (GLfin.aux_coordFn_eq_coordFn g)).and (hF.and hH))
  refine c3.fn116 hM hN B B' g n (fun m hm s => ?_) (fun m hm s => ?_) γ
  all_goals
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := hn m hm.le
    obtain ⟨p₁, p₂, p₃, p₄⟩ := zMod_mul_theoremAt_one g (Nat.zero_lt_of_lt hm) h₁ h₂
  · induction s using OnePoint.rec with
    | infty => rwa [p₂]
    | coe s => rw [p₁]; exact h₄ s
  · induction s using OnePoint.rec with
    | infty => rwa [p₄]
    | coe s => rw [p₃]; exact h₅ s

theorem IsFinCovec.aux463 {φ : Covec p} (h : IsFinCovec p φ) : ∃ l, φ (e p l) ≠ 0 := by
  by_contra! h0
  exact h.1 (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (h0 l))

private theorem isFinCovec_smul_sub_coordFn {i : ℕ} {φ : Covec p} (hφ : IsFinCovec p φ) (hi : ∀ l < i, φ (e p l) = 0) :
    ∀ᶠ m in atTop, ∀ s : ZMod p, IsFinCovec p (s • φ - coordFn p m) ∧ ∀ l < i, (s • φ - coordFn p m) (e p l) = 0 := by
  filter_upwards [hφ.2, eventually_ge_atTop i] with m hm h6 s
  refine ⟨⟨fun h => ?_, ?_⟩, fun l hl => ?_⟩
  · simpa [hm] using LinearMap.congr_fun h (e p m)
  · filter_upwards [hφ.2, eventually_gt_atTop m] with n hn hmn
    simp [hn, hmn.ne]
  · simp [hi l hl, (hl.trans_le h6).ne']

private theorem smul_coordFn_eq_zero {i l : ℕ} (h : i ≤ l) (c : ZMod p) : ∀ k < i, (c • coordFn p l) (e p k) = 0 :=
  fun k hk => by simp [(hk.trans_le h).ne']

private theorem eq_one_zero2 (l m : ℕ) : e p l m = if m = l then 1 else 0 := coordFn_eq_one_zero m l

private theorem add_smul_ne_zero {i m : ℕ} (h : i < m) (s : ZMod p) :
    e p i + s • e p m ≠ 0 ∧ ∀ l ∈ (e p i + s • e p m).support, i ≤ l := by
  refine ⟨fun h0 => ?_, fun l hl => ?_⟩
  · simpa [eq_one_zero2, h.ne] using DFunLike.congr_fun h0 i
  · by_contra hlt
    have hlt := not_le.1 hlt
    simp [eq_one_zero2, hlt.ne, (hlt.trans h).ne] at hl

private theorem le106 {i m : ℕ} (h : i ≤ m) : ∀ l ∈ (e p m).support, i ≤ l := fun l hl => by
  have : l = m := by simpa [eq_one_zero2] using hl
  omega

private theorem linearIndependent_zMod {i : ℕ} {d : Vec p} (h₀ : d ≠ 0) (hi : d.support ⊆ Finset.range i) :
    LinearIndependent (ZMod p) ![d, e p i] := by
  have hd : d i = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have ht : t = 0 := by simpa [eq_one_zero2, hd] using DFunLike.congr_fun h i
  exact ⟨by simpa [ht, h₀] using h, ht⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem VecImpCovec.add_eq2 {a : SysAction (GLfin p) M} (X : VecImpCovec a) {d d' : Vec p}
    (h : LinearIndependent (ZMod p) ![d, d']) : X.F (d + d') ⊞₂ X.F d' = X.F d ⊞₂ X.F d' :=
  (X.eq195 h <| Submodule.span_eq_span
    (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, -1, by simp⟩) (Submodule.mem_span_pair.2 ⟨0, 1, by simp⟩))
    (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, 1, by simp⟩) (Submodule.mem_span_pair.2 ⟨0, 1, by simp⟩))).symm

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem eq_add6 {a : SysAction (GLfin p) M} (X : VecImpCovec a) {i : ℕ} {d : Vec p} (h₀ : d ≠ 0)
    (hi : d.support ⊆ Finset.range i) : X.F d = X.F (d + e p i) ⊞₂ X.f i ⊞₂ X.h i := by
  have hd : coordFn p i d = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  have h6 : coordFn p i (e p i) ≠ 0 := by simp
  have opposite2 := X.aux482 (isFinCovec_coordFn i) h6
  rw [X.add_eq2 (linearIndependent_zMod h₀ hi)]
  exact (Struct39.aux340 opposite2 ((opposite2.eq_pred_iff _).1 (X.zeroAnd13.pred44 (isFinCovec_coordFn i) h6 h₀ (.inl hd)))).symm

namespace ClosedIsClosedSmul
variable {𝒦 : Set (M.F × N.F)} (c3 : ClosedIsClosedSmul p 𝒦) {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N}
  [IsAlgClosed K] (hM : M.totalOf = 1) (hN : N.totalOf = 1) {X : VecImpCovec a} {X' : VecImpCovec b}
  (B : MeasureFinIsFiniteMeasureSuppIco X) (B' : MeasureFinIsFiniteMeasureSuppIco X') {i : ℕ}
  (hH : ∀ φ, IsFinCovec p φ → (∀ l < i, φ (e p l) = 0) → (X.H φ, X'.H φ) ∈ 𝒦)
include c3 hM hN hH

theorem field_mem_and_field {d : Vec p} {φ : Covec p} (hφ : IsFinCovec p φ) (hi : ∀ l < i, φ (e p l) = 0) (hd : φ d = 1)
    (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦) (γ) :
    ((B.field44 γ).F d, (B'.field44 γ).F d) ∈ 𝒦 ∧ ((B.field44 γ).H φ, (B'.field44 γ).H φ) ∈ 𝒦 :=
  c3.paired hM hN B B' hφ hd hF ((isFinCovec_smul_sub_coordFn hφ hi).mono fun _ h s => hH _ (h s).1 (h s).2) (hH φ hφ hi) γ

theorem fn215 {d₀ : Vec p} (h₀ : d₀ ≠ 0) (hi : d₀.support ⊆ Finset.range i)
    (hF : ∀ (c : ZMod p) (d : Vec p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → (X.F (c • d₀ + d), X'.F (c • d₀ + d)) ∈ 𝒦)
    (γ) : ((B.field44 γ).F d₀, (B'.field44 γ).F d₀) ∈ 𝒦 := by
  have hd : coordFn p i d₀ = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  have main : ∀ c : ZMod p, ((B.field44 γ).F (c • d₀ + e p i), (B'.field44 γ).F (c • d₀ + e p i)) ∈ 𝒦 ∧
      ((B.field44 γ).h i, (B'.field44 γ).h i) ∈ 𝒦 := fun c => by
    refine c3.field_mem_and_field hM hN B B' hH (isFinCovec_coordFn i) (by simpa using smul_coordFn_eq_zero (p := p) (le_refl i) 1)
      (by simp [hd]) ?_ γ
    filter_upwards [eventually_gt_atTop i] with m hm
    refine ⟨by simpa using hF 0 _ (ne_zero12 m) (le106 hm.le), fun s => ?_⟩
    rw [add_assoc]
    exact hF c _ (add_smul_ne_zero hm s).1 (add_smul_ne_zero hm s).2
  have m₀ := main 0
  have m₁ := main 1
  simp only [_root_.zero_smul, zero_add, one_smul] at m₀ m₁
  rw [eq_add6 (B.field44 γ) h₀ hi, eq_add6 (B'.field44 γ) h₀ hi]
  exact c3.box (_, _) (c3.box (_, _) m₁.1 (_, _) m₀.1) (_, _) m₀.2

theorem all (hF : ∀ d : Vec p, ¬ d.support ⊆ Finset.range i → (X.F d, X'.F d) ∈ 𝒦) (γ) :
    (∀ d, d ≠ 0 → ((B.field44 γ).F d, (B'.field44 γ).F d) ∈ 𝒦) ∧
      ∀ φ, IsFinCovec p φ → (∀ l < i, φ (e p l) = 0) → ((B.field44 γ).H φ, (B'.field44 γ).H φ) ∈ 𝒦 := by
  have out : ∀ (d : Vec p) (l : ℕ), i ≤ l → d l ≠ 0 → (X.F d, X'.F d) ∈ 𝒦 := fun d l hl h => hF d fun hs => by
    have := Finset.mem_range.1 (hs (Finsupp.mem_support_iff.2 h))
    omega
  have field35 : ∀ (d : Vec p) (l : ℕ), i ≤ l → d l ≠ 0 → ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦 := fun d l hl h => by
    filter_upwards [eventually_gt_atTop l] with m hm
    exact ⟨out _ m (by omega) (by simp [eq_one_zero2]), fun s => out _ l hl (by simpa [eq_one_zero2, hm.ne] using h)⟩
  refine ⟨fun d hd => ?_, fun φ hφ hi => ?_⟩
  · by_cases hi : d.support ⊆ Finset.range i
    · refine c3.fn215 hM hN B B' hH hd hi (fun c v fn94 hv' => ?_) γ
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 fn94
      have hdl : d l = 0 := by
        by_contra h
        exact (Finset.mem_range.1 (hi (Finsupp.mem_support_iff.2 h))).not_ge (hv' l hl)
      exact out _ l (hv' l hl) (by simpa [hdl] using hl)
    · obtain ⟨l, hl, x2⟩ := Finset.not_subset.1 hi
      have hl := Finsupp.mem_support_iff.1 hl
      have x2 : i ≤ l := by simpa using x2
      exact (c3.field_mem_and_field hM hN B B' hH ((isFinCovec_coordFn l).smul (inv_ne_zero hl)) (smul_coordFn_eq_zero x2 _)
        (inv_mul_cancel₀ hl) (field35 d l x2 hl) γ).1
  · obtain ⟨l, hl⟩ := hφ.aux463
    have x2 : i ≤ l := not_lt.1 fun h => hl (hi l h)
    exact (c3.field_mem_and_field hM hN B B' hH hφ hi (d := (φ (e p l))⁻¹ • e p l) (by simp [hl])
      (field35 _ l x2 (by simp [eq_one_zero2, hl])) γ).2
end ClosedIsClosedSmul

end CoreLib.ModP
