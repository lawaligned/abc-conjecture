module

public import Arithmetic.CoreLib.ProjLine.TheoremSubUnit
public import Arithmetic.CoreLib.LatticeSystem.ClsEqEqEq
public import Arithmetic.CoreLib.RFiltration.IffConstSubRFiltration

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ProjLine
open MetricCone
variable {K : Type} [Field K] {I : Type} {𝒰 : Ultrafilter I} {M : I → FinSystem.{0} K} {M' : FinSystem.{0} K}
  {U : FinSystem.Struct29 𝒰 M M'} {C : ℝ}

theorem iff_step_eq_iInf {x : ∀ i, (M i).F} {y : M'.F} :
    Eq12 U x y ↔ ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.eqEq6 fun i => (x i).step b := by
  refine ⟨fun h => h (fun b => LatticeSystem.iInfEqGt fun i => (x i).step b) fun _ _ => LatticeSystem.mem_iInf_one_iff2, fun h A hA a => ?_⟩
  obtain rfl : A = fun b => LatticeSystem.iInfEqGt (M := fun i => (M i).toLatticeSystem) fun i => (x i).step b :=
    funext fun b => LatticeSystem.Sub.ext fun w => (hA b w).trans LatticeSystem.mem_iInf_one_iff2.symm
  exact h a

theorem Eq12.eq301 {x : ∀ i, (M i).F} {y y' : M'.F} (h : Eq12 U x y) (h' : Eq12 U x y') : y = y' :=
  RFiltration.ext (funext fun a => (iff_step_eq_iInf.1 h a).trans (iff_step_eq_iInf.1 h' a).symm)

theorem gtZero5 {x : ∀ i, (M i).F} {R : ℝ≥0} (h : ∀ i, (x i).Eq5 R) : GtZeroExistsZero 𝒰 x :=
  fun _ hε => ⟨R, .of_forall fun i => by rw [(h i).aux_eq4, dist_self]; exact hε.le⟩

theorem dist_aux_le {J : Type} (s : Finset J) {x : J → ∀ i, (M i).F} (h : ∀ j ∈ s, GtZeroExistsZero 𝒰 (x j)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ j ∈ s, dist (x j i) ((x j i).aux11 A) ≤ ε := by
  choose! A hA using fun j hj => h j hj (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun j hj => (hA j hj).mono fun i hi => ?_⟩
  linarith [RFiltration.dist_aux_le_mul_dist_aux (x j i) (Finset.le_sup (f := A) hj)]

theorem GtZeroExistsZero.paired {x y : ∀ i, (M i).F} (hx : GtZeroExistsZero 𝒰 x) (hy : GtZeroExistsZero 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).aux11 A) ≤ ε ∧ dist (y i) ((y i).aux11 A) ≤ ε := by
  obtain ⟨A, hA⟩ := dist_aux_le Finset.univ (x := fun b : Bool => if b then x else y)
    (fun b _ => by cases b; exacts [hy, hx]) hε
  exact ⟨A, hA.mono fun i hi => ⟨hi true (Finset.mem_univ _), hi false (Finset.mem_univ _)⟩⟩

theorem GtZeroExistsZero.nrm_le2 (hC : ∀ i, (M i).totalOf ≤ C) {x : ∀ i, (M i).F} (hx : GtZeroExistsZero 𝒰 x) :
    ∃ B, ∀ᶠ i in (𝒰 : Filter I), nrm (x i) ≤ B := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨1 + A * √C, hA.mono fun i hi => (dist_triangle _ ((x i).aux11 A) _).trans (add_le_add hi ?_)⟩
  exact ((RFiltration.aux323 (x i) A).nrm_le_mul_sqrt_totalOf A.2).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC i)) A.2)

theorem GtZeroExistsZero.aux422 (U : FinSystem.Struct29 𝒰 M M') (hC : ∀ i, (M i).totalOf ≤ C) {x : ∀ i, (M i).F} (hx : GtZeroExistsZero 𝒰 x) :
    ∃ y, Eq12 U x y := by
  obtain ⟨lim, h⟩ := (U.clsEqEqEq hC).and16 C hC
  exact ⟨lim x, iff_step_eq_iInf.2 (h x x (hx.paired hx)).2.2⟩

theorem Eq12.tendsto_eq_gt_inner__inner_ (hC : ∀ i, (M i).totalOf ≤ C) {x x' : ∀ i, (M i).F} (hx : GtZeroExistsZero 𝒰 x) (hx' : GtZeroExistsZero 𝒰 x')
    {y y' : M'.F} (h : Eq12 U x y) (h' : Eq12 U x' y') :
    Tendsto (fun i => inner_ (x i) (x' i)) 𝒰 (𝓝 (inner_ y y')) := by
  obtain ⟨lim, hlim⟩ := (U.clsEqEqEq hC).and16 C hC
  rw [h.eq301 (iff_step_eq_iInf.2 (hlim x x (hx.paired hx)).2.2), h'.eq301 (iff_step_eq_iInf.2 (hlim x' x' (hx'.paired hx')).2.2),
    (hlim x x' (hx.paired hx')).1]
  obtain ⟨B, hB⟩ := hx.nrm_le2 hC
  obtain ⟨B', hB'⟩ := hx'.nrm_le2 hC
  refine tendsto5 𝒰 (C := B * B') ((hB.and hB').mono fun i hi => (abs_inner__abs_le_nrm_mul_nrm _ _).trans ?_)
  exact mul_le_mul hi.1 hi.2 (zero_le_nrm _) ((zero_le_nrm _).trans hi.1)

theorem Eq12.dist_le4 (hC : ∀ i, (M i).totalOf ≤ C) {x x' : ∀ i, (M i).F} (hx : GtZeroExistsZero 𝒰 x) (hx' : GtZeroExistsZero 𝒰 x')
    {y y' : M'.F} (h : Eq12 U x y) (h' : Eq12 U x' y') {ε : ℝ}
    (hε : ∀ᶠ i in (𝒰 : Filter I), dist (x i) (x' i) ≤ ε) : dist y y' ≤ ε := by
  have lim := (((h.tendsto_eq_gt_inner__inner_ hC hx hx h).add (h'.tendsto_eq_gt_inner__inner_ hC hx' hx' h')).sub
    ((h.tendsto_eq_gt_inner__inner_ hC hx hx' h').const_mul 2)).sqrt
  simp only [inner__eq_nrm_pow2, ← dist_pow_eq_pow_add, Real.sqrt_sq dist_nonneg] at lim
  exact le_of_tendsto lim hε

theorem Eq12.smul {x : ∀ i, (M i).F} {y : M'.F} (h : Eq12 U x y) {c : ℝ≥0} (hc : c ≠ 0) :
    Eq12 U (fun i => c • x i) (c • y) := by
  have hc' : (0 : ℝ) < c := by positivity
  refine iff_step_eq_iInf.2 fun a => ?_
  simp only [RFiltration.smul_step_step hc]
  rw [iff_step_eq_iInf.1 h]
  refine le_antisymm (le_iInf₂ fun b hb => ?_) (le_iInf₂ fun b hb => ?_)
  · have hb' : b / c ∈ Set.Iio (a / c) := div_lt_div_of_pos_right hb hc'
    exact iInf₂_le_of_le (b / c) hb' le_rfl
  · have hb' : b * c ∈ Set.Iio a := (lt_div_iff₀ hc').1 hb
    refine iInf₂_le_of_le (b * c) hb' ?_
    rw [mul_div_cancel_right₀ _ hc'.ne']

theorem aux348 {x : ∀ i, (M i).F} {y : M'.F} (h : ∀ a, (U.eqEq6 fun i => (x i).step a) = y.step a) :
    Eq12 U x y := iff_step_eq_iInf.2 fun a => by simpa only [h] using y.left a

theorem Eq12.eqEq_step_eq {x : ∀ i, (M i).F} {y : M'.F} (h : Eq12 U x y) {R : ℕ} (hx : ∀ i, IntegralIn (x i) R) (a : ℝ) :
    (U.eqEq6 fun i => (x i).step a) = y.step a := by
  rw [iff_step_eq_iInf.1 h]
  refine le_antisymm (le_iInf₂ fun b hb => U.eqEq24 fun i => (x i).anti (le_of_lt hb)) ?_
  have lt : ((⌈a⌉ - 1 : ℤ) : ℝ) < a := by
    push_cast
    linarith [Int.ceil_lt_add_one a]
  obtain ⟨b, hb, hba⟩ := exists_between lt
  have e : ⌈b⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by exact_mod_cast hb, hba.le.trans (Int.le_ceil a)⟩
  refine iInf₂_le_of_le b hba (U.eqEq24 fun i => ?_)
  rw [(hx i).1 b, (hx i).1 a, e]

theorem Eq12.integralIn7 {x : ∀ i, (M i).F} {y : M'.F} (h : Eq12 U x y) {R : ℕ} (hx : ∀ i, IntegralIn (x i) R) :
    IntegralIn y R := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [← h.eqEq_step_eq hx, ← h.eqEq_step_eq hx]
    exact congrArg U.eqEq6 (funext fun i => (hx i).1 a)
  · rw [← h.eqEq_step_eq hx, ← U.top_eq_top]
    exact congrArg U.eqEq6 (funext fun i => (hx i).2.1)
  · rw [← h.eqEq_step_eq hx, ← U.eq_bot_eq_bot]
    exact congrArg U.eqEq6 (funext fun i => (hx i).2.2)

section CMFieldProperties
variable {k : ℕ} {D : ∀ i, Data2 (M i) k} {D' : Data2 M' k} (hg : ∀ i, (D i).g = D'.g) (hR : ∀ i, (D i).R = D'.R)
  (hz : ∀ v a, (U.eqEq6 fun i => ((D i).z v).step a) = (D'.z v).step a)

theorem eqEq_eq_gt_boxProd {J : Type} [Fintype J] (A : J → ∀ i, (M i).Sub Unit) :
    (U.eqEq6 fun i => boxProd fun j => A j i) = boxProd fun j => U.eqEq6 (A j) := by
  simp only [boxProd, U.eqEq_eq_gt_iInf]
  exact iInf_congr fun j => U.field62 _ (A j)

include hg hR hz
theorem eqEq_eq_gt_eq2 (e : ℕ) : (U.eqEq6 fun i => (D i).fn138 e) = D'.fn138 e := by
  simp only [Data2.fn138, hg, hR, U.eqEq_eq_gt_iInf, U.eqGt25, eqEq_eq_gt_boxProd, hz]
theorem eqEq_eq_gt_addOne (e e' : ℕ) : (U.eqEq6 fun i => (D i).addOne e e') = D'.addOne e e' := by
  simp only [Data2.addOne, U.eqEq_eq_gt_iSup, U.eqGt25, eqEq_eq_gt_eq2 hg hR hz]
theorem eqEq_eq_gt_add (e e' : ℕ) : (U.eqEq6 fun i => (D i).add3 e e') = D'.add3 e e' := by
  have key : ∀ i, (D i).add3 e e' = ((D i).addOne (min e (2 * D'.eq_add + 1)) (e' + 2 * D'.eq_add)).pullback
      (mulMatrix D'.mul11 e' (e' + 2 * D'.eq_add)) := fun i => by
    have h₁ : (D i).eq_add = D'.eq_add := by rw [Data2.eq_add, hR, Data2.eq_add]
    have h₂ : (D i).mul11 = D'.mul11 := by rw [Data2.mul11, hg, hR, Data2.mul11]
    rw [Data2.add3, h₂, h₁]
  simp only [key, U.field62, eqEq_eq_gt_addOne hg hR hz]
  rfl
theorem eqEq_eq_gt_step [Infinite K] {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    (U.eqEq6 fun i => ((D i).eqGtTheoremPred.eq20 p).step a) = (D'.eqGtTheoremPred.eq20 p).step a := by
  have idx : ∀ i, (D i).fn248 a = D'.fn248 a := fun i => by rw [Data2.fn248, Data2.eq_add, hR, Data2.fn248, Data2.eq_add]
  simp only [Data2.step_eq_theoremPred, idx, Data2.theoremPred_eq_add_map _ _ hp, U.eqGt25, eqEq_eq_gt_add hg hR hz]
end CMFieldProperties

end CoreLib.ProjLine
