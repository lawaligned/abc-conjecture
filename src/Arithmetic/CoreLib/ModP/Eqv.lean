module

public import Arithmetic.CoreLib.ModP.SubInnerOne

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSEq20
open MetricCone Convexity VecImpCovec
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} K} {a : SysAction (GLfin p) M}
variable {A B C W X Y Z : VecImpCovec a}

theorem eq535 (A B : VecImpCovec a) : eq63 A B = eq63 B A := inner__eq_inner_ _ _
theorem eq519 (A : VecImpCovec a) : eq63 A A = nrm (A.f 0) ^ 2 := inner__eq_nrm_pow2 _
theorem zero_le59 (A : VecImpCovec a) : 0 ≤ eq63 A A := by rw [eq519]; positivity
theorem smul_eq_mul10 (c : ℝ≥0) (A B : VecImpCovec a) : eq63 (c • A) B = c * eq63 A B := inner__smul_eq_mul_inner_ c _ _
theorem smul_eq_mul8 (c : ℝ≥0) (A B : VecImpCovec a) : eq63 A (c • B) = c * eq63 A B := inner__smul_eq_mul_inner_2 c _ _
theorem eq377 {A' B' : VecImpCovec a} (h : Eqv A A') (h' : Eqv B B') : eq63 A B = eq63 A' B' := by
  rw [eq63, h.1, h'.1]
theorem eqv10 (A : VecImpCovec a) : Eqv A A := ⟨rfl, rfl⟩
theorem eqv4 (h : Eqv A B) : Eqv B A := ⟨h.1.symm, h.2.symm⟩
theorem eqv3 (h : Eqv A B) (h' : Eqv B C) : Eqv A C := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem eqv_smul (h : Eqv A B) (c : ℝ≥0) : Eqv (c • A) (c • B) := ⟨congrArg (c • ·) h.1, congrArg (c • ·) h.2⟩
theorem eqv7 {Z' : VecImpCovec a} (h : Eq4 X Y Z) (h' : Eq4 X Y Z') : Eqv Z Z' :=
  ⟨h.2.1.trans h'.2.1.symm, h.2.2.trans h'.2.2.symm⟩
theorem zeroAnd_smul (h : ZeroAndZero A B) (c : ℝ≥0) : ZeroAndZero (c • A) B := by
  simpa only [VecImpCovec.one_ge_zero_smul] using h.smul c 1
theorem zeroAnd_smul2 (h : ZeroAndZero A B) (c : ℝ≥0) : ZeroAndZero A (c • B) := (zeroAnd_smul h.symm c).symm
theorem eq_add13 (h : Eq4 X Y Z) (hX : ZeroAndZero X W) (hY : ZeroAndZero Y W) : eq63 W Z = eq63 W X + eq63 W Y := by
  rw [eq535 W, eq535 W, eq535 W, h.eq63 hX hY]
theorem zeroAnd7 (h : Eq4 X Y Z) : ZeroAndZero Z X := h.zeroAnd11 (zeroAnd13 X) h.1.symm
theorem zeroAnd9 (h : Eq4 X Y Z) : ZeroAndZero Z Y := h.zeroAnd11 h.1 (zeroAnd13 Y)

theorem dist_zero_pow_eq (A B : VecImpCovec a) : dist (A.f 0) (B.f 0) ^ 2 = eq63 A A + eq63 B B - 2 * eq63 A B := by
  rw [dist_pow_eq_pow_add, eq519, eq519]
theorem dist_zero_eq_dist_zero (h : ZeroAndZero A B) : dist (A.h 0) (B.h 0) = dist (A.f 0) (B.f 0) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_pow_eq_pow_add, dist_pow_eq_pow_add, A.nrm_eq_nrm6 (isFinCovec_coordFn 0),
    B.nrm_eq_nrm6 (isFinCovec_coordFn 0), h.inner__eq4 (isFinCovec_coordFn 0)]
theorem eqv5 (h : ZeroAndZero A B) (h0 : eq63 A A + eq63 B B - 2 * eq63 A B ≤ 0) : Eqv A B := by
  have hf : dist (A.f 0) (B.f 0) = 0 := by
    rw [← dist_zero_pow_eq] at h0
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h0 (sq_nonneg _))
  exact ⟨dist_eq_zero.1 hf, dist_eq_zero.1 ((dist_zero_eq_dist_zero h).trans hf)⟩
theorem aux378 {X' Y' Z' : VecImpCovec a} (h : Eq4 X Y Z) (hX : Eqv X X') (hY : Eqv Y Y') (eqGt5 : Eqv Z Z') :
    Eq4 X' Y' Z' :=
  ⟨h.1.congr hX hY, by rw [← hX.1, ← hY.1, ← eqGt5.1, h.2.1], by rw [← hX.2, ← hY.2, ← eqGt5.2, h.2.2]⟩
theorem aux472 (hAB : ZeroAndZero A B) (hAC : ZeroAndZero A C) (hBC : ZeroAndZero B C) (h₁ : eq63 C A = eq63 A A + eq63 B A)
    (h₂ : eq63 C B = eq63 A B + eq63 B B) (h₃ : eq63 C C = eq63 A C + eq63 B C) : Eq4 A B C := by
  have hs := box3 hAB
  refine aux378 hs (eqv10 _) (eqv10 _) (eqv5 (hs.zeroAnd11 hAC hBC) ?_)
  rw [hs.eq63 hAC hBC, hs.eq63 (zeroAnd7 hs).symm (zeroAnd9 hs).symm,
    eq_add13 hs (zeroAnd13 A) hAB.symm, eq_add13 hs hAB (zeroAnd13 B)]
  linarith [eq535 A C, eq535 B C]
theorem zero_ge_zero_smul2 (h : ZeroAndZero A B) : Eq4 A ((0 : ℝ≥0) • B) A :=
  ⟨zeroAnd_smul2 h 0, by simp, by simp⟩
theorem eqv_zero_ge_zero (h : ZeroAndZero A B) (h0 : eq63 A A ≤ 0) : Eqv A ((0 : ℝ≥0) • B) :=
  eqv5 (zeroAnd_smul2 h 0) (by simpa [smul_eq_mul10, smul_eq_mul8] using h0)
theorem aux466 {P D D' V R R' : VecImpCovec a} (h : Eq4 P D R) (h' : Eq4 P D' R') (hV : Eq4 R V R') :
    Eq4 D V D' := by
  have h6 := (zeroAnd7 hV).symm
  have hP : ∀ {W}, ZeroAndZero P W → ZeroAndZero R W → ZeroAndZero R' W → ZeroAndZero D W ∧ ZeroAndZero V W ∧ ZeroAndZero D' W ∧
      eq63 D' W = eq63 D W + eq63 V W := fun {W} h₁ h₂ h₃ => by
    have hD := h.zeroAnd14 h₁ h₂
    have hV' := hV.zeroAnd14 h₂ h₃
    have hD' := h'.zeroAnd14 h₁ h₃
    refine ⟨hD, hV', hD', ?_⟩
    linarith [h.eq63 h₁ hD, hV.eq63 h₂ hV', h'.eq63 h₁ hD']
  have a₁ := hP (zeroAnd13 P) (zeroAnd7 h) (zeroAnd7 h')
  have a₂ := hP (zeroAnd7 h).symm (zeroAnd13 R) h6.symm
  have a₃ := hP (zeroAnd7 h').symm h6 (zeroAnd13 R')
  have b₁ := hP a₁.1.symm a₂.1.symm a₃.1.symm
  have b₂ := hP a₁.2.1.symm a₂.2.1.symm a₃.2.1.symm
  have b₃ := hP a₁.2.2.1.symm a₂.2.2.1.symm a₃.2.2.1.symm
  exact aux472 b₂.1 b₃.1 b₃.2.1 b₁.2.2.2 b₂.2.2.2 b₃.2.2.2

private theorem tendsto_eq_gt_inner__inner_ {E : Type*} [MetricSpace E] [MetricCone E] {x y : ℕ → E} {x' y' : E}
    (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => inner_ (x n) (y n)) atTop (𝓝 (inner_ x' y')) := by
  simpa only [Function.comp_def] using (continuous_eq_gt_inner__one.tendsto (x', y')).comp (hx.prodMk_nhds hy)
private theorem tendsto_eq_gt_atTop6 {E : Type*} [MetricSpace E] [MetricCone E] [Convexity E] {x y : ℕ → E} {x' y' : E}
    (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) := by
  simpa only [Function.comp_def] using (continuous_eq_gt_one.tendsto (x', y')).comp (hx.prodMk_nhds hy)
def ZeroEq (A : ℕ → VecImpCovec a) (B : VecImpCovec a) : Prop :=
  Tendsto (fun n => (A n).f 0) atTop (𝓝 (B.f 0)) ∧ Tendsto (fun n => (A n).h 0) atTop (𝓝 (B.h 0))
theorem eq_gt9 (B : VecImpCovec a) : ZeroEq (fun _ => B) B := ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem ZeroEq.eq63 {A : ℕ → VecImpCovec a} (h : ZeroEq A B) (W : VecImpCovec a) :
    Tendsto (fun n => eq63 (A n) W) atTop (𝓝 (eq63 B W)) :=
  tendsto_eq_gt_inner__inner_ h.1 tendsto_const_nhds
theorem ZeroEq.eq519 {A : ℕ → VecImpCovec a} (h : ZeroEq A B) :
    Tendsto (fun n => VecImpCovec.eq63 (A n) (A n)) atTop (𝓝 (VecImpCovec.eq63 B B)) :=
  tendsto_eq_gt_inner__inner_ h.1 h.1
theorem ZeroEq.shift {A : ℕ → VecImpCovec a} (h : ZeroEq A B) (k : ℕ) : ZeroEq (fun n => A (n + k)) B :=
  ⟨h.1.comp (tendsto_add_atTop_nat k), h.2.comp (tendsto_add_atTop_nat k)⟩
theorem eq_gt_smul2 {c : ℕ → ℝ≥0} {c' : ℝ≥0} {A : ℕ → VecImpCovec a} (hc : Tendsto c atTop (𝓝 c')) (h : ZeroEq A B) :
    ZeroEq (fun n => c n • A n) (c' • B) :=
  ⟨(MetricCone.continuous_ge_zero_eq_gt_one_smul.tendsto (c', B.f 0)).comp (hc.prodMk_nhds h.1),
    (MetricCone.continuous_ge_zero_eq_gt_one_smul.tendsto (c', B.h 0)).comp (hc.prodMk_nhds h.2)⟩
theorem zeroEq3 {X Y Z : ℕ → VecImpCovec a} {X' Y' Z' : VecImpCovec a} (h : ∀ n, Eq4 (X n) (Y n) (Z n))
    (h' : Eq4 X' Y' Z') (hX : ZeroEq X X') (hY : ZeroEq Y Y') : ZeroEq Z Z' := by
  constructor
  · simp only [(h _).2.1, h'.2.1]
    exact tendsto_eq_gt_atTop6 hX.1 hY.1
  · simp only [(h _).2.2, h'.2.2]
    exact tendsto_eq_gt_atTop6 hX.2 hY.2
theorem aux175 {X Y : ℕ → VecImpCovec a} {X' Y' : VecImpCovec a} (h : ∀ᶠ n in atTop, Le (X n) (Y n))
    (h6 : ∀ m n, ZeroAndZero (X m) (X n)) (hXY : ∀ m n, ZeroAndZero (X m) (Y n)) (h8 : ∀ m n, ZeroAndZero (Y m) (Y n))
    (hX : ZeroEq X X') (hY : ZeroEq Y Y') : Le X' Y' := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 h
  exact Le.aux332 (fun n => hk (n + k) (Nat.le_add_left k n)) (fun _ _ => h6 _ _) (fun _ _ => hXY _ _)
    (fun _ _ => h8 _ _) (hX.shift k) (hY.shift k)

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem subInner_le_sub_div {R D π : VecImpCovec a} (hX : Eq4 R D X) (hA : Eq4 R C A) (z1 : ZeroAndZero X A) (hR : ZeroAndZero R π)
    (h6 : ZeroAndZero X π) (h8 : ZeroAndZero A π) : subInner_One X A π ≤ (eq63 X π - eq63 A π) / 2 + eq63 C π := by
  have hD := hX.zeroAnd14 hR h6
  have hC := hA.zeroAnd14 hR h8
  have hXR := zeroAnd7 hX
  have hXC := (hA.zeroAnd14 hXR.symm z1.symm).symm
  have h := subInner_le_subInner_add_subInner (zero_ge_zero_smul2 (zeroAnd13 X)) hA hXR hXC (zeroAnd_smul hXR 0) (zeroAnd_smul hXC 0) π
  rw [subInner_eq_div hX hD, subInner_eq_subInner _ C, subInner_eq_div (zero_ge_zero_smul2 hXC.symm).symm hC] at h
  linarith [hX.eq63 hR hD, hA.eq63 hR hC]
theorem pow_eq_sub_one (h : A.NrmStarOne) : A.S ^ 2 = (p - 1) ^ 2 * eq63 A A / 2 := by
  classical
  have h₁ := (zeroAnd13 A).inner__eq_div_sub OnePoint.infty OnePoint.infty
  rw [ite_eq_left rfl, inner__eq_nrm_pow2] at h₁
  rw [S, h, mul_pow, h₁]
  ring
theorem add_one_mul_le_mul_add [IsAlgClosed K] (hM : M.totalOf = 1) {P R : VecImpCovec a} (hP : P.NrmStarOne) (hR : R.NrmStarOne)
    (h : ZeroAndZero P R) : (p + 1) * eq63 P R ≤ p * eq63 P P + eq63 R R := by
  have h₁ := le_field2 hM P hR
  have h₂ : P.S ^ 2 ≤ field32 P R ^ 2 := pow_le_pow_left₀ (zero_le_nrm _) h₁ 2
  rw [pow_eq_sub_one hP, field_pow_eq_add h, ← eq519, ← eq519] at h₂
  linarith

end CoreLib.ModP.NSEq20
