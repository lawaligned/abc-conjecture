module

public import Arithmetic.CoreLib.NSAbsFinEq.StructRepOne
public import Arithmetic.CoreLib.RFiltration.AverageEqZero
import Arithmetic.CoreLib.RFiltration.SmulAverageEqSmul
import Arithmetic.CoreLib.NSAbsFinEq.AbsOneDivLam

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq.NSMemAbsEq
open NSAbsDivLam

structure Struct62 (A : GlobalSystem) : Type 1 where
  P : Type
  [monotone5 : MetricSpace P]
  [arg53 : Convexity P]
  [arg56 : MulAction RenamingGroup P]
  [arg30 : IsIsometricSMul RenamingGroup P]
  o : P
  renamingGroupSmulEq : ∀ g : RenamingGroup, g • o = o
  ν : A.M.F → P
  b : A.M.F → P → ℝ
attribute [instance] Struct62.monotone5 Struct62.arg53 Struct62.arg56 Struct62.arg30

structure Struct62.Struct52 {A : GlobalSystem} (T : Struct62 A) : Prop where
  smulEqSmul2 : ∀ (g : RenamingGroup) y, T.ν (g • y) = g • T.ν y
  distLeDist : ∀ y y', dist (T.ν y) (T.ν y') ≤ dist y y'
  distEq : ∀ y, dist (T.ν y) T.o = MetricCone.nrm y.average2
  memIcc : ∀ y, Convexity.MemIccZeroOneSub (T.b y)
  eqZero : ∀ y, T.b y T.o = 0
  smulEq : ∀ (t : ℝ≥0) y p, T.b (t • y) p = t * T.b y p
  smul3 : ∀ (g : RenamingGroup) y p, T.b (g • y) (g • p) = T.b y p
  sub8 : ∀ y y' p q, (T.b y p - T.b y' p) - (T.b y q - T.b y' q) ≤ dist y y' * dist p q
  inner_Le : ∀ y z, MetricCone.inner_ y.average2 z.average2 ≤ T.b y (T.ν z)
  distPowLeDistPow : ∀ y p, dist p (T.ν y) ^ 2 ≤ dist p T.o ^ 2 + MetricCone.nrm y ^ 2 - 2 * T.b y p

namespace Struct62.Struct52
variable {A : GlobalSystem} {T : Struct62 A} (h : T.Struct52)
include h

theorem zero_eq11 : T.ν 0 = T.o := dist_eq_zero.1 (by rw [h.distEq, RFiltration.zero_rFiltration_average_eq, MetricCone.nrm_zero_eq_zero])

theorem zero_eq_zero5 (p : T.P) : T.b 0 p = 0 := by simpa using h.smulEq 0 0 p

theorem aux174 (y y' : A.M.F) (p q : T.P) :
    |T.b y p - T.b y' q| ≤ dist y y' * dist p T.o + dist y' 0 * dist p q := by
  have h₁ := h.sub8 y y' p T.o
  have h₂ := h.sub8 y' y p T.o
  have h₃ := h.sub8 y' 0 p q
  have h₄ := h.sub8 y' 0 q p
  simp only [h.eqZero, h.zero_eq_zero5] at h₁ h₂ h₃ h₄
  rw [dist_comm y'] at h₂
  rw [dist_comm q] at h₄
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem abs_le_mul_dist (y : A.M.F) (p : T.P) : |T.b y p| ≤ dist y 0 * dist p T.o := by
  simpa [h.zero_eq_zero5] using h.aux174 y 0 p p
end Struct62.Struct52

variable {R : UltrafilterFilterLeAtTopImp} (S : ImpImp5 R) (T : ℕ → Struct62 S.A)

abbrev bddExistsEqGt := BddExistsFilter R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)
abbrev fn153 := BddExistsFilter R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)
abbrev ZeroEq := separationQuotientBddExistsNamespace R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)

variable {S T}
theorem fn153.abs_one_div_lam_abs_mul_dist (g : ProjectiveVarieties) (p : fn153 S T) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |1 / (S.lam i : ℝ)| * dist (g i • p.val i) (T i).o ≤ C :=
  p.bdd.imp fun _ h => h.mono fun i hi => by rwa [← (T i).renamingGroupSmulEq (g i), dist_smul]
def fn153.eqEq9 (g : ProjectiveVarieties) (p : fn153 S T) : fn153 S T := ⟨fun i => g i • p.val i, p.abs_one_div_lam_abs_mul_dist g⟩
def fn153.eqEq16 : fn153 S T := ⟨fun i => (T i).o, 0, .of_forall fun _ => by rw [dist_self, mul_zero]⟩

theorem zeroEq_eq_eqEq (g : ProjectiveVarieties) : ∃ F : ZeroEq S T → ZeroEq S T, ∀ p : fn153 S T, F (separationQuotientBddExistsNamespace.mk p) = separationQuotientBddExistsNamespace.mk (p.eqEq9 g) :=
  (separationQuotientBddExistsNamespace.eq491 (fun i p => g i • p) 1 (fun i => (isometry_smul _ (g i)).lipschitzWith) (fn153.eqEq16.abs_one_div_lam_abs_mul_dist g)).imp
    fun _ h p => h.2 p _ fun _ => rfl
def theorem4 (g : ProjectiveVarieties) : ZeroEq S T → ZeroEq S T := (zeroEq_eq_eqEq g).choose
theorem theorem_eq_eqEq (g : ProjectiveVarieties) (p : fn153 S T) : theorem4 g (separationQuotientBddExistsNamespace.mk p) = separationQuotientBddExistsNamespace.mk (p.eqEq9 g) := (zeroEq_eq_eqEq g).choose_spec p
theorem theorem_one_eq (p : ZeroEq S T) : theorem4 1 p = p := by
  obtain ⟨p, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient p
  exact (theorem_eq_eqEq 1 p).trans (separationQuotientBddExistsNamespace.eq136 (.of_forall fun i => one_smul _ (p.val i)))
theorem theorem_mul_eq_theorem (g h : ProjectiveVarieties) (p : ZeroEq S T) : theorem4 (g * h) p = theorem4 g (theorem4 h p) := by
  obtain ⟨p, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient p
  rw [theorem_eq_eqEq, theorem_eq_eqEq, theorem_eq_eqEq]
  exact separationQuotientBddExistsNamespace.eq136 (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem isometry_theorem_zeroEq_imp (g : ProjectiveVarieties) : Isometry (theorem4 g : ZeroEq S T → ZeroEq S T) := Isometry.of_dist_eq fun p q => by
  obtain ⟨p, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient p
  obtain ⟨q, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient q
  rw [theorem_eq_eqEq, theorem_eq_eqEq, separationQuotientBddExistsNamespace.dist_eq_dist3, separationQuotientBddExistsNamespace.dist_eq_dist3]
  simp only [fn153.eqEq9, dist_smul]
instance : MulAction ProjectiveVarieties (ZeroEq S T) where
  smul := theorem4
  one_smul := theorem_one_eq
  mul_smul := theorem_mul_eq_theorem
instance : IsIsometricSMul ProjectiveVarieties (ZeroEq S T) := ⟨isometry_theorem_zeroEq_imp⟩
theorem smul_eq9 (g : ProjectiveVarieties) (p : fn153 S T) : g • separationQuotientBddExistsNamespace.mk p = separationQuotientBddExistsNamespace.mk (p.eqEq9 g) := theorem_eq_eqEq g p

def eqGtDivLamPow (x : S.eqEq23) (p : ZeroEq S T) : ℝ := fn139 R.U fun i =>
  (T i).b ((separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient x).choose.val i) ((separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient p).choose.val i) / (S.lam i : ℝ) ^ 2

private theorem div_lam_pow_le {a b c : ℝ} (i : ℕ) (h : a ≤ b * c) :
    a / (S.lam i : ℝ) ^ 2 ≤ |1 / (S.lam i : ℝ)| * b * (|1 / (S.lam i : ℝ)| * c) := by
  rw [abs_one_div_lam, abs_one_div_lam, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).Struct52)
include H

theorem eq_of_exists_eqEq : ∃ F : S.eqEq23 → ZeroEq S T, LipschitzWith 1 F ∧
    (∀ y : bddExistsEqGt S, ∃ p : fn153 S T, ∀ i, p.val i = (T i).ν (y.val i)) ∧
    ∀ (y : bddExistsEqGt S) (p : fn153 S T), (∀ᶠ i in (R.U : Filter ℕ), p.val i = (T i).ν (y.val i)) →
      F (separationQuotientBddExistsNamespace.mk y) = separationQuotientBddExistsNamespace.mk p :=
  separationQuotientBddExistsNamespace.eq_of_exists_separationQuotient (fun i => (T i).ν) 1
    (H.mono fun i hi a b => by
      rw [NNReal.coe_one, one_mul]
      exact mul_le_mul_of_nonneg_left (hi.distLeDist a b) (abs_nonneg _))
    ⟨0, H.mono fun i hi => by rw [hi.zero_eq11, dist_self, mul_zero]⟩
def theoremExistsFilter : S.eqEq23 → ZeroEq S T := (eq_of_exists_eqEq H).choose
theorem abs_one_div_lam2 (y : bddExistsEqGt S) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |1 / (S.lam i : ℝ)| * dist ((T i).ν (y.val i)) (T i).o ≤ C := by
  obtain ⟨p, hp⟩ := (eq_of_exists_eqEq H).choose_spec.2.1 y
  simpa only [hp] using p.bdd
def eqGtTheoremTheoremExistsEq (y : bddExistsEqGt S) : fn153 S T := ⟨fun i => (T i).ν (y.val i), abs_one_div_lam2 H y⟩
theorem theoremExists_eq_eqGt (y : bddExistsEqGt S) : theoremExistsFilter H (separationQuotientBddExistsNamespace.mk y) = separationQuotientBddExistsNamespace.mk (eqGtTheoremTheoremExistsEq H y) :=
  (eq_of_exists_eqEq H).choose_spec.2.2 y _ (.of_forall fun _ => rfl)
theorem theoremExists_zero_eq_eqEq : theoremExistsFilter H 0 = separationQuotientBddExistsNamespace.mk fn153.eqEq16 :=
  (eq_of_exists_eqEq H).choose_spec.2.2 _ _ (H.mono fun _ hi => hi.zero_eq11.symm)

theorem tendsto_eq_gt_div14 (y : bddExistsEqGt S) (q : fn153 S T) : Tendsto (fun i => (T i).b (y.val i) (q.val i) / (S.lam i : ℝ) ^ 2)
    (R.U : Filter ℕ) (𝓝 (eqGtDivLamPow (separationQuotientBddExistsNamespace.mk y) (separationQuotientBddExistsNamespace.mk q))) := by
  set y' := (separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient (separationQuotientBddExistsNamespace.mk y)).choose
  set q' := (separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient (separationQuotientBddExistsNamespace.mk q)).choose
  have h6 : separationQuotientBddExistsNamespace.mk y' = separationQuotientBddExistsNamespace.mk y := (separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient (separationQuotientBddExistsNamespace.mk y)).choose_spec
  have eq : separationQuotientBddExistsNamespace.mk q' = separationQuotientBddExistsNamespace.mk q := (separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient (separationQuotientBddExistsNamespace.mk q)).choose_spec
  obtain ⟨C, hC⟩ := y'.bdd
  obtain ⟨D, hD⟩ := q'.bdd
  have lim : Tendsto (fun i => (T i).b (y'.val i) (q'.val i) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 (eqGtDivLamPow (separationQuotientBddExistsNamespace.mk y) (separationQuotientBddExistsNamespace.mk q))) := by
    refine tendsto5 R.U (C := C * D) ?_
    filter_upwards [H, hC, hD] with i hi h₁ h₂
    rw [abs_div, abs_sq]
    exact (div_lam_pow_le i (hi.abs_le_mul_dist _ _)).trans
      (mul_le_mul h₁ h₂ (by positivity) (le_trans (by positivity) h₁))
  have small := ((separationQuotientBddExistsNamespace.eq_iff_tendsto_eq_gt_abs_mul.1 h6).mul (separationQuotientBddExistsNamespace.tendsto_eq_gt_dist2 q' fn153.eqEq16)).add
    ((separationQuotientBddExistsNamespace.tendsto_eq_gt_nrm2 y).mul (separationQuotientBddExistsNamespace.eq_iff_tendsto_eq_gt_abs_mul.1 eq))
  rw [zero_mul, mul_zero, add_zero] at small
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) (H.mono fun i hi => ?_) small)
  rw [Real.dist_eq, ← sub_div, abs_div, abs_sq]
  refine (div_le_div_of_nonneg_right (hi.aux174 _ _ _ _) (sq_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add (div_lam_pow_le i le_rfl) (div_lam_pow_le i le_rfl)

def eqZeroEqEq : S.MetricSpaceConvexityMulAction := { B := ZeroEq S T, ν := fun x => theoremExistsFilter H x.1, field5 := fun x => eqGtDivLamPow x.1 }

end CoreLib.NSAbsFinEq.NSMemAbsEq
