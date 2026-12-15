module

public import Arithmetic.CoreLib.ModP.NrmStarOne
import Arithmetic.CoreLib.ModP.EpsilonEqSectionZero
import Arithmetic.CoreLib.ModP.SubInnerLeSubDiv

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity NSNeImpNe

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N}
namespace VecImpCovec
def subInner_One (A B Y : VecImpCovec a) : ℝ :=
  -inner_ (Y.fn203 (1 : ZMod p)) (A.fn203 (0 : ZMod p) ⊞₂ B.fn203 OnePoint.infty)
variable {X Y Z L A B : VecImpCovec a}
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
theorem ZeroAndZero.zero_le58 (h : ZeroAndZero X Y) : 0 ≤ eq63 X Y := by
  have := (Y.opposite13 zero_zMod_onePoint_zMod).inner__inner__le (X.fn203 (1 : ZMod p))
  rw [inner__eq_sub_div h zero_ne_one'.symm, inner__eq_sub_div h infty_ne_one_zMod.symm] at this
  linarith
theorem Le.le246 (h : Le X Y) (hX : ZeroAndZero X Z) (hY : ZeroAndZero Y Z) : eq63 X Z ≤ eq63 Y Z := by
  obtain ⟨W, hW⟩ := h
  have h6 := hW.zeroAnd14 hX hY
  rw [hW.eq63 hX h6]
  exact le_add_of_nonneg_right h6.zero_le58
theorem subInner_eq_sub_inner_ (A B Y : VecImpCovec a) {s t u} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    subInner_One A B Y = -inner_ (Y.fn203 u) (A.fn203 s ⊞₂ B.fn203 t) := by
  obtain ⟨g, hg⟩ := unit_eq_and_unit_eq_and_unit (a := a) zero_zMod_onePoint_zMod zero_ne_one' infty_ne_one_zMod h₁ h₂ h₃
  rw [subInner_One, ← inner__unit_eq_inner_3 (a := a) g, unit_eq_unit8, (hg A).1, (hg B).2.1, (hg Y).2.2]
theorem subInner_eq_subInner (A B Y : VecImpCovec a) : subInner_One A B Y = subInner_One B A Y := by
  rw [subInner_eq_sub_inner_ B A Y zero_zMod_onePoint_zMod.symm infty_ne_one_zMod zero_ne_one', eq70, subInner_One]
theorem subInner_eq_subInner2 {A' B' C : VecImpCovec a} (hA : Eq4 A C A') (hB : Eq4 B C B') (hAB : ZeroAndZero A B) (Y) :
    subInner_One A' B' Y = subInner_One A B Y := by
  rw [subInner_One, hA.fn203, hB.fn203, Struct39.eq442 (C.opposite13 zero_zMod_onePoint_zMod) (struct58 hA.1 zero_zMod_onePoint_zMod)
    (struct60 hB.1 zero_zMod_onePoint_zMod), subInner_One]
theorem subInner_smul_eq_mul2 (s t : ℝ≥0) (A B Y : VecImpCovec a) : subInner_One (s • A) (s • B) (t • Y) = s * t * subInner_One A B Y := by
  rw [subInner_One, subInner_One, smul_eq_smul29, smul_eq_smul29, smul_eq_smul29, ← smul_eq_smul, inner__smul_eq_inner_]
  ring
theorem subInner_eq_div (h : Eq4 B Z A) (eqGt5 : ZeroAndZero Z Y) : subInner_One A B Y = eq63 Z Y / 2 := by
  rw [subInner_One, h.symm.fn203, Struct39.aux340 (B.opposite13 zero_zMod_onePoint_zMod) (struct58 h.1.symm zero_zMod_onePoint_zMod), inner__eq_inner_,
    inner__eq_sub_div eqGt5 zero_ne_one']
  ring
theorem subInner_le_subInner_add_subInner {A₁ A₂ B₁ B₂} (hA : Eq4 A₁ A₂ A) (hB : Eq4 B₁ B₂ B) (h₁₁ : ZeroAndZero A₁ B₁)
    (h₁₂ : ZeroAndZero A₁ B₂) (h₂₁ : ZeroAndZero A₂ B₁) (h₂₂ : ZeroAndZero A₂ B₂) (Y) :
    subInner_One A B Y ≤ subInner_One A₁ B₁ Y + subInner_One A₂ B₂ Y := by
  have ne := zero_zMod_onePoint_zMod (p := p)
  rw [subInner_One, subInner_One, subInner_One, hA.fn203, hB.fn203, Struct39.eq368 (A₂.opposite13 ne) (B₂.opposite13 ne.symm) (struct58 hA.1 ne)
    (struct60 h₂₁.symm ne) (struct60 h₁₂ ne.symm) (struct58 hB.1 ne.symm) (struct60 h₂₂ ne.symm)]
  linarith [inner__add_inner__inner_ (Y.fn203 (1 : ZMod p)) (A₁.fn203 (0 : ZMod p) ⊞₂ B₁.fn203 OnePoint.infty)
    (A₂.fn203 (0 : ZMod p) ⊞₂ B₂.fn203 OnePoint.infty)]
theorem subInner_le_subInner_add2 {Y₁ Y₂} (h : Eq4 Y₁ Y₂ Y) (A B) : subInner_One A B Y ≤ subInner_One A B Y₁ + subInner_One A B Y₂ := by
  rw [subInner_One, subInner_One, subInner_One, h.fn203, inner__eq_inner_, inner__eq_inner_ (Y₁.fn203 _), inner__eq_inner_ (Y₂.fn203 _)]
  linarith [inner__add_inner__inner_ (A.fn203 (0 : ZMod p) ⊞₂ B.fn203 OnePoint.infty) (Y₁.fn203 (1 : ZMod p)) (Y₂.fn203 (1 : ZMod p))]
theorem aux315 (h : ZeroAndZero X Z) (hN : subInner_One Z X X ≤ (eq63 Z X - eq63 X X) / 2) : Le X Z := by
  refine NeImpNe.le (fun s t u hst h6 => ?_) h.symm
  rcases eq_or_ne t u with rfl | htu
  · rfl
  · exact eq565 h.symm hst h6 (subInner_eq_sub_inner_ Z X X hst h6 htu ▸ hN)
variable [IsAlgClosed K] (hM : M.totalOf = 1)
include hM
theorem CompatEqSection.le {P : VecImpCovec a} (h : CompatEqSection X P) : Le X P ∧ Le P ((p : ℝ≥0) • X) := by
  refine ⟨aux315 h.compat (sub_inner__le_sub hM h zero_zMod_onePoint_zMod _), ?_⟩
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ≥0) • (p : ℝ≥0)⁻¹ • P = P := by rw [VecImpCovec.smul_eq_mul_smul, mul_inv_cancel₀ hp, VecImpCovec.one_ge_zero_smul]
  have hc : ZeroAndZero ((p : ℝ≥0)⁻¹ • P) X := by simpa only [VecImpCovec.one_ge_zero_smul] using h.compat.symm.smul (p : ℝ≥0)⁻¹ 1
  simpa only [e] using (aux315 hc (sub_inner__le_sub_div hM (e.symm ▸ h) hc zero_zMod_onePoint_zMod _)).smul p
end VecImpCovec

end CoreLib.ModP
