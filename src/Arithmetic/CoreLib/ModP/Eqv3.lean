module

public import Arithmetic.CoreLib.ModP.ContinuousWithinAtEqGtIci

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSEq20
open MetricCone Convexity VecImpCovec
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} K} {a : SysAction (GLfin p) M}

theorem eqv6 {X Y Y' Z : VecImpCovec a} (h : Eq4 X Y Z) (h' : Eq4 X Y' Z) : Eqv Y Y' :=
  ⟨h.aux251.1.trans h'.aux251.1.symm, h.aux251.2.trans h'.aux251.2.symm⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] (hM : M.totalOf = 1)
include hM
theorem eq546 {P R R' V V' : VecImpCovec a} (hP : P.NrmStarOne) (hR : R.NrmStarOne) (hV : Eq4 P V R)
    (hV' : Eq4 P V' R') (h : Le R R') (h' : Le R' ((p : ℝ≥0) • P)) : eq63 V V' = eq63 V V := by
  have x2 := (zeroAnd7 hV).symm
  have h6 := zeroAnd9 hV
  have z1 : ZeroAndZero R' V := (hV.zeroAnd14 (zeroAnd7 hV').symm h.zeroAnd11).symm
  have h₁ := h.le246 h6 z1
  have h₂ := h'.le246 z1 (zeroAnd_smul hV.1 _)
  have h₃ := add_one_mul_le_mul_add hM hP hR x2
  have h₄ := eq_add13 hV (zeroAnd13 P) hV.1.symm
  have h₅ := hV.eq63 x2 h6.symm
  have h₆ := hV.eq63 hV.1 (zeroAnd13 V)
  have h₇ := hV'.eq63 hV.1 (hV'.zeroAnd14 hV.1 z1)
  rw [smul_eq_mul10, NNReal.coe_natCast] at h₂
  rw [eq535 V R] at h₅
  rw [eq535 V V']
  rw [h₅, h₄] at h₃
  linarith

theorem aux180 {X P₀ : VecImpCovec a} {lo : ℝ} {D : Set ℝ} (Q : ℝ → VecImpCovec a) (hP : P₀.NrmStarOne)
    (zeroAnd : ZeroAndZero P₀ X) (base : ∀ t ∈ D, ZeroAndZero (Q t) X) (compat : ∀ s ∈ D, ∀ t ∈ D, ZeroAndZero (Q s) (Q t))
    (field124 : ∀ t ∈ D, (Q t).NrmStarOne) (ge : ∀ t ∈ D, Le P₀ (Q t)) (le : ∀ t ∈ D, Le (Q t) ((p : ℝ≥0) • P₀))
    (mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (Q s) (Q t)) (bot : ∀ t ∈ D, t < lo → Q t = P₀)
    (top : ∀ t ∈ D, p * lo ≤ t → Q t = (p : ℝ≥0) • P₀)
    (lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t))
    (upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)) : Nonempty (ExistsImpEq X P₀ lo D) := by
  have hex : ∀ t, ∃ V, t ∈ D → Eq4 P₀ V (Q t) := fun t => by
    by_cases h : t ∈ D
    · exact (ge t h).imp fun V hV _ => hV
    · exact ⟨P₀, fun h' => absurd h' h⟩
  choose V hV using hex
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : (p : ℝ≥0) - 1 ≠ 0 := (tsub_pos_of_lt hp).ne'
  have h6 : ∀ s ∈ D, ∀ t ∈ D, ZeroAndZero (V s) (Q t) := fun s hs t ht =>
    (hV s hs).zeroAnd14 (ge t ht).zeroAnd11 (compat s hs t ht)
  exact ⟨{
    E := fun t => ((p : ℝ≥0) - 1)⁻¹ • V t
    Q := Q
    zeroAnd := zeroAnd
    base := fun t ht => zeroAnd_smul ((hV t ht).zeroAnd14 zeroAnd (base t ht)) _
    memZeroAnd := fun t ht => zeroAnd_smul (hV t ht).1.symm _
    compat := fun s hs t ht => ((hV t ht).zeroAnd14 (hV s hs).1 (h6 s hs t ht).symm).symm.smul _ _
    mono := fun s hs t ht h => by
      obtain ⟨W, hW⟩ := mono s hs t ht h
      exact Le.smul ⟨W, aux466 (hV s hs) (hV t ht) hW⟩ _
    neImpImp := fun s hs t ht h => by
      simp only [smul_eq_mul10, smul_eq_mul8]
      rw [eq546 hM hP (field124 s hs) (hV s hs) (hV t ht) (mono s hs t ht h) (le t ht)]
    bot := fun t ht h => by
      have h₁ := eqv6 (bot t ht h ▸ hV t ht) (zero_ge_zero_smul2 (zeroAnd13 P₀))
      simp [smul_eq_mul10, smul_eq_mul8, eq377 h₁ h₁]
    top := fun t ht h => by
      have h₀ := smul_add_smul P₀ 1 ((p : ℝ≥0) - 1)
      rw [VecImpCovec.one_ge_zero_smul, add_tsub_cancel_of_le hp.le] at h₀
      have h₁ := eqv_smul (eqv6 (top t ht h ▸ hV t ht) h₀) ((p : ℝ≥0) - 1)⁻¹
      rwa [VecImpCovec.smul_eq_mul_smul, inv_mul_cancel₀ hc, VecImpCovec.one_ge_zero_smul] at h₁
    sum := fun t ht => by
      rw [VecImpCovec.smul_eq_mul_smul, mul_inv_cancel₀ hc, VecImpCovec.one_ge_zero_smul]
      exact hV t ht
    lower := lower
    upper := upper }⟩

end CoreLib.ModP.NSEq20
