module

public import Arithmetic.CoreLib.ProjLine.IntegralInAdd
public import Arithmetic.CoreLib.RFiltration.AverageEqZero
public import Arithmetic.CoreLib.RFiltration.SmulAverageEqSmul
public import Arithmetic.CoreLib.ProjLine.TheoremImpStep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq.NSAbsDivLam
open MetricCone

section Lattice
variable {L : Type*} [ValLattice L]

private theorem aux_le_aux4 (x : RFiltration L) {a b : ℝ≥0} {δ : ℝ} (h₁ : a - b ≤ δ) (h₂ : b - a ≤ δ) :
    x.aux11 a ≤ (x.aux11 b).aux30 δ := fun c => by
  rw [RFiltration.aux_step_eq_step_sub, RFiltration.aux_step_eq_le, RFiltration.aux_step_eq_le]
  by_cases low : c - δ ≤ -b
  · rw [ite_eq_left low]; exact le_top
  rw [ite_eq_right low, ite_eq_right (show ¬c ≤ -a by linarith)]
  by_cases high : c ≤ a
  · rw [ite_eq_left high, ite_eq_left (by linarith)]
    exact x.anti (by linarith)
  · rw [ite_eq_right high]; exact bot_le

theorem dist_aux_le_abs (hm : totalOf L = 1) (x : RFiltration L) (a b : ℝ≥0) : dist (x.aux11 a) (x.aux11 b) ≤ |(a : ℝ) - b| := by
  have h₁ := le_abs_self ((a : ℝ) - b)
  have h₂ : (b : ℝ) - a ≤ |(a : ℝ) - b| := abs_sub_comm (b : ℝ) a ▸ le_abs_self _
  simpa [hm] using RFiltration.dist_le_mul_sqrt_totalOf (abs_nonneg _) (aux_le_aux4 x h₁ h₂) (aux_le_aux4 x h₂ h₁)

theorem aux484 (a : ℝ≥0) : (0 : RFiltration L).aux11 a = 0 := (RFiltration.zero_rFiltration_zero.mono a.coe_nonneg).aux_eq4

theorem dist_average_eq_abs_average_abs (hm : totalOf L = 1) (x : RFiltration L) : dist x x.average2 = |x.average| := by
  rw [dist_comm, RFiltration.average2, RFiltration.dist_aux_eq_abs hm, abs_neg]

theorem aux346 (hm : totalOf L = 1) {x : RFiltration L} {r : ℝ} (h : x.Eq5 r) (hr : 0 ≤ r) :
    |x.average| ≤ r := by
  have := RFiltration.abs_average_sub_average hm x 0
  rw [RFiltration.zero_average_eq_zero, sub_zero] at this
  exact this.trans (h.nrm_le2 hr hm.le)
end Lattice

section Struct36
variable {K : Type} [Field K] {M : FinSystem.{0} K} {y : M.F} {ρ : ℕ}

theorem integralIn_aux (h : ProjLine.IntegralIn y ρ) (n : ℕ) : ProjLine.IntegralIn (y.aux11 n) n := by
  refine .aux406 (fun a => ?_) (RFiltration.aux323 y n)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -n ↔ a ≤ -n := by exact_mod_cast Int.ceil_le (z := -n)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le (z := n)
  simp only [RFiltration.aux_step_eq_le, NNReal.coe_natCast, low, high, ← h.1 a]

theorem aux_eq4 (h : ProjLine.IntegralIn y ρ) : y.aux11 ρ = y := RFiltration.Eq5.aux_eq4 h.aux241

theorem integralIn_aux_one_one_pos {r : ℝ} (h : y.Eq5 r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    ProjLine.IntegralIn ((y.aux26 1 θ one_pos).aux30 (-θ)) (⌈r⌉₊ + 1) := by
  have step : ∀ a, ((y.aux26 1 θ one_pos).aux30 (-θ)).step a = y.step (θ + ⌈a⌉) := fun a => by simp
  have hr := Nat.le_ceil r
  refine ⟨fun a => by rw [step, step, Int.ceil_intCast], ?_, ?_⟩
  · rw [step, Int.ceil_neg, Int.floor_natCast]
    refine h.low _ ?_
    push_cast
    linarith [hθ.2]
  · rw [step, Int.ceil_add_one, Int.ceil_natCast]
    refine h.high _ ?_
    push_cast
    linarith [hθ.1]

theorem integralIn_eqEq {A : FieldSystem K} {y : A.M.F} (h : ProjLine.IntegralIn y ρ) (g : RenamingGroup CoordIdx) : ProjLine.IntegralIn (A.eqEq9 g y) ρ :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), (congrArg _ h.2.1).trans (LatticeSystem.Hom.app_top_eq_top _),
    (congrArg _ h.2.2).trans (LatticeSystem.Hom.appBotEqBot _)⟩
end Struct36

section NSAbsFinEq
variable {A : GlobalSystem} (d : DegreeFn A) {y z : A.M.F}

theorem totalOf_eq_one (A : GlobalSystem) : totalOf (A.M.Sub Unit) = 1 := A.mass

theorem aux_eq9 (y : A.M.F) (c : ℝ) : d.D (y.aux30 c) = d.D y := by
  simpa using d.smul_eq_mul2 1 c y

theorem aux477 (h6 : A.RangeStepFinite y) (t : ℝ≥0) : ∃ y', A.RangeStepFinite y' ∧ d.D y' ≤ t * d.D y ∧ dist y' (t • y) ≤ 2 ∧
    ∀ ρ, ProjLine.IntegralIn y ρ → ProjLine.IntegralIn y' (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨θ, hθ, hD⟩ := d.aux265 (h6.smul t) one_pos
  refine ⟨((t • y).aux26 1 θ one_pos).aux30 (-θ), ((h6.smul t).aux26 θ one_pos).aux30 _, ?_, ?_,
    fun ρ h => integralIn_aux_one_one_pos (h.aux241.smul t) hθ⟩
  · rw [aux_eq9, ← d.smul_eq_mul2 t 0 y, RFiltration.aux_zero_eq2]
    exact hD
  · have shift := RFiltration.dist_aux_eq_abs (totalOf_eq_one A) ((t • y).aux26 1 θ one_pos) (-θ)
    have round := RFiltration.dist_aux_le_mul_sqrt_totalOf (θ := θ) one_pos (t • y)
    rw [totalOf_eq_one, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).aux26 1 θ one_pos).aux30 (-θ)) ((t • y).aux26 1 θ one_pos) (t • y), hθ.2]

theorem and_and_dist_aux {ρ : ℕ} (h6 : A.RangeStepFinite y) (hy : ProjLine.IntegralIn y ρ) (a : ℝ≥0) : ∃ y', A.RangeStepFinite y' ∧ d.D y' ≤ d.D y ∧
    dist y' (y.aux11 a).average2 ≤ 2 ∧ ProjLine.IntegralIn y' ⌈2 * (a : ℝ)⌉₊ := by
  have hm := totalOf_eq_one A
  set n := ⌊(a : ℝ)⌋₊
  have hn : (n : ℝ) ≤ a := Nat.floor_le a.coe_nonneg
  have hn' : (a : ℝ) < n + 1 := Nat.lt_floor_add_one _
  set m := (y.aux11 n).average
  have mean : |m| ≤ n := aux346 hm (RFiltration.aux323 y n) (Nat.cast_nonneg n)
  have q₁ : -(n : ℤ) ≤ ⌈-m⌉ := by
    have := Int.le_ceil (-m)
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2])
  have q₂ : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.aux11 n).aux30 (⌈-m⌉ : ℤ), (h6.aux11 n).aux30 _, ?_, ?_,
    ((integralIn_aux hy n).aux30 _).aux217 ?_⟩
  · rw [aux_eq9]
    exact d.aux_le2 h6 n
  · have shift : dist ((y.aux11 n).aux30 (⌈-m⌉ : ℤ)) (y.aux11 n).average2 ≤ 1 := by
      have e : (y.aux11 n).aux30 (⌈-m⌉ : ℤ) = (y.aux11 n).average2.aux30 (⌈-m⌉ + m) := by
        rw [RFiltration.average2, RFiltration.aux_eq_aux_add]; congr 1; ring
      rw [e, RFiltration.dist_aux_eq_abs hm, abs_le]
      constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
    have level : dist (y.aux11 n).average2 (y.aux11 a).average2 ≤ 1 := by
      refine (RFiltration.dist_average_le_dist_average hm _ _).trans ((dist_aux_le_abs hm y n a).trans ?_)
      rw [NNReal.coe_natCast, abs_le]
      constructor <;> linarith
    linarith [dist_triangle ((y.aux11 n).aux30 (⌈-m⌉ : ℤ)) (y.aux11 n).average2 (y.aux11 a).average2]
  · have : n + n ≤ ⌈2 * (a : ℝ)⌉₊ := by
      exact_mod_cast (show (n : ℝ) + n ≤ ⌈2 * (a : ℝ)⌉₊ by linarith [Nat.le_ceil (2 * (a : ℝ))])
    omega

theorem le_add_mul_pow2 {C : ℝ} (hC : 0 ≤ C) (box : d.ZeroLtImp14 C) {r : ℕ} (hr : 1 ≤ r) (h6 : A.RangeStepFinite y) (r3 : A.RangeStepFinite z)
    (hy : ProjLine.IntegralIn y r) (hz : ProjLine.IntegralIn z r) : d.D (y ⊞₂ z) ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have main := d.subSum_le_subSum_add (GlobalSystem.Struct24.triv A) box one_pos hr' h6 r3 (stepEq_one_iff_integralIn.2 hy) (stepEq_one_iff_integralIn.2 hz)
  simp only [d.subSum_triv_eq, div_one] at main
  have log : Real.log (2 * r) ≤ 2 * r := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have := mul_le_mul_of_nonneg_left log (mul_nonneg hC (by linarith : (0 : ℝ) ≤ r))
  linarith
end NSAbsFinEq

end CoreLib.NSAbsFinEq.NSAbsDivLam
