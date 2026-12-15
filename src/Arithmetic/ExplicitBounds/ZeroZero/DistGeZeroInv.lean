import Arithmetic.ExplicitBounds.ZeroZero.EqGtLevelZeroAnd
import Arithmetic.ExplicitBounds.FintypeDecidable2

open scoped NNReal
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone

section
variable {A : GlobalSystem} {q : Nat.Primes} {σ : Type} [Fintype σ] {Z : σ → ExplicitBounds2.omegaImpVariable} {pt : A.X q}

theorem pred_zero10 : Pred61 Z pt id 0 0 :=
  ⟨1, (by simp [ExplicitBounds2.Pred48, ModP.prOf] : Pred48 Z Z 0), by simp⟩

theorem Pred61.mono {φ : (σ → ℤ) → σ → ℤ} {p δ p' δ' : ℝ}
    (hφ : Pred61 Z pt φ p δ) (hp : p ≤ p') (hδ : δ ≤ δ') : Pred61 Z pt φ p' δ' :=
  let ⟨g, hg, hd⟩ := hφ
  ⟨g, hg.trans hp, hd.trans hδ⟩

theorem Pred61.comp (eqGt5 : ∀ α, Loc (Z α)) {φ φ' : (σ → ℤ) → σ → ℤ} {p δ p' δ' : ℝ}
    (hφ : Pred61 Z pt φ p δ) (hφ' : Pred61 Z pt φ' p' δ') :
    Pred61 Z pt (φ' ∘ φ) (p + p') (δ + δ') := by
  obtain ⟨g, hg, hd⟩ := hφ
  obtain ⟨g', hg', hd'⟩ := hφ'
  refine ⟨g * g', ?_, ?_⟩
  · have hloc : ∀ β, Loc (eqGtDef φ' Z β) := fun β =>
      (ModP.Loc.piProd eqGt5).comp fun v => φ' v β
    rw [renamingGroup, add_comm]
    exact fintypeZ _ _ _ _ _ (fintypeImp27 _ _ _ g (fun α => (eqGt5 α).permute g') hloc hg')
      (fintypeImp11 _ _ _ hg fun β v => φ' v β)
  · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
          rw [mul_smul]; exact dist_triangle _ _ _
      _ ≤ δ + δ' := by rw [_root_.dist_smul]; linarith

theorem Pred61.aux4 {φ : (σ → ℤ) → σ → ℤ} {p δ : ℝ} (x2 : A.X q)
    (hφ : Pred61 Z pt φ p δ) : Pred61 Z x2 φ p (δ + 2 * dist pt x2) := by
  obtain ⟨g, hg, hd⟩ := hφ
  refine ⟨g, hg, ?_⟩
  calc dist (g • x2) x2 ≤ dist (g • x2) (g • pt) + dist (g • pt) pt + dist pt x2 :=
        dist_triangle4 _ _ _ _
    _ ≤ δ + 2 * dist pt x2 := by rw [_root_.dist_smul, dist_comm x2]; linarith

end

section
variable {A : GlobalSystem}

private theorem dist_ge_zero_smul2 (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.pl q).eq55 ((m : ℝ≥0) • x)) ((A.pl q).eq55 ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.pl q).of_dist_le _ _).1.trans ?_
  rw [RFiltration.smul_average_eq_smul, RFiltration.smul_average_eq_smul, MetricCone.dist_smul_eq_mul_dist, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (RFiltration.dist_average_le_dist_average (A.pl q).totalOf_eq_one x y) (Nat.cast_nonneg m)

private theorem dist_ge_zero_inv {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) :
    dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have hk' : (k : ℝ≥0) ≠ 0 := by positivity
  have h6 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [MetricCone.dist_smul_eq_mul_dist, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul h6 he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

end

namespace LevelDefImp
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {K : LevelDefImp d n}

theorem LeZeroLevelDefDef.pred_eq_ge_zero (h : K.LeZeroLevelDefDef) {σ : Type} [Fintype σ]
    [DecidableEq σ] {Z : σ → ExplicitBounds2.omegaImpVariable} {z : σ → ℝ} {α γ : σ} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F}
    (hc : K.ZeroLeCard Z z α γ a y) :
    K.level.ExistsFinsetPrimesCardLe K.μ fun q => ∀ m : ℕ, m * Real.log (q : ℕ) + z γ + K.field79 ≤ z α →
      m * Real.log (q : ℕ) ≤ K.J → Pred61 (A := A) (q := q) Z
        ((A.pl q).eq55 ((m : ℝ≥0) • y)) (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.fn171 59) := by
  have hb := h.leZero3
  obtain ⟨f, hf, B, hB, h8⟩ := h.fintypeDecidable2 Z z α γ a y hc
  refine ⟨B, hB, fun q hqW x2 m x3 tendstoAtTop => ?_⟩
  have h8 := h8 q hqW x2 m
  have hq : (1 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt
  have h9 : (((q : ℕ) ^ m : ℕ) : ℝ) = Real.exp (m * Real.log (q : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith), Nat.cast_pow]
  set u : ℕ := (q : ℕ) ^ m with hu
  have h10 : 2 * |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ K.π / (K.Q : ℝ) ^ 20 := by
    have h1 : |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ Real.exp (-K.field79) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), h9, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-K.field79) ≤ K.π / (K.Q : ℝ) ^ 60 := by
      rw [le_div_iff₀ (hb.zero_lt_pow3 60), mul_comm]
      exact hb.zeroLtAnd.2.1
    have h3 := hb.mul_div_pow_le hb.zeroLtAnd.1.le (show 20 < 60 by norm_num)
    have h4 : 0 ≤ K.π / (K.Q : ℝ) ^ 60 := div_nonneg hb.zeroLtAnd.1.le (hb.zero_lt_pow3 60).le
    rw [mul_assoc]
    linarith
  obtain ⟨g, hg⟩ := fintypeImp31 Z (updateEqGt Z α γ 1 (u : ℤ))
    z 0 _ hc.locAnd
    (fintypeDecidable20 Z z 0 hc.locAnd α γ hc.ne (u : ℤ))
  have mapPtInvFunInftyDefOnePoint : ExplicitBounds2.Pred48 (permuteDefUpdateEq g Z) (updateEqGt Z α γ 1 (u : ℤ)) (K.π / (K.Q : ℝ) ^ 20) :=
    le_trans hg (by linarith)
  have p3 : ExplicitBounds2.Pred48 (permuteDefUpdateEq g Z) (updateEqGt Z α γ 1 (u : ℤ)) K.π :=
    le_trans mapPtInvFunInftyDefOnePoint (div_le_self hb.zeroLtAnd.1.le (hb.one_le_pow2 20))
  have happ : eqGtDef (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) Z =
      updateEqGt Z α γ 1 (u : ℤ) := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [eqGtDef, updateEqGt, hu]
    · simp [eqGtDef, updateEqGt, hβ]
  refine ⟨g, happ ▸ mapPtInvFunInftyDefOnePoint, ?_⟩
  have h6 : 1 ≤ K.k := le_trans (by norm_num) hb.nodes.1
  have he1 : 1 ≤ K.fn171 60 := hb.one_le25 le_rfl
  have add3 := eqGt_level_zero_and hb (Z' := updateEqGt Z α γ 1 (u : ℤ)) g hc.locAnd hc.le24 hc.card
  have hcc : 1 + 2 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (hb.mul_pow_le_pow3 (show 0 < 59 by norm_num))
  have hy := AndLevelMul.andLevel_ge_zero_smul hb hc.field125 hc.rep
  have h11 : updateEqGt Z α γ 1 ((0 : ℕ) : ℤ) = Z := by simp [updateEqGt]
  have h0 := hf 0 (by simpa using (Real.exp_pos K.J).le)
  rw [h11] at h0
  have d0 := AndLevelMul.aux434 hb add3.2.1 hy h0 (by norm_num) (by norm_num) hcc
  have h14 : dist y ((K.k : ℝ≥0)⁻¹ • f 0) ≤ 4 * K.fn171 60 :=
    dist_ge_zero_inv h6 he1 ((le_abs_self _).trans (by simpa [d0.2.2.2.2] using d0.1))
  have hgy : K.AndLevelMul (updateEqGt Z α γ 1 (u : ℤ)) ((K.k : ℝ≥0) • a) (g • ((K.k : ℝ≥0) • y))
      (K.k * K.fn171 60) 99 1 :=
    AndLevelMul.andLevel2 hb p3 (AndLevelMul.smul hb g hc.locAnd.1 hy)
  have hU := hf u (by rw [h9]; exact Real.exp_le_exp.2 tendstoAtTop)
  have d1 := AndLevelMul.aux434 hb (add3.2.2 p3) hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g • y) := A.eqEq_smul_eq_smul g _ y
  have A1 : dist (g • y) ((K.k : ℝ≥0)⁻¹ • f u) ≤ 4 * K.fn171 60 :=
    dist_ge_zero_inv h6 he1 (hcomm ▸ (le_abs_self _).trans (by simpa [d1.2.2.2.2] using d1.1))
  have h15 : g • (A.pl q).eq55 ((m : ℝ≥0) • y) = (A.pl q).eq55 ((m : ℝ≥0) • (g • y)) := by
    rw [← (A.smul_eq_smul39 q g ((m : ℝ≥0) • y) 0 ((A.pl q).eq55 0)).1]
    exact congrArg _ (A.eqEq_smul_eq_smul g _ y)
  have e1 := (dist_ge_zero_smul2 q m (g • y) ((K.k : ℝ≥0)⁻¹ • f u)).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have h16 := (dist_ge_zero_smul2 q m y ((K.k : ℝ≥0)⁻¹ • f 0)).trans
    (mul_le_mul_of_nonneg_left h14 (Nat.cast_nonneg m))
  rw [dist_comm] at h16 h8
  have x4 := mul_le_mul_of_nonneg_left (hb.mul_le17 (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have h17 : 0 ≤ (m : ℝ) * K.fn171 60 :=
    mul_nonneg (Nat.cast_nonneg m) (hb.zero_lt27 60).le
  rw [h15]
  calc _ ≤ _ := dist_triangle4 _ ((A.pl q).eq55 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • f u))
        ((A.pl q).eq55 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • f 0)) _
    _ ≤ m * (4 * K.fn171 60) + m * K.fn171 60 + m * (4 * K.fn171 60) := by gcongr
    _ ≤ m * K.fn171 59 := by linarith

end LevelDefImp

end ExplicitBounds2.ZeroZero2
