import Arithmetic.ExplicitBounds.ZeroZero.RangeStepZero
import Arithmetic.ExplicitBounds.NSEqGtImp.OmegaImp

open scoped NNReal
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone

namespace LevelDefImp
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {K : LevelDefImp d n}
  {σ : Type} [Fintype σ] [DecidableEq σ]


private theorem globalSystem92 : NSEqGtExists.GlobalSystemDegreeFnFinsetPrimes35 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := NSEqGtExists.globalSystem107; exact h

private theorem globalSystem74 : NSEqGtExists.GlobalSystemDegreeFnFinsetPrimes39 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      NSEqGtExists.globalSystem107; exact h

private theorem globalSystem88 : NSEqGtExists.GlobalSystemDegreeFnFinsetPrimes26 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      NSEqGtExists.globalSystem107; exact h

private theorem globalSystem82 : NSEqGtExists.GlobalSystemDegreeFnFinsetPrimes23 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := NSEqGtExists.globalSystem107; exact h

private theorem globalSystem87 : NSEqGtExists.GlobalSystemDegreeFnFinsetPrimes5 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      NSEqGtExists.globalSystem107
  exact h

private theorem globalSystem81 : NSEqGtExists.GlobalSystemDegreeFnFinsetPrimes21 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    NSEqGtExists.globalSystem107
  exact h

private theorem globalSystem72 : NSEqGtExists.GlobalSystemDegreeFnFinsetPrimes20 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    NSEqGtExists.globalSystem107
  exact h

private theorem globalSystem85 : NSEqGtExists.GlobalSystemDegreeFnFinsetPrimes8 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    NSEqGtExists.globalSystem107
  exact h

private theorem globalSystem76 : NSEqGtExists.GlobalSystemDegreeFnFinsetPrimes16 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    NSEqGtExists.globalSystem107
  exact h

private theorem globalSystem91 : NSEqGtExists.GlobalSystemDegreeFnFinsetPrimes22 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    h, -⟩ := NSEqGtExists.globalSystem107
  exact h

private theorem globalSystem105 : NSEqGtExists.GlobalSystemDegreeFnFinsetPrimes31 :=
    NSEqGtExists.globalSystem107.1

private theorem globalSystem104 : NSEqGtImp.GlobalSystemDegreeFnFinsetPrimes32 := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := NSEqGtImp.omegaImp4 fintypeImp39 oneLe15
      NSEqGtExists.globalSystem107; exact h

private theorem eqGt31 {S : FinsetPrimesMem d n} {Z : σ → omegaImpVariable} {p p' m : ℝ} (eqGt5 :
    NSEqGtExists.EqGtExists S Z p m)
    (hp : p ≤ p') : NSEqGtExists.EqGtExists S Z p' m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, x4, -⟩ :=
    fintypeImp39
  obtain ⟨B, hB, hW⟩ := eqGt5
  exact ⟨B, hB, fun P hP h6 => (hW P hP h6).imp fun E hE => x4 _ Z E p p' hE hp⟩

private theorem eqGt_permuteDef {S : FinsetPrimesMem d n} {Z : σ → omegaImpVariable} {p m : ℝ} (eqGt5 :
    NSEqGtExists.EqGtExists S Z p m)
    (hL : ∀ α, Loc (Z α)) (g : RenamingGroup) : NSEqGtExists.EqGtExists S (permuteDefUpdateEq g Z) p m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, x4, -⟩ := fintypeImp39
  obtain ⟨B, hB, hW⟩ := eqGt5
  exact ⟨B, hB, fun P hP h6 => (hW P hP h6).elim fun E hE => ⟨_, x4 _ Z E p hE hL g⟩⟩

private theorem eqGt_add {S : FinsetPrimesMem d n} {Z Z' : σ → omegaImpVariable} {p m π : ℝ} (eqGt5 :
    NSEqGtExists.EqGtExists S Z p m)
    (hZ' : Pred48 Z Z' π) : NSEqGtExists.EqGtExists S Z' (p + π) m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, mapPtInvFunInftyDefOnePoint, -⟩ := fintypeImp39
  obtain ⟨B, hB, hW⟩ := eqGt5
  exact ⟨B, hB, fun P hP h6 => (hW P hP h6).imp fun E hE => mapPtInvFunInftyDefOnePoint _ Z Z' E p π hE hZ'⟩

private theorem pred_zero7 (S : FinsetPrimesMem d n) (Z : σ → omegaImpVariable) (p m : ℝ) (hm : 0 ≤ m) :
    NSEqGtExists.Pred52 S Z 0 0 0 p m := by
  refine ⟨∅, by simpa using hm, fun P hP _ E hE => ?_⟩
  have hζ := (S.memAddFintypeLam P hP).smul E 0 0 hE.1
  simp only [_root_.smul_zero, MetricCone.zero_smul'] at hζ
  have hr := GlobalSystem.pushforwardEq_smul_eq_smul P (0 : ℝ≥0) (0 : A.M.F)
  simp only [MetricCone.zero_smul'] at hr
  simp [hζ, hr]

theorem AndLevelMul.mono (h : K.LeZeroLt) {Z : σ → omegaImpVariable} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' : ℝ} {i i' c c' : ℕ} (hy : K.AndLevelMul Z a y e i c) (he : e ≤ e') (hi : i' ≤ i)
    (hc : c ≤ c') : K.AndLevelMul Z a y e' i' c' :=
  ⟨hy.1.mono h hc, globalSystem92 _ _ _ _ _ _ _ _ _ _ hy.2 he
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) h.zeroLtAnd.1.le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h.zero_le40)⟩

theorem AndLevelMul.smul (h : K.LeZeroLt) {Z : σ → omegaImpVariable} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (g : RenamingGroup) (eqGt5 : ∀ α, Loc (Z α)) (hy : K.AndLevelMul Z a y e i c) :
    K.AndLevelMul (permuteDefUpdateEq g Z) a (g • y) e i c :=
  ⟨hy.1.smul h g, globalSystem74 _ _ _ _ _ _ _ g hy.2 (globalSystem82 K.level a).1 eqGt5⟩

theorem AndLevelMul.andLevel2 (h : K.LeZeroLt) {Z Z' : σ → omegaImpVariable} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} {i c : ℕ} (eqGt5 : Pred48 Z Z' K.π) (hy : K.AndLevelMul Z a y e (i + 1) c) :
    K.AndLevelMul Z' a y e i c := by
  refine ⟨hy.1, ?_⟩
  have h' := globalSystem88 _ _ _ _ _ _ _ Z' K.π hy.2 eqGt5
  rwa [Nat.cast_succ, add_one_mul, add_sub_cancel_right] at h'

theorem AndLevelMul.aux14 (h : K.LeZeroLt) {Z : σ → omegaImpVariable} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' : ℝ} {i c c' : ℕ} (hy : K.AndLevelMul Z a y e i c)
    (hy' : K.AndLevelMul Z b y' e' i c') (hc : c + c' ≤ K.Q ^ 60) :
    K.AndLevelMul Z (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1) := by
  have x2 := hy.1.low h ((Nat.le_add_right c c').trans hc)
  have x3 := hy'.1.low h ((Nat.le_add_left c' c).trans hc)
  refine ⟨hy.1.aux14 h hy'.1 hc, globalSystem92 _ _ _ _ _ _ _ _ _ _
    (globalSystem81 _ _ _ _ _ _ _ _ _ _ _ hy.2 hy'.2 x2 x3) ?_ le_rfl ?_⟩
  · linarith [h.sqrtMul_le_one]
  · push_cast
    linarith [h.zeroLeMulThreshold.2.1]

theorem AndLevelMul.smul_mul2 (h : K.LeZeroLt) {Z : σ → omegaImpVariable} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (N : ℕ) (hy : K.AndLevelMul Z a y e i c) :
    K.AndLevelMul Z ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c) := by
  have hrep := globalSystem72 _ _ _ _ _ _ _ (N : ℝ≥0) hy.2
  rw [NNReal.coe_natCast] at hrep
  refine ⟨(hy.1.smul_mul2 h N).mono h (Nat.mul_le_mul_right c N.le_succ),
    globalSystem92 _ _ _ _ _ _ _ _ _ _ hrep le_rfl le_rfl ?_⟩
  have := mul_nonneg (mul_nonneg N.cast_nonneg c.cast_nonneg) h.zero_le40
  push_cast
  linarith

theorem AndLevelMul.andLevel_ge_zero_smul (h : K.LeZeroLt) {Z : σ → omegaImpVariable} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} {i : ℕ} (hs : K.IntegralInAndLe y) (hy : K.AndLevelMul Z a y e i 1) :
    K.AndLevelMul Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1 := by
  have hrep := globalSystem72 _ _ _ _ _ _ _ (K.k : ℝ≥0) hy.2
  rw [NNReal.coe_natCast] at hrep
  exact ⟨hs.rangeStep_one_ge_zero h hy.1.1, hrep⟩

theorem andLevel_zero (h : K.LeZeroLt) (Z : σ → omegaImpVariable) (i : ℕ) : K.AndLevelMul Z 0 0 0 i 0 :=
  ⟨rangeStep_zero h, pred_zero7 _ _ _ _ (by simp)⟩

theorem AndLevelMul.andLevel (h : K.LeZeroLt) {τ : Type} [Fintype τ] [DecidableEq τ] {f : τ → σ}
    {Z : σ → omegaImpVariable} {a : σ × Fin n → ℝ≥0} {b : τ × Fin n → ℝ≥0} {y : A.M.F} {e : ℝ} {i c : ℕ}
    (hf : Function.Injective f) (hab : ∀ β j, a (f β, j) = b (β, j))
    (ha : ∀ x, x.1 ∉ Set.range f → a x = 0) (hy : K.AndLevelMul (Z ∘ f) b y e i c) :
    K.AndLevelMul Z a y e i c := by
  have hb : (fun x : τ × Fin n => a (f x.1, x.2)) = b := funext fun x => hab x.1 x.2
  refine ⟨hy.1, globalSystem87 _ ⟨f, hf⟩ _ _ _ _ _ _ ?_ ha⟩
  change NSEqGtExists.Pred52 K.level (Z ∘ f)
      (fun x : τ × Fin n => a (f x.1, x.2)) y e _ _
  rw [hb]
  exact hy.2

theorem AndLevelMul.eqGt_level_mul (h : K.LeZeroLt) {Z : σ → omegaImpVariable} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (hy : K.AndLevelMul Z a y e i c) :
    NSEqGtImp.EqGtImp K.level Z y e (i * K.π) (c * K.μ) := by
  have hs := globalSystem104 K.level Z Z _ y e _ _ 0 (fun _ => AddMonoidHom.id _) hy.2
    (globalSystem82 K.level a).1 ⟨∅, by simp, fun _ _ _ => ⟨fun x => ⟨x, rfl⟩, fun _ => rfl⟩⟩
  rwa [add_zero] at hs

theorem eqGt_level_zero_and (h : K.LeZeroLt) {Z Z' : σ → omegaImpVariable} {z : σ → ℝ} (g : RenamingGroup)
    (eqGt5 : LocAndISupMapEqEq Z z 0) (hz : ∀ α, K.field79 ≤ z α) (hcard : Fintype.card σ ≤ K.Q ^ 15) :
    NSEqGtExists.EqGtExists K.level Z K.π 0 ∧ NSEqGtExists.EqGtExists K.level Z (10 * K.π) 0 ∧
      (Pred48 (permuteDefUpdateEq g Z) Z' K.π → NSEqGtExists.EqGtExists K.level Z' (10 * K.π) 0) := by
  have hsum : ∑ α, 2 * Real.exp (n * K.level.field93 - z α) ≤ K.π := calc
    _ ≤ ∑ _α : σ, 2 * Real.exp (n * K.level.field93 - K.field79) :=
        Finset.sum_le_sum fun α _ => by have := hz α; gcongr
    _ = Fintype.card σ * (2 * Real.exp (n * K.level.field93 - K.field79)) := by simp
    _ ≤ 100 * (K.Q : ℝ) ^ 15 * Real.exp (n * K.level.field93 - K.field79) := by
        have hc : (Fintype.card σ : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hcard
        nlinarith [Real.exp_pos (n * K.level.field93 - K.field79), h.zero_lt_pow3 15]
    _ ≤ (K.Q : ℝ) ^ 60 * Real.exp (n * K.level.field93 - K.field79) := by
        gcongr; exact h.mul_pow_le_pow2 (by norm_num)
    _ ≤ K.π := h.zeroLtAnd.2.2
  have hπ := h.zeroLtAnd.1
  have h₁ : NSEqGtExists.EqGtExists K.level Z K.π 0 := eqGt31 (globalSystem105 K.level Z z 0
      eqGt5) (by linarith)
  exact ⟨h₁, eqGt31 h₁ (by linarith),
    fun hZ' => eqGt31 (eqGt_add (eqGt_permuteDef h₁ eqGt5.1 g) hZ') (by linarith)⟩

theorem AndLevelMul.aux434 (h : K.LeZeroLt) {Z : σ → omegaImpVariable} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' : ℝ} {i i' c c' : ℕ} (eqGt5 : NSEqGtExists.EqGtExists K.level Z (10 * K.π) 0)
    (hy : K.AndLevelMul Z a y e i c) (hy' : K.AndLevelMul Z b y' e' i' c') (hi : 10 ≤ i)
    (hi' : 10 ≤ i') (hc : c + c' ≤ K.Q ^ 59) :
    |dist y y' - NSEqGtExists.sqrtEqGt K.level a b| ≤ e + e' + 1 ∧
      |inner_ y.average2 y'.average2 - NSEqGtExists.sumMulEqMin K.level (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
        e * NSEqGtExists.sqrtEqGt K.level b 0 + e' * (NSEqGtExists.sqrtEqGt K.level a 0 + 2 *
            e) + 1 ∧
      |nrm y.average2 - NSEqGtExists.sqrtEqGt K.level a 0| ≤ e ∧ |y.average| ≤ e ∧
          NSEqGtExists.sqrtEqGt K.level a a = 0 := by
  have hμ := h.zero_le40
  have h8 : c + c' ≤ K.Q ^ 60 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [h.le7]) (by norm_num))
  have h9 : (c : ℝ) * K.μ + c' * K.μ + 0 + K.level.mulThresholdAdd < K.level.fn268.card := by
    refine h.lt_card ?_
    have h10 : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have hQ := h.mul_pow_le_pow2 (i := 59) (j := 60) (by norm_num)
    push_cast at h10
    nlinarith [h.zeroLeMulThreshold.2.1, h.one_le_pow2 59]
  have h11 : (c : ℝ) * K.μ + 0 < K.level.fn268.card := by
    nlinarith [h.zeroLeMulThreshold.1, c'.cast_nonneg (α := ℝ)]
  have h14 : (c' : ℝ) * K.μ + 0 < K.level.fn268.card := by
    nlinarith [h.zeroLeMulThreshold.1, c.cast_nonneg (α := ℝ)]
  have x2 := hy.1.low h ((Nat.le_add_right c c').trans h8)
  have x3 := hy'.1.low h ((Nat.le_add_left c' c).trans h8)
  have hp : ∀ j : ℕ, 10 ≤ j → 10 * K.π ≤ j * K.π := fun j hj =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) h.zeroLtAnd.1.le
  have r : NSEqGtExists.Pred52 K.level Z a y e (10 * K.π) (c * K.μ) :=
    globalSystem92 _ _ _ _ _ _ _ _ _ _ hy.2 le_rfl (hp i hi) le_rfl
  have r' : NSEqGtExists.Pred52 K.level Z b y' e' (10 * K.π) (c' * K.μ) :=
    globalSystem92 _ _ _ _ _ _ _ _ _ _ hy'.2 le_rfl (hp i' hi') le_rfl
  have hD := globalSystem85 _ _ _ _ _ _ _ _ _ _ _ _ r r' x2 x3 eqGt5 h9
  have hI := globalSystem91 _ _ _ _ _ _ _ _ _ _ _ _ r r' x2 x3 eqGt5 h9
  have hN := globalSystem76 _ _ _ _ _ _ _ _ r eqGt5 h11
  have hN' := globalSystem76 _ _ _ _ _ _ _ _ r' eqGt5 h14
  have x4 := h.sqrtMul_le_one
  have h15 : 0 ≤ K.level.sqrtMulField := Real.sqrt_nonneg _
  have h16 : 0 ≤ e' := (abs_nonneg _).trans hN'.2.2
  have hny : nrm y ≤ NSEqGtExists.sqrtEqGt K.level a 0 + e := by linarith [(abs_le.1 hN.1).2]
  refine ⟨hD.1.trans
      (by linarith), hI.trans ?_, hN.2.1, hN.2.2,
      by simp [NSEqGtExists.sqrtEqGt, NSEqGtExists.sumMulEqMin]⟩
  nlinarith [mul_le_mul_of_nonneg_left hny h16]

end LevelDefImp

end ExplicitBounds2.ZeroZero2
