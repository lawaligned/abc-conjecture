import Arithmetic.ExplicitBounds.ZeroZero.SqrtEqLevelGeZero
import Arithmetic.ExplicitBounds.ZeroZero.RangeStepZero
import Arithmetic.ExplicitBounds.ZeroZero.IsUniformEqGtAbsFalse
import Arithmetic.G.EqAbsEqDep
import Arithmetic.ExplicitBounds.NSFinsetPrimesImp.GlobalSystem3

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone Arithmetic2
open Arithmetic2.G (Struct4 bool)
open CoreLib.JetTheory (Term)
open CoreLib.JetTheory.TransferProp (numAtoms)

private theorem absFalse_eq_gt_unit {ι : Type} {dep : ι → ℕ} {N q : ℕ}
    (hq : IsUnit (q : ZMod N)) (f3 : ι → ℕ) (z : ι → ℤ) (E : bool dep → Omega → ZMod N) :
    absFalseEqGtEq q f3 z E = fun α ω =>
      ((if α.2 then hq.unit ^ f3 (G.Struct4.eq38 α.1) else 1 : (ZMod N)ˣ) : ZMod N) *
        G.eqAbsEqDep (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α := by
  funext ⟨β, b⟩ ω
  cases b <;> simp [absFalseEqGtEq, G.eqAbsEqDep, G.absEqGt]

private theorem spread_step_le_abs {L : Type*} [ValLattice L] (w : RFiltration L) (x x' : ℝ) :
    ModularVal.spread (w.step x) (w.step x') ≤ |ModularVal.val (w.step x) - ModularVal.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [ModularVal.spread_eq_spread2, ModularVal.spread_eq_sub (w.anti h)]
    exact le_abs_self _
  · rw [ModularVal.spread_eq_sub (w.anti h), abs_sub_comm]
    exact le_abs_self _

private theorem div_pow_add_div (Q : ℝ) (hQ : 100 ≤ Q) :
    8 / Q ^ 34 + 4 / Q ^ 35 ≤ 1 / Q ^ 32 := by
  have h0 : 0 < Q := by linarith
  have h6 : 8 * Q + 4 ≤ Q ^ 3 := by nlinarith [mul_le_mul hQ hQ (by norm_num) h0.le]
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  calc (8 * Q ^ 35 + Q ^ 34 * 4) * Q ^ 32 = (8 * Q + 4) * Q ^ 66 := by ring
    _ ≤ Q ^ 3 * Q ^ 66 := by gcongr
    _ = 1 * (Q ^ 34 * Q ^ 35) := by ring

namespace PrimesFrameDep
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelDefImp d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : PrimesFrameDep K dep τ)

private theorem div_le_sum_eq (hs : ZeroLtDep K dep τ) {κ : ℝ} (hκ : 0 ≤ κ)
    {s t : Struct4 dep → ℝ≥0} (hw : LeOneAnd s t) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * eqMin (bool dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * eqMin (bool dep) n κ x y * G.wt dep s t y :=
    fun x y => by
      have : 0 ≤ eqMin (bool dep) n κ x y := by unfold eqMin; split_ifs <;> positivity
      positivity
  obtain ⟨β, hβ⟩ := hw.2
  have hj := G.lt10 (fun l => (hs.zeroLtDep l).2) β
  obtain ⟨x₀, hx₀, hg⟩ : ∃ x₀ : bool dep × Fin n, 1 / 2 ≤ G.wt (n := n) dep s t x₀ ∧
      κ ≤ eqMin (bool dep) n κ x₀ x₀ := by
    have hg : ∀ b, κ ≤ eqMin (bool dep) n κ ((β, b), ⟨_, hj⟩) ((β, b), ⟨_, hj⟩) := fun b => by
      simp [eqMin]; nlinarith
    rcases hβ with hβ | hβ
    exacts [⟨((β, false), ⟨_, hj⟩), by simpa [G.wt] using hβ, hg _⟩,
      ⟨((β, true), ⟨_, hj⟩), by simpa [G.wt] using hβ, hg _⟩]
  have hdiag := (Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ x₀)).trans
    (Finset.single_le_sum (f := fun x => ∑ y, _) (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
      (Finset.mem_univ x₀))
  have hx : (1 / 2 : ℝ) ≤ G.wt (n := n) dep s t x₀ := by exact_mod_cast hx₀
  nlinarith [mul_le_mul hx hx (by norm_num) (by linarith)]

theorem pred_step_absFalse_one (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) (N c : ℕ) (z : ι → ℤ)
    (s t : Struct4 dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b δ : ℝ) (hN : 0 < N) (hw : LeOneAnd s t)
    (hy : K.AndLevelMul (G.absEqGt dep z a.frame) ((N : ℝ≥0) • G.wt dep s t) y (N * K.fn171 52) 90 c)
    (hl : |(l : ℝ) / N - b| ≤ δ) :
    a.Pred46 (y.step l) (a.absFalseDepStep z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * δ / K.lamDefEq)
      (c + 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := fintypeImp39
  obtain ⟨-, -, -, -, -, -, -, -, -, -, x2, h6, -, x3⟩ := NSFinsetPrimesImp.globalSystem106
  obtain ⟨x4, B, hB, hT⟩ := hy
  obtain ⟨x5, x6⟩ := x4.aux29 h l
  have isHomogeneousSubOne2 := h.zero_lt_lamDef
  refine ⟨x5, ?_, insert a.q B, ?_, fun P hP h8 => ?_⟩
  · have h9 : (100 : ℝ) ≤ K.D₀ := by
      have := h.mul_pow_le_pow2 (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (h.le9.trans h.low.2.2.1)
    push_cast
    linarith
  · calc ((insert a.q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
      _ ≤ c * K.μ + 1 := by linarith
      _ ≤ ((c + 2 : ℕ) : ℝ) * K.μ := by push_cast; nlinarith [h.one_le20]
  rw [Finset.mem_insert, not_or] at h8
  refine ⟨h8.1, fun E hE => ?_⟩
  set E' : bool dep → Omega → ZMod ((P : ℕ) ^ n) :=
    fun α ω => G.eqAbsEqDep (dep := dep) (fun l => (z l : ZMod ((P : ℕ) ^ n))) (fun α => E α ω) α
  have i1 : IsUniformEqGt ((P : ℕ) ^ n) (G.absEqGt dep z a.frame) E' (90 * K.π) :=
    hH _ a.frame E _ (G.absEqGt dep z a.frame) (G.eqAbsEqDep fun l => (z l : ZMod ((P : ℕ) ^ n))) hE
      (G.surjective_eqAbs_eq _) fun ω => by
        funext ⟨β, b⟩
        cases b <;> simp [G.eqAbsEqDep, G.absEqGt]
  have hdy :
      dist (A.pushforwardEqRes P y) (K.level.eq32 P E' ((N : ℝ≥0) • G.wt dep s t)) ≤ N * K.fn171 52 :=
    hT P hP h8.2 E' (by exact_mod_cast i1)
  have hq : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right _ <|
      (Nat.coprime_primes a.q.2 P.2).2 fun e => h8.1 (Subtype.ext e.symm)
  have h10 : IsUniform fun ω α => absFalseEqGtEq (a.q : ℕ) a.imp6 z E α ω :=
    isUniform_eq_gt_absFalse2 _ z E hq hE.1
  have hunit : K.level.eq32 P (absFalseEqGtEq (a.q : ℕ) a.imp6 z E) (G.wt dep s t) =
      K.level.eq32 P E' (G.wt dep s t) := by
    rw [absFalse_eq_gt_unit hq]
    exact K.level.memFintypeDecidableEq2 P hP E' _ _ i1.1
  set w := K.level.field128 P (absFalseEqGtEq (a.q : ℕ) a.imp6 z E) (G.wt dep s t)
  have h11 : dist w (K.level.eq32 P E' (G.wt dep s t)) ≤
      K.level.field21 * ∑ x, (G.wt (n := n) dep s t x : ℝ) := by
    rw [← hunit]
    exact K.level.memFintypeDecidableEq P hP _ _ h10
  have h14 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h15 : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with h16
  have hzs : K.level.eq32 P E' (G.wt dep s t) =
      (N : ℝ≥0)⁻¹ • K.level.eq32 P E' ((N : ℝ≥0) • G.wt dep s t) := by
    rw [← (K.level.memAddFintypeLam P hP).smul E' _ _ i1.1, inv_smul_smul₀ h15.ne']
  have h17 : dist (A.pushforwardEqRes P y') (K.level.eq32 P E' (G.wt dep s t)) ≤ K.fn171 52 := by
    rw [hzs, h16, GlobalSystem.pushforwardEq_smul_eq_smul, MetricCone.dist_smul_eq_mul_dist]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (A.pushforwardEqRes P y) (K.level.eq32 P E' ((N : ℝ≥0) • G.wt dep s
        t))
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.fn171 52) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.fn171 52 := by push_cast; field_simp
  set e := K.fn171 52 + K.level.field21 * ∑ x, (G.wt (n := n) dep s t x : ℝ) with h18
  have h19 : dist (A.pushforwardEqRes P y') w ≤ e := by
    linarith [dist_triangle (A.pushforwardEqRes P y') (K.level.eq32 P E' (G.wt dep s t)) w, dist_comm w
      (K.level.eq32 P E' (G.wt dep s t))]
  have hex := K.level.isExact P hP
  have hnorm : w.lawOn = ProbabilityTheory.gaussianReal 0 (nrm w ^ 2).toNNReal :=
    hex.normal _ _ h10
  set v : ℝ≥0 := (nrm w ^ 2).toNNReal with h20
  obtain ⟨hκ₁, hκ₂, -⟩ := h.powDivLeAnd
  have fn94 : K.lamDefEq ^ 2 / 12 ≤ (v : ℝ) := by
    obtain ⟨κ₁, l₁, hz⟩ := hex.zeta
    have h22 : nrm w ^ 2 = ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) *
        eqMin (bool dep) n K.level.κ' x y * G.wt dep s t y := by
      rw [← MetricCone.inner__eq_nrm_pow2]
      exact hz.gram _ _ _ h10
    rw [h20, Real.coe_toNNReal _ (sq_nonneg _), h22]
    linarith [div_le_sum_eq hs (K.level.zeroLe5.trans hκ₂) hw]
  have h24 : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) fn94
  have h25 : 0 < v := by exact_mod_cast h24
  have hsq : K.lamDefEq / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul h24.le]
    exact Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
  have h26 : K.lamDefEq / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rwa [mul_comm (2 * Real.pi), Real.sqrt_mul h24.le]
  have h27 : y'.step ((l : ℝ) / N) = y.step l := by
    rw [h16, RFiltration.smul_step_step (inv_ne_zero h15.ne')]
    congr 1
    push_cast
    field_simp
  have hr := h.zero_lt27 35
  have hR := x3 A P y' w v e (K.fn171 35) ((l : ℝ) / N) h25 hr hnorm h19
  rw [h27] at hR
  have hshift : ModularVal.spread (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * δ / K.lamDefEq := by
    refine (spread_step_le_abs w _ _).trans ?_
    rw [h6 _ w v h25 hnorm, h6 _ w v h25 hnorm]
    refine (x2 _ _ _ (Real.sqrt_pos.2 h24)).trans ?_
    have hδ : 0 ≤ δ := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) isHomogeneousSubOne2]
    nlinarith [mul_le_mul_of_nonneg_left hsq hδ, mul_le_mul_of_nonneg_right hl isHomogeneousSubOne2.le]
  have he : e ≤ 2 * K.fn171 52 := by
    have x7 := (sqrtEq_level_ge_zero h hs 1 s t hw.1).2
    have h28 : 100 * K.fn171 60 ≤ K.fn171 52 := h.mul_le17 (by norm_num)
    have hX : K.level.field21 * (K.Q : ℝ) ≤ K.fn171 60 :=
      le_trans (mul_le_mul_of_nonneg_left (by nlinarith [h.one_le21]) h.zeroLeField.1) h.zeroLeField.2
    have := mul_le_mul_of_nonneg_left x7 h.zeroLeField.1
    rw [h18]
    linarith [(h.zero_lt27 60).le]
  have h29 : e / K.fn171 35 ≤ 2 / (K.Q : ℝ) ^ 17 := by
    rw [div_le_div_iff₀ hr (h.zero_lt_pow3 17)]
    have := h.pow_mul_eq (a := 17) (i := 35) (j := 52) rfl
    linarith [mul_le_mul_of_nonneg_right he (h.zero_lt_pow3 17).le]
  have h30 : 2 * (e / K.fn171 35) ^ 2 ≤ 8 / (K.Q : ℝ) ^ 34 := by
    have he0 : 0 ≤ e / K.fn171 35 := div_nonneg (dist_nonneg.trans h19) hr.le
    have h1 := pow_le_pow_left₀ he0 h29 2
    rw [show (2 / (K.Q : ℝ) ^ 17) ^ 2 = 4 / (K.Q : ℝ) ^ 34 by rw [div_pow, ← pow_mul]; norm_num]
      at h1
    rw [show 8 / (K.Q : ℝ) ^ 34 = 2 * (4 / (K.Q : ℝ) ^ 34) by ring]
    linarith
  have h33 : 2 * K.fn171 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h26) (h.zero_lt_pow3 35)]
    have := h.pow_mul_eq (a := 35) (i := 0) (j := 35) rfl
    rw [LevelDefImp.zero_eq_lamDef] at this
    linarith
  have x8 := div_pow_add_div (K.Q : ℝ) h.le197
  calc ModularVal.spread (A.red P (y.step l)) (w.step b)
      ≤ ModularVal.spread (A.red P (y.step l)) (w.step ((l : ℝ) / N)) +
          ModularVal.spread (w.step ((l : ℝ) / N)) (w.step b) := ModularVal.le_add18 _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * δ / K.lamDefEq := by linarith

end PrimesFrameDep

end ExplicitBounds2.ZeroZero2
