import Arithmetic.ExplicitBounds.ZeroZero.MemPosAndNotDvd
import Arithmetic.ExplicitBounds.ZeroZero.PowMulLogAdd
import Arithmetic.ExplicitBounds.ZeroZero.StructDepAbsInlDepComp
import Arithmetic.ExplicitBounds.ZeroZero.AndLevelGeZero
import Arithmetic.CoreLib.GlobalSystem.HasSumEqGtLogMul

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone Arithmetic2
open Arithmetic2.G (Struct4 bool)

variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelDefImp d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] in
private theorem injectiveAnd_struct_dep_eq (hs : ZeroLtDep K dep τ) :
    InjectiveAndNe (fun β : Struct4 dep => absFalseEqGtDep K dep τ (β, false))
      fun β => (.inr (β, true) : DepBoolDep K dep) :=
  ⟨fun _ _ e => congrArg Prod.fst (injective_absFalse_dep hs e),
    fun β β' => dep_ne_inr_true (K := K) β β' (mulPowAdd K τ (G.Struct4.eq38 β))⟩

omit [DecidableEq ι] in
private theorem eq_gt_absInl_dep (hs : ZeroLtDep K dep τ) (ω : ι → ℝ≥0) (β : Struct4 dep)
    (hω : ω (G.Struct4.eq38 β) = τ (G.Struct4.eq38 β)) :
    (fun j => (absInlEqGtDep K dep τ + absInlEq22 K dep τ ω) (absFalseEqGtDep K dep τ (β, false), j)) =
      fun j => (absInlEqGtDep K dep τ + absInlEq22 K dep τ ω) (.inr (β, true), j) := by
  funext j
  simp only [Pi.add_apply, absInl_dep_absFalse_dep hs, (absInl_dep_eq_zero ω).1]
  simp [absInlEqGtDep, absInlEq22, absTrueEq, hω]

namespace MemPosZero
variable {R : FinsetCoordIdxFinset K dep τ} {q : Nat.Primes} {m : ℕ}

theorem log_mul_dist_smul (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ)
    (hg : MemPosZero R q m) (ω : ι → ℝ≥0) (z : ι → ℤ) (g : RenamingGroup) (hz : ∀ l, ω l ≠ τ l → z l = 0)
    (hoff : Pred48 (permuteDefUpdateEq g R.Z) (eqGtDef (addSumStructDepEqGt K dep τ z) R.Z) K.π) :
    Real.log (q : ℕ) * dist (g • R.geZeroSmul q m ω) (R.geZeroSmul q m ω) ≤
      K.fn171 10 * K.J := by
  have x2 := h.one_le25 (i := 60) (by norm_num)
  have hQ (j : ℕ) : 100 ≤ K.Q ^ (j + 1) := by
    simpa using h.mul_pow_le_pow3 (i := 0) (j := j + 1) j.succ_pos
  have hw := R.andLevelAbsInlDep.aux14 h (R.andLevelAbsInlDepOne ω) (le_trans (by norm_num) (hQ 59))
  have x3 := (hw.smul h g R.locAnd.1).andLevel2 (i := 99) h hoff
  have x4 := (LevelDefImp.andLevel_eqGt_addSum_iff _ _ _ _ _ _ _
    (injectiveAnd_struct_dep_eq hs) fun β => ?_).1 x3
  · have x5 := (LevelDefImp.eqGt_level_zero_and h (Z' := R.Z) g R.locAnd (fun x => (absInl_dep_mem_sizes h x).2)
      (card_depBool_dep_le_pow_and_card h hs).1).2.1
    have hd := x4.aux434 h x5 hw (by norm_num) (by norm_num)
      (le_trans (by norm_num) (hQ 58))
    have hdist : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.fn171 60 := by
      have := (abs_le.1 hd.1).2
      rw [hd.2.2.2.2, sub_zero] at this
      linarith
    have h6 : dist (g • R.geZeroSmul q m ω) (R.geZeroSmul q m ω) ≤ m * (7 * K.fn171 60) := by
      unfold FinsetCoordIdxFinset.geZeroSmul
      rw [← (A.smul_eq_smul39 q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 PosPath.o).1]
      refine ((A.pl q).dist_le_dist2 _ _).trans ?_
      rw [FieldSystem.eqEq_smul_eq_smul, ← FieldSystem.smul_eq11, MetricCone.dist_smul_eq_mul_dist, NNReal.coe_natCast]
      exact mul_le_mul_of_nonneg_left hdist m.cast_nonneg
    have h8 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hm : m * Real.log (q : ℕ) ≤ K.divPowDef := hg.hi.trans (sub_le_self _ h.field165.1)
    have x6 := h.mul_le17 (i := 10) (j := 73) (by norm_num)
    calc Real.log (q : ℕ) * dist (g • R.geZeroSmul q m ω) (R.geZeroSmul q m ω)
        ≤ (m * Real.log (q : ℕ)) * (7 * K.fn171 60) := by
          nlinarith [mul_le_mul_of_nonneg_left h6 h8]
      _ ≤ K.divPowDef * (7 * K.fn171 60) := by gcongr
      _ = 7 * (K.fn171 73 * K.J) := by rw [mul_left_comm, K.divPow_mul_eq_add]
      _ ≤ K.fn171 10 * K.J := by nlinarith [h.zero_lt24, h.zero_lt27 73]
  · by_cases hω : ω (G.Struct4.eq38 β) = τ (G.Struct4.eq38 β)
    · exact .inr fun l => (congrArg (fn162 · l) (eq_gt_absInl_dep hs ω β hω)).le
    · exact .inl (hz _ hω)

end MemPosZero

theorem LevelDefImp.LeZeroLevelDefDef.existsEq_of_exists_primesFrame (h : K.LeZeroLevelDefDef) (hs : ZeroLtDep K dep τ)
    (zero_le_eq_gt : List (ι → ℝ≥0)) (M : ℤ) (h6 : zero_le_eq_gt.length ≤ K.Q) (hM : M ≠ 0)
    (h8 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ a : PrimesFrameDep K dep τ, ¬ ((a.q : ℕ) : ℤ) ∣ M ∧
      ∀ ω ∈ zero_le_eq_gt, (∀ l, ω l = τ l ∨ ω l = 0) → a.ExistsEqZero ω := by
  have hu := h.leZero3
  obtain ⟨R⟩ := h.nonempty_finsetCoord_dep hs
  obtain ⟨q, m, hg, hdvd, x2⟩ := h.memPos_and_not_dvd hs R zero_le_eq_gt M h6 hM h8
  obtain ⟨x3, move, x4, hoff⟩ := hg.aux387 hu hs
  have field32 (β : Struct4 dep) : absInlEq20 K dep (absFalseEqGtDep K dep τ (β, true)) + K.field79 ≤
      absInlEq20 K dep (absFalseEqGtDep K dep τ (β, false)) := by
    have htop := (one_le_mulPow_and hs (G.Struct4.eq38 β)).2.1
    have : 0 ≤ (mulPowAdd K τ (G.Struct4.eq38 β) : ℝ) * K.divPowDef := by
      have := hu.zero_lt_divPow; positivity
    have : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := by have := hu.zero_lt24; positivity
    change K.field79 + K.field79 ≤ absInlEq20 K dep (eq4 K dep β (mulPowAdd K τ (G.Struct4.eq38 β)))
    rw [absInl_dep_eq_field β htop]
    linarith [hu.field165.2.2.2.1]
  refine ⟨⟨q, R.fn77 q m, R.fn116, absInlEq20 K dep ∘ absFalseEqGtDep K dep τ,
    fun l => m * mulPowAdd K τ l, move, hg.mem, ((A.pl q).of_dist_le _ 0).2.1, R.locAndCompAbsFalse,
    fun _ => absInl_dep_mem_sizes hu _, field32, x3, x4, fun z hz => (hoff z hz).2, hg.logMul hu hs,
    hg.andIntegral2 hu hs, hg.structDep_absInl_dep_comp hu hs, hg.existsImp_eq_gt_mul hu hs⟩, hdvd, fun ω hω hτ =>
    ⟨R.geZeroSmul q m ω, ((A.pl q).of_dist_le _ 0).2.1, hg.andLevel_geZero hu hs ω hτ (x2 ω hω),
      fun z hz x5 => hg.log_mul_dist_smul hu hs ω z _ x5 (hoff z hz).1⟩⟩

end ExplicitBounds2.ZeroZero2
