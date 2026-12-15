module

public import Arithmetic.CoreLib.NSAbsFinEq.Defs
public import Arithmetic.CoreLib.NSAbsFinEq.PrimesFilterEqAnd
public import Arithmetic.CoreLib.NSAbsFinEq.MemEqRange
import Arithmetic.CoreLib.NSAbsFinEq.AbsOneDivLam
import Arithmetic.CoreLib.NSAbsFinEq.MemIffMemPrimeFactors

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq
namespace NSEqGtEq
variable {R : UltrafilterFilterLeAtTopImp} (S : ImpImp5 R) {f : ℕ → ℝ}

theorem le_pow_add_one4 {n : ℕ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ n) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i ^ (n + 1) := by
  obtain ⟨C, hC⟩ := h.bound
  filter_upwards [hC, UltrafilterFilterLeAtTopImp.tendsto_filter_atTop.eventually_ge_atTop C, NSAbsDivLam.one_le11 R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ n)] at hi
  rw [pow_succ']
  exact (le_abs_self _).trans (hi.trans (by gcongr))

theorem le153 (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have le24 := ((tendsto_rpow_atTop (y := 9 / 10) (by norm_num)).comp (UltrafilterFilterLeAtTopImp.tendsto_filter_atTop (R := R))).eventually_ge_atTop C
  filter_upwards [hC, le24, NSAbsDivLam.one_le11 R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ (1 / 10 : ℝ))] at hi
  refine (le_abs_self _).trans (hi.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq ?_))
  rw [Function.comp, ← Real.rpow_add (by linarith)]
  norm_num

theorem lam_pow_le_pow : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i := by
  filter_upwards [R.hU S.atTopLamLe, NSAbsDivLam.one_le11 R] with i hi tendstoAtTop
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  exact (Real.rpow_le_rpow_of_exponent_le tendstoAtTop (by norm_num)).trans_eq (Real.rpow_one _)

variable {S} in
theorem eq_gt_eq_eq_gt_pow {y} (h : S.And2 y) : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 2 := by
  refine h.height.trans (.of_bound' ?_)
  filter_upwards [lam_pow_le_pow S, NSAbsDivLam.one_le11 R] with i hi tendstoAtTop
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), sq (R.J i)]
  gcongr

theorem tendsto_eq_gt_div_lam_pow_filter (c : ℝ) : Tendsto (fun i => c / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (NSAbsDivLam.tendstoLamAtTop S))

variable {S} {P : ℕ → ℕ} {ℓ : ℕ → Nat.Primes} {x z : S.X} {y y' : ℕ → S.A.M.F}

theorem tendsto_eq_gt10 (hP : (fn3.fin P).IsValid R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.Struct41 y x.1) {n}
    (hn : S.EqZeroAndExistsFilter P n) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) (n i (ℓ i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 ((S.fam (.fin P)).field5 x (S.pointOf P n))) := by
  refine ((S.surjExists_fam_fin_pointOf hP).structOneImpEqZeroImp x y n hy hn).congr' (hℓ.mono fun i hi => ?_)
  have log : Real.log (ℓ i) ≠ 0 := (Real.log_pos (by exact_mod_cast (ℓ i).2.one_lt)).ne'
  simp only [hi, ImpImp5.eq274, Finset.sum_singleton, mul_div_mul_left _ _ log]

theorem tendsto_eq_gt_div12 (hP : (fn3.fin P).IsValid R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.Struct41 y x.1)
    (hy' : S.Struct41 y' z.1) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) ((S.A.pl (ℓ i)).eq55 (y' i)) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 ((S.fam (.fin P)).field5 x ((S.fam (.fin P)).ν z))) := by
  obtain ⟨field34, e⟩ := (S.surjExists_fam_fin_pointOf hP).structOneImp z y' hy'
  rw [e]
  refine (tendsto_eq_gt10 hP hℓ hy field34).congr' (hℓ.mono fun i hi => ?_)
  simp only [hi, (ℓ i).2.factorization_self, Nat.cast_one, one_smul]

theorem pred_eq_gt_fieldAdd (x z : S.X) : R.Pred5 fun P => S.eq27.FieldAddField (.fin P) x z := by
  have hy := S.struct_rep_one x
  have hy' := S.struct_rep_one z
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨ρ', integralIn2, x2⟩ := hy'.1.range
  have both : ∀ i, ProjLine.IntegralIn (S.rep x i) (ρ i + ρ' i + 1) ∧ ProjLine.IntegralIn (S.rep z i) (ρ i + ρ' i + 1) :=
    fun i => ⟨(int i).mono (by omega), (integralIn2 i).mono (by omega)⟩
  have small := ImpImp5.along_one_le_one (S := S) (y := S.rep x) (y' := S.rep z) (ρ := fun i => ρ i + ρ' i + 1) (by
    filter_upwards [le153 ((hρ.add x2).add (NSAbsDivLam.eq_gt_eq_filter_eq_gt_pow R 1)), le_pow_add_one4 (eq_gt_eq_eq_gt_pow hy.1),
      le_pow_add_one4 (eq_gt_eq_eq_gt_pow hy'.1)] with i h₁ h₂ h₃
    exact ⟨hy.1.fin i, hy'.1.fin i, (both i).1, (both i).2, by omega, by exact_mod_cast h₁, h₂, h₃⟩)
  refine ((UltrafilterFilterLeAtTopImp.primes_filter_eq_and small).eq_gt_and UltrafilterFilterLeAtTopImp.pred_eq_gt_fin).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ p => ?_
  obtain ⟨n, hn, rfl⟩ := (S.surjExists_fam_fin_pointOf hP).surj p
  have eq := hℓ.mono fun _ => And.left
  have left := ((tendsto_eq_gt10 hP eq hy hn).add (tendsto_eq_gt10 hP eq hy' hn)).sub (tendsto_eq_gt_div_lam_pow_filter S 1)
  rw [sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendsto_eq_gt10 (x := x ⊞ z) hP eq (hy.box hy').1 hn) ?_
  filter_upwards [hℓ, NSAbsDivLam.one_le11 R] with i hi tendstoAtTop
  have col := S.d.add_sub_along_le one_pos (hy.1.fin i) (hy'.1.fin i) (stepEq_one_iff_integralIn.2 (both i).1)
    (stepEq_one_iff_integralIn.2 (both i).2) (ℓ i) (n i (ℓ i)) (hn.1 i _)
  have one : 1 / R.J i ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ tendstoAtTop) (by positivity)
  rw [← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [hi.2.1]) (by positivity)

theorem pred_eq_gt_memEq {σ : Type} [Fintype σ] {Z : σ → impOmegaImp} (eqGt5 : ConeActMulAction.fn2 R Z) :
    R.Pred5 fun P => S.eq27.MemEqZeroDefFintypeImp (.fin P) (Set.range (S.K Z)) := by
  obtain ⟨T, count, dense⟩ := TopologicalSpace.exists_countable_dense (σ × Fin R.n → ℝ≥0)
  have elimEqEqGtEq := UltrafilterFilterLeAtTopImp.Pred5.pred_eq_gt_mem count fun a _ => UltrafilterFilterLeAtTopImp.Pred5.pred_eq_gt_mem count fun b _ =>
    pred_eq_gt_fieldAdd (S.K Z a) (S.K Z b)
  exact (elimEqEqGtEq.eq_gt_and UltrafilterFilterLeAtTopImp.pred_eq_gt_fin).mono fun P ⟨h, hP⟩ =>
    S.eq27.memEq_range hP eqGt5 (S.eq27.fieldAdd hP eqGt5 dense h)

end NSEqGtEq
end CoreLib.NSAbsFinEq
