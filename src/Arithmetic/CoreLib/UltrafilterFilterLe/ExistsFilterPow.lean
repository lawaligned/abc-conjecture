module

public import Arithmetic.CoreLib.ImpSubFin.Points
public import Arithmetic.CoreLib.Place.LimUnderInclOfTopOne
public import Arithmetic.CoreLib.ImpSubFin.TendstoEqGtLog
public import Arithmetic.CoreLib.ImpSubFin.PullbackFromColsBot

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity

namespace UltrafilterFilterLe
variable {σ : UltrafilterFilterLe} {m m' : ℕ → ℕ}
def ExistsFilterPow (σ : UltrafilterFilterLe) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

theorem one_le18 (σ : UltrafilterFilterLe) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 1 ≤ σ.u J := σ.tendstoAtTop2.eventually_ge_atTop 1

theorem ExistsFilterPow.mono (h : σ.ExistsFilterPow m) (le : ∀ J, m' J ≤ m J) : σ.ExistsFilterPow m' :=
  h.imp fun _ hc => hc.mono fun J tendstoAtTop => (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (le J)) 3).trans tendstoAtTop

theorem ExistsFilterPow.add (h : σ.ExistsFilterPow m) (h' : σ.ExistsFilterPow m') : σ.ExistsFilterPow fun J => m J + m' J := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)) 3
  push_cast
  norm_num at this
  linarith

theorem ExistsFilterPow.eq_gt_mul2 (h : σ.ExistsFilterPow m) (k : ℕ) : σ.ExistsFilterPow fun J => k * m J := by
  obtain ⟨c, hc⟩ := h
  refine ⟨k ^ 3 * c, hc.mono fun J tendstoAtTop => ?_⟩
  push_cast
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left tendstoAtTop (by positivity)

theorem existsFilter_eq_gt_one (σ : UltrafilterFilterLe) : σ.ExistsFilterPow fun _ => 1 := ⟨1, σ.one_le18.mono fun J tendstoAtTop => by simpa using tendstoAtTop⟩

theorem ExistsFilterPow.tendsto_eq_gt_div_zero (h : σ.ExistsFilterPow m) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J| ≤ C * (m J * mulLogMul (m J))) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 0) := by
  have lim := (ImpSubFin.tendsto_eq_gt_mulLog_div_zero h).const_mul C
  rw [mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hf, σ.one_le18] with J tendstoAtTop hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (a := σ.u J) (by linarith), ← mul_div_assoc]
  gcongr

theorem ExistsFilterPow.tendsto_eq_gt_mulLog_div_zero (h : σ.ExistsFilterPow m) : Tendsto (fun J => mulLogMul (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine h.tendsto_eq_gt_div_zero (C := 1) (.of_forall fun J => ?_)
  rw [abs_of_nonneg (zero_le_mulLog _), one_mul]
  rcases Nat.eq_zero_or_pos (m J) with e | e
  · simp [e, mulLogMul]
  · exact le_mul_of_one_le_left (zero_le_mulLog _) (Nat.one_le_cast.2 e)

end UltrafilterFilterLe

namespace ImpSubFin
open GlobalSystem
variable {A : GlobalSystem} {σ : UltrafilterFilterLe} {l : ImpSubFin A σ} {S : ℕ → A.M.Sub Unit}

theorem aux_le_iff_pred {hS : ∀ J, A.Struct70 (S J)} {ϑ : ℝ} :
    fn210 ϑ (aux36 S hS) ≤ l ↔ Pred2 σ S (fun J => zeroLeExp (σ.u J) ϑ • 1) l.S l.t :=
  le_iff_pred.trans (pred_eq_gt_aux (S' := S) (t' := fun J => zeroLeExp (σ.u J) ϑ • 1) fun _ => Fintype.equivFin Unit)

variable {d : DegreeFn A} (R : (eqGtEq6 d σ).Real)
theorem tendsto_eq_gt_prodOne_aux_fromCols_zeroLe (h : l.ExistsSubLe) (hS : ∀ J, A.Struct70 (S J)) (φ : ℝ) :
    Tendsto (fun J => d.prodOneSubDimOf (aux51 (l.S J) (S J)) (Matrix.fromCols (l.t J) (zeroLeExp (σ.u J) φ • 1)) / σ.u J) σ.𝒰
      (𝓝 (R.C.toSubUnitFintype.fn269 (R.U l ⊔ R.C.powerOf (-φ) (R.U (aux36 S hS))))) := by
  have lim := ((h.mono (le_eqGt3 l (fn210 φ (aux36 S hS)))).U R).2.2
  rw [eqGt_eq3, show R.U (fn210 φ (aux36 S hS)) = _ from R.eqPowerOfSub φ _] at lim
  refine lim.congr fun J => ?_
  rw [eqGtEqGt2, prodOne_ofData_impSub_ofData]
  congr 1
  refine prodOne_eq_prodOne d ((Equiv.refl _).sumCongr (Fintype.equivFin Unit)) (struct_aux2 (l.word J) (hS J))
    (fun x => and_congr Iff.rfl mem_aux_one_iff_mem) ?_
  rintro k (i | i) <;> rfl

end ImpSubFin
end CoreLib
