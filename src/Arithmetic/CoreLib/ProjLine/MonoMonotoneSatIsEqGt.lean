module

public import Arithmetic.CoreLib.ProjLine.BoxProdFinMulEqGt
public import Arithmetic.CoreLib.RFiltration.IntegrableEqGtSub

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

namespace SatIsSaturatedNamespace
theorem le_const_top (𝔟 : SatIsSaturatedNamespace M) : 𝔟 ≤ const ⊤ := fun e => le_top.trans (const_top_sub_unit e).ge
theorem const_bot_le (𝔟 : SatIsSaturatedNamespace M) : const ⊥ ≤ 𝔟 := fun e => (const_bot_sub_unit e).le.trans bot_le
theorem aux_le7 (𝔟 h6 : SatIsSaturatedNamespace M) : 𝔟.aux41 h6 ≤ 𝔟 := fun _ => inf_le_left
theorem aux_le6 (𝔟 h6 : SatIsSaturatedNamespace M) : 𝔟.aux41 h6 ≤ h6 := fun _ => inf_le_right
theorem aux_eq12 {𝔟 h6 : SatIsSaturatedNamespace M} (h : 𝔟 ≤ h6) : 𝔟.aux41 h6 = 𝔟 := SatIsSaturatedNamespace.ext (funext fun e => inf_eq_left.2 (h e))
theorem aux_eq14 {𝔟 h6 : SatIsSaturatedNamespace M} (h : h6 ≤ 𝔟) : 𝔟.aux41 h6 = h6 :=
  SatIsSaturatedNamespace.ext (funext fun e => inf_eq_right.2 (h e))
theorem const_bot_sub_unit_eq_zero : (const (⊥ : M.Sub Unit)).fn262 = 0 := by rw [const_eq_dimOf, FinSystem.dimOf_bot_sub_eq]
end SatIsSaturatedNamespace

namespace Struct21
variable (c c' : Struct21 M)

def mulSum (χ : SatIsSaturatedNamespace M → ℝ) : ℝ := ∫ a, (χ (c.step a) - if a ≤ 0 then χ (SatIsSaturatedNamespace.const ⊤) else 0)

theorem integrable_eq_gt_step3 {χ : SatIsSaturatedNamespace M → ℝ} (h₀ : χ (SatIsSaturatedNamespace.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (SatIsSaturatedNamespace.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact integrable_eq_gt_sub c.anti c.fin (lo := lo) (hi := hi)
    (fun a ha => (SatIsSaturatedNamespace.le_const_top _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha : c.step a ≤ _).antisymm (SatIsSaturatedNamespace.const_bot_le _)) χ h₀

theorem mulSum_eq_mulSum {χ χ' : SatIsSaturatedNamespace M → ℝ} (h : ∀ a, χ (c.step a) = χ' (c.step a)) : c.mulSum χ = c.mulSum χ' := by
  obtain ⟨lo, hlo⟩ := c.low
  simp only [mulSum, ← hlo, h]

theorem mulSum_zero_zero {χ : SatIsSaturatedNamespace M → ℝ} (h : ∀ 𝔟, χ 𝔟 = 0) : c.mulSum χ = 0 := by simp [mulSum, h]

theorem mulSum_le_mulSum {χ χ' : SatIsSaturatedNamespace M → ℝ} (h₀ : χ (SatIsSaturatedNamespace.const ⊥) = 0) (h₀' : χ' (SatIsSaturatedNamespace.const ⊥) = 0)
    (top : χ (SatIsSaturatedNamespace.const ⊤) = χ' (SatIsSaturatedNamespace.const ⊤)) (h : ∀ a, χ (c.step a) ≤ χ' (c.step a)) : c.mulSum χ ≤ c.mulSum χ' :=
  integral_mono (c.integrable_eq_gt_step3 h₀) (c.integrable_eq_gt_step3 h₀') fun a => by
    simp only [top]
    exact sub_le_sub_right (h a) _

theorem mul_mulSum_eq_mulSum (r : ℝ) (χ : SatIsSaturatedNamespace M → ℝ) : r * c.mulSum χ = c.mulSum fun 𝔟 => r * χ 𝔟 := by
  simp only [mulSum, ← integral_const_mul, mul_sub, mul_ite, mul_zero]

open Classical in
theorem mulSum_eq_sum_mem {χ : SatIsSaturatedNamespace M → ℝ} (h₀ : χ (SatIsSaturatedNamespace.const ⊥) = 0) :
    c.mulSum χ = ∑ S ∈ c.fin.toFinset, χ S * c.mulSum fun 𝔟 => if 𝔟 = S then 1 else 0 := by
  have split : ∀ a, ∑ S ∈ c.fin.toFinset, χ S * (if c.step a = S then 1 else 0) = χ (c.step a) := fun a => by simp
  obtain ⟨lo, hlo⟩ := c.low
  simp only [mul_mulSum_eq_mulSum]
  simp only [mulSum]
  rw [← integral_finsetSum _ fun S _ => c.integrable_eq_gt_step3 (χ := fun 𝔟 => χ S * if 𝔟 = S then 1 else 0)
    (by split_ifs with h; exacts [by rw [← h, h₀, zero_mul], mul_zero _])]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [Finset.sum_sub_distrib, split, ← hlo]
  split_ifs
  · rw [split]
  · rw [Finset.sum_const_zero]

theorem tendsto_eq_gt_mulSum {ι : Type*} {l : Filter ι} {χ : ι → SatIsSaturatedNamespace M → ℝ} {χ₀ : SatIsSaturatedNamespace M → ℝ}
    (h₀ : ∀ i, χ i (SatIsSaturatedNamespace.const ⊥) = 0) (h₀' : χ₀ (SatIsSaturatedNamespace.const ⊥) = 0)
    (lim : ∀ a, Tendsto (fun i => χ i (c.step a)) l (𝓝 (χ₀ (c.step a)))) :
    Tendsto (fun i => c.mulSum (χ i)) l (𝓝 (c.mulSum χ₀)) := by
  simp only [fun i => c.mulSum_eq_sum_mem (h₀ i), c.mulSum_eq_sum_mem h₀']
  refine tendsto_finsetSum _ fun S hS => Tendsto.mul_const _ ?_
  obtain ⟨a, rfl⟩ := c.fin.mem_toFinset.1 hS
  exact lim a

theorem eqEq_eq_mulSum_eqEq {g : Matrix (Fin 2) (Fin 2) K} {z : M.F} (top : (SatIsSaturatedNamespace.const ⊤).eqEq3 g z = z.average) :
    c.eqEq3 g z = c.mulSum (·.eqEq3 g z) := by
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [top, le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]

def mulSumEqGt : ℝ := c.mulSum fun 𝔟 => c'.mulSum fun h6 => (𝔟.aux41 h6).fn262
end Struct21

structure MonoMonotoneTop {L : Type*} [ValLattice L] (f : SatIsSaturatedNamespace M → L) (q : ℝ) : Prop where
  mono : Monotone f
  top : f (SatIsSaturatedNamespace.const ⊤) = ⊤
  val_eq : ∀ 𝔟, val (f 𝔟) = q * 𝔟.fn262

theorem monoMonotone_satIs_eq_gt {p : K × K} (hp : p ≠ 0) : MonoMonotoneTop (fun 𝔟 : SatIsSaturatedNamespace M => 𝔟.eq20 p) 1 :=
  ⟨fun _ _ h => SatIsSaturatedNamespace.le244 h p, SatIsSaturatedNamespace.const_eq _ p, fun 𝔟 => (𝔟.dimOf_eq3 hp).trans (one_mul _).symm⟩

theorem monoMonotone_satIs_eq_gt2 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    MonoMonotoneTop (fun 𝔟 : SatIsSaturatedNamespace M => 𝔟.fn125 g q) q :=
  ⟨fun _ _ h => SatIsSaturatedNamespace.le239 h g q, (SatIsSaturatedNamespace.const_eq_boxProd_eq_gt _ hg q).trans boxProd_eq_gt_top, fun 𝔟 => 𝔟.dimOf_eq_mul hg q⟩

namespace MonoMonotoneTop
variable {L : Type*} [ValLattice L] {f : SatIsSaturatedNamespace M → L} {q : ℝ} (h : MonoMonotoneTop f q) {c c' : Struct21 M} {x y : RFiltration L}
include h

theorem aux_le8 (𝔟 h6 : SatIsSaturatedNamespace M) : q * (𝔟.aux41 h6).fn262 ≤ val (f 𝔟 ⊓ f h6) :=
  h.val_eq _ ▸ RFiltration.le79 (le_inf (h.mono (𝔟.aux_le7 h6)) (h.mono (𝔟.aux_le6 h6)))

theorem mul_aux_eq2 {𝔟 h6 : SatIsSaturatedNamespace M} (le : 𝔟 ≤ h6) : q * (𝔟.aux41 h6).fn262 = val (f 𝔟 ⊓ f h6) := by
  rw [SatIsSaturatedNamespace.aux_eq12 le, inf_eq_left.2 (h.mono le), h.val_eq]

theorem mul_aux_eq {𝔟 h6 : SatIsSaturatedNamespace M} (le : h6 ≤ 𝔟) : q * (𝔟.aux41 h6).fn262 = val (f 𝔟 ⊓ f h6) := by
  rw [SatIsSaturatedNamespace.aux_eq14 le, inf_eq_right.2 (h.mono le), h.val_eq]

theorem bot_bot : f (SatIsSaturatedNamespace.const ⊥) = ⊥ := ValLattice.eq_bot6 (by rw [h.val_eq, SatIsSaturatedNamespace.const_bot_sub_unit_eq_zero, mul_zero])

theorem const_bot_eq_zero (S : L) : val (f (SatIsSaturatedNamespace.const ⊥) ⊓ S) = 0 := by rw [h.bot_bot, bot_inf_eq, ValLattice.val_bot]
theorem const_bot_eq_zero2 (S : L) : val (S ⊓ f (SatIsSaturatedNamespace.const ⊥)) = 0 := by rw [inf_comm, h.const_bot_eq_zero]

theorem inner__eq_mulSum_eq_gt_inner__indic (hx : ∀ a, x.step a = f (c.step a)) (y : RFiltration L) :
    inner_ x y = c.mulSum fun 𝔟 => inner_ (RFiltration.indic (f 𝔟)) y := by
  simp only [RFiltration.inner__eq_inner__indic_step_sub x, Struct21.mulSum, hx, h.top, RFiltration.inner__indic_top_eq_average]

theorem inner__eq_mulSum_eq (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    inner_ x y = c.mulSum fun 𝔟 => c'.mulSum fun h6 => val (f 𝔟 ⊓ f h6) := by
  rw [h.inner__eq_mulSum_eq_gt_inner__indic hx]
  refine congrArg _ (funext fun 𝔟 => ?_)
  simp only [inner__eq_inner_ _ y, h.inner__eq_mulSum_eq_gt_inner__indic hy, RFiltration.inner__indic_eq, inf_comm (f 𝔟)]

theorem mul_mulSum_le_inner_ (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    q * c.mulSumEqGt c' ≤ inner_ x y := by
  have bot := fun 𝔟 => (h.mul_aux_eq (SatIsSaturatedNamespace.const_bot_le 𝔟)).trans (h.const_bot_eq_zero2 _)
  have bot' := fun 𝔟 => (h.mul_aux_eq2 (SatIsSaturatedNamespace.const_bot_le 𝔟)).trans (h.const_bot_eq_zero _)
  simp only [h.inner__eq_mulSum_eq hx hy, Struct21.mulSumEqGt, Struct21.mul_mulSum_eq_mulSum]
  exact c.mulSum_le_mulSum (c'.mulSum_zero_zero bot') (c'.mulSum_zero_zero fun _ => h.const_bot_eq_zero _)
    (c'.mulSum_eq_mulSum fun _ => h.mul_aux_eq (SatIsSaturatedNamespace.le_const_top _)) fun a =>
      c'.mulSum_le_mulSum (bot _) (h.const_bot_eq_zero2 _) (h.mul_aux_eq2 (SatIsSaturatedNamespace.le_const_top _)) fun _ => h.aux_le8 _ _

theorem mul_mulSum_eq_nrm (hx : ∀ a, x.step a = f (c.step a)) : q * c.mulSumEqGt c = nrm x ^ 2 := by
  simp only [← inner__eq_nrm_pow2, h.inner__eq_mulSum_eq hx hx, Struct21.mulSumEqGt, Struct21.mul_mulSum_eq_mulSum]
  refine c.mulSum_eq_mulSum fun a => c.mulSum_eq_mulSum fun b => ?_
  rcases le_total a b with le | le
  exacts [h.mul_aux_eq (c.anti le), h.mul_aux_eq2 (c.anti le)]
end MonoMonotoneTop

theorem Struct21.tendsto_onePoint_eq_gt3 [Infinite K] (c c' : Struct21 M) :
    Tendsto (fun s : OnePoint K => inner_ (c.eq20 (pointOf s)) (c'.eq20 (pointOf s))) cofinite (𝓝 (c.mulSumEqGt c')) := by
  have read := fun s => monoMonotone_satIs_eq_gt (M := M) (ne_zero34 s)
  simp only [fun s => (read s).inner__eq_mulSum_eq (c := c) (c' := c') (x := c.eq20 (pointOf s)) (y := c'.eq20 (pointOf s))
    (fun _ => rfl) fun _ => rfl]
  refine c.tendsto_eq_gt_mulSum (fun s => c'.mulSum_zero_zero fun _ => (read s).const_bot_eq_zero _) (c'.mulSum_zero_zero fun 𝔟 => ?_) fun a =>
    c'.tendsto_eq_gt_mulSum (fun s => (read s).const_bot_eq_zero2 _) ?_ fun b => SatIsSaturatedNamespace.tendsto_eq_gt5 (c.deg a) (c'.deg b)
  · rw [SatIsSaturatedNamespace.aux_eq12 (SatIsSaturatedNamespace.const_bot_le _), SatIsSaturatedNamespace.const_bot_sub_unit_eq_zero]
  · rw [SatIsSaturatedNamespace.aux_eq14 (SatIsSaturatedNamespace.const_bot_le _), SatIsSaturatedNamespace.const_bot_sub_unit_eq_zero]

theorem tendsto_eq_gt_one_cofinite {F : K × K → ℝ} {r : ℝ} (h : Tendsto (fun s : OnePoint K => F (pointOf s)) cofinite (𝓝 r)) :
    Tendsto (fun s : K => F (s, 1)) cofinite (𝓝 r) :=
  h.comp OnePoint.coe_injective.tendsto_cofinite

theorem Struct21.limUnder_eq_mulSum [Infinite K] (c c' : Struct21 M) : c.limUnderCofiniteEq c' = c.mulSumEqGt c' :=
  (tendsto_eq_gt_one_cofinite (F := fun p => inner_ (c.eq20 p) (c'.eq20 p)) (c.tendsto_onePoint_eq_gt3 c')).limUnder_eq

end ProjLine
end CoreLib
