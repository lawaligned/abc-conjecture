module

public import Arithmetic.CoreLib.RFiltration.DenseRFiltrationAbsRange

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace RFiltration.NSAuxAverageEq
variable {L : Type*} [ValLattice L]
open ModularVal

theorem spread_step_lt (x : RFiltration L) {D : Set ℝ} (hD : Dense D) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ D, spread (x.step a) (x.step b) < ε := by
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b := (x.anti.comp_monotone (Subtype.mono_coe _)).directed_ge
  have h6 := ValLattice.isGLB_range_eq_gt dir
  rw [show ⨅ b : Iio a, x.step b = x.step a from ((x.left a).trans iInf_subtype').symm] at h6
  obtain ⟨_, ⟨b₀, rfl⟩, -, h₀⟩ := h6.exists_between (lt_add_of_pos_right _ hε)
  obtain ⟨b, hb, h₁, h₂⟩ := hD.exists_between (show b₀.1 < a from b₀.2)
  refine ⟨b, hb, ?_⟩
  have := le79 (x.anti h₁.le)
  rw [spread_eq_sub (x.anti h₂.le)]
  linarith

theorem isClosed_rFiltration_abs_step_mem {S : Set L} (hS : absExistsZero S ⊆ S) : IsClosed {x : RFiltration L | ∀ a, x.step a ∈ S} := by
  refine IsSeqClosed.isClosed fun x y hx lim a => ?_
  obtain ⟨k, -, conv⟩ := strictMono_and_tendsto_eq_gt_spread_step lim
  have mem : ∀ᵐ b, y.step b ∈ S := by
    filter_upwards [conv] with b hb
    refine hS fun ε hε => ?_
    obtain ⟨n, hn⟩ := (hb.eventually (gt_mem_nhds hε)).exists
    exact ⟨_, hx (k n) b, by rwa [spread_eq_spread2]⟩
  refine hS fun ε hε => ?_
  obtain ⟨b, hb, imp2⟩ := spread_step_lt y (Measure.dense_of_ae mem) a hε
  exact ⟨_, hb, imp2⟩

theorem isClosed_abs_one_le : IsClosed {p : RFiltration L × RFiltration L | p.1 ≤ p.2} := by
  refine IsSeqClosed.isClosed fun p q hp lim => ?_
  obtain ⟨k, hk, x2⟩ := strictMono_and_tendsto_eq_gt_spread_step lim.fst_nhds
  obtain ⟨m, hm, x3⟩ := strictMono_and_tendsto_eq_gt_spread_step (lim.snd_nhds.comp hk.tendsto_atTop)
  have le : ∀ᵐ a, q.1.step a ≤ q.2.step a := by
    filter_upwards [x2, x3] with a h₁ h₂
    exact le160 (h₁.comp hm.tendsto_atTop) h₂ (.of_forall fun n => hp (k (m n)) a)
  exact le134 (Measure.dense_of_ae le) fun _ h => h

end RFiltration.NSAuxAverageEq
end CoreLib
