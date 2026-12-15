module

public import Arithmetic.CoreLib.Closed2VarPathImp.IntegrableEqGtEqGtOfIntegrableEqImports
public import Arithmetic.CoreLib.NSPred.OfCoordsLeComapApprox
import Arithmetic.CoreLib.NSPred.DistZeroEqLe

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

namespace VarPath
variable {I I' : Finset CoordIdx} {x x' : VarPath CoordIdx} (k : ℕ)
set_option linter.unusedVariables false in
theorem pull_posPath_and_pull_tame (hx : x.PosPath) (h : x.Tame I) : (x.pull k).PosPath ∧ (x.pull k).Tame (CoordIdx.fn190 k I) :=
  NSPred3.pull_posPath_and_pull_tame k h
theorem disjoint6 (h : Disjoint I I') (k' : ℕ) : Disjoint (CoordIdx.fn190 k I) (CoordIdx.fn190 k' I') := by
  refine Finset.disjoint_left.2 fun b hb hb' => ?_
  obtain ⟨n, hn, j, -, rfl⟩ := NSPred3.mem_iff_exists_mem.1 hb
  obtain ⟨n', hn', j', -, e⟩ := NSPred3.mem_iff_exists_mem.1 hb'
  exact Finset.disjoint_left.1 h hn ((NSPred3.eq_and_eq3 e).1 ▸ hn')
theorem add_pull_eq_pull (x x' : VarPath CoordIdx) : (x.add x').pull k = (x.pull k).add (x'.pull k) := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · simp [pull, add, ht]
  · simp only [pull, add, ht.not_ge, ite_false]
    rfl
set_option linter.unusedVariables false in
theorem tameAnd_pull (hx : x.PosPath) (hx' : x'.PosPath) (h : TameAndTame I x x') :
    TameAndTame (CoordIdx.fn190 k I) (x.pull k) (x'.pull k) := by
  obtain ⟨c, on⟩ := NSPred3.pull_posPath_and_pull_tame k h.1
  obtain ⟨c', field137⟩ := NSPred3.pull_posPath_and_pull_tame k h.2.1
  refine ⟨on, field137, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [NSPred3.eq_ofCoords2 c hs]; exact Or.inl le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · rw [NSPred3.eq_ofCoords2 c' ht]; exact Or.inr le_sup_right
  have := h.2.2 s t
  rw [NSPred3.eq440 h.1 hs, NSPred3.eq440 h.2.1 ht] at this
  rw [NSPred3.eq440 on hs, NSPred3.eq440 field137 ht, pull, pull, ite_eq_right hs.not_ge, ite_eq_right ht.not_ge]
  exact this.imp (fun le => NSPred3.aux293 _ le) fun le => NSPred3.aux293 _ le
theorem tendsto_eq_gt_innerOn_pull_atTop_innerOn (hx : x.PosPath) (hx' : x'.PosPath) (h : TameAndTame I x x') :
    Tendsto (fun k => innerOn (CoordIdx.fn190 k I) (x.pull k) (x'.pull k)) atTop (𝓝 (innerOn I x x')) :=
  NSPred3.tendsto_eq_gt_innerOn_pull_atTop_innerOn hx hx' h.1 h.2.1
end VarPath

theorem FinSystemZeroMass.cauchySeq_eq_gt_pull (m : FinSystemZeroMass BitIdx) {x : VarPath CoordIdx} (hx : x.PosPath) :
    CauchySeq fun k => m.F (x.pull k) := by
  obtain ⟨I, h⟩ := hx.1
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨δ, hδ, close⟩ := NSPred3.dist_zeroEq_le m h (half_pos hε)
  have lim : Tendsto (fun k : ℕ => (∑ n ∈ I, Alphabet.size n : ℝ) / 2 ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨k, hk⟩ := (lim.eventually_lt_const hδ).exists
  refine ⟨k, fun k' le => ?_⟩
  have sub := NSPred3.subset3 le (subset_refl I)
  rw [dist_comm]
  exact (close (CoordIdx.fn190 k' I) _ _ (NSPred3.ofCoords_le_comap_approx sub) (NSPred3.ofCoords_le_comap_approx subset_rfl)
    ((NSPred3.prOf_eq_gt_not_ofCoords_approx_le le sub).trans hk.le)).trans_lt (half_lt_self hε)
theorem FinSystemZeroMass.tendsto_eq_gt_dist_of_exists (m : FinSystemZeroMass BitIdx) {I : Finset CoordIdx} {g : Equiv.Perm (Sample CoordIdx)}
    (hg : Renaming g I) : ∃ h : ℕ → Equiv.Perm (Sample BitIdx), (∀ k, IsRenaming (h k)) ∧
      ∀ x : VarPath CoordIdx, x.PosPath → x.Tame I →
        Tendsto (fun k => dist (m.F ((x.move g).pull k)) (m.F ((x.pull k).move (h k)))) atTop (𝓝 0) := by
  obtain ⟨h, eq_gt_eq_gt2, lim⟩ := NSPred3.perm_sample_bitIdx_renaming hg
  refine ⟨h, fun k => ⟨_, eq_gt_eq_gt2 k⟩, fun x _ on => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, close⟩ := NSPred3.dist_zeroEq_le m on (half_pos hε)
  filter_upwards [lim.eventually_lt_const hδ] with k hk
  have le := NSPred3.ofCoords_le_comap_approx (k := k) (I := I) subset_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, NSPred3.pull_eq_eq k x, NSPred3.zeroEq_move_eq_zeroEq]
  exact (close (CoordIdx.fn190 k I) (g.symm ∘ CoordIdx.approx k) _ (fun _ _ e => hg.inv2.2 _ _ (le e))
    (fun a b e => @le ((h k)⁻¹ a) ((h k)⁻¹ b) ((eq_gt_eq_gt2 k).inv2.2 a b e)) hk.le).trans_lt (half_lt_self hε)

end CoreLib
