module

public import Arithmetic.CoreLib.Sample

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace NSZeroEqOne
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)

theorem continuous_sumMul : Continuous (sumMulLog v) := by
  unfold sumMulLog
  refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => ?_
  have h : Continuous fun w : Matrix ρ κ ℝ => w j i := (continuous_apply i).comp (continuous_apply j)
  exact (h.mul continuous_const).add (Real.continuous_negMulLog.comp h)

def absZeroLe (sh : κ → ℝ) : Set (Matrix ρ κ ℝ) :=
  {w | (∀ j i, 0 ≤ w j i) ∧ (∀ j i, v j i = 0 → w j i = 0) ∧ (∀ j, ∑ i, w j i = 1) ∧ ∀ i, ∑ j, w j i ≤ sh i}

theorem isClosed_absZero (sh : κ → ℝ) : IsClosed (absZeroLe v sh) := by
  have h : ∀ j i, Continuous fun w : Matrix ρ κ ℝ => w j i := fun j i =>
    (continuous_apply i).comp (continuous_apply j)
  simp only [absZeroLe, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun j => isClosed_iInter fun i => isClosed_le continuous_const (h j i)).inter
    ((isClosed_iInter fun j => isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (h j i) continuous_const).inter
    ((isClosed_iInter fun j => isClosed_eq (continuous_finsetSum _ fun i _ => h j i) continuous_const).inter
    (isClosed_iInter fun i => isClosed_le (continuous_finsetSum _ fun j _ => h j i) continuous_const)))

theorem isCompact_absZero (sh : κ → ℝ) : IsCompact (absZeroLe v sh) := by
  have hc : IsCompact (Set.Icc (fun _ _ => 0) (fun _ _ => 1) : Set (ρ → κ → ℝ)) := isCompact_Icc
  refine hc.of_isClosed_subset (isClosed_absZero v sh) fun w hw => ⟨fun j i => hw.1 j i, fun j i => ?_⟩
  exact (Finset.single_le_sum (fun i _ => hw.1 j i) (Finset.mem_univ i)).trans (hw.2.2.1 j).le

variable {v}

theorem mem_absZero {sh h6 : κ → ℝ} {w : Matrix ρ κ ℝ} (h : NonnegZeroLe2 v sh w) (le : ∀ i, sh i ≤ h6 i) :
    w ∈ absZeroLe v h6 := ⟨h.nonneg, h.supp, h.row, fun i => (h.col i).trans_le (le i)⟩

theorem nonnegZero {sh : κ → ℝ} (hs : ∑ i, sh i ≤ Fintype.card ρ) {w : Matrix ρ κ ℝ}
    (h : w ∈ absZeroLe v sh) : NonnegZeroLe2 v sh w := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun i => ?_⟩
  have e : ∑ i, ∑ j, w j i = Fintype.card ρ := by
    rw [Finset.sum_comm]
    simp [h.2.2.1]
  exact (Finset.sum_eq_sum_iff_of_le fun i _ => h.2.2.2 i).1
    (le_antisymm (Finset.sum_le_sum fun i _ => h.2.2.2 i) (hs.trans e.ge)) i (Finset.mem_univ i)

theorem nonnegZero_and {A : Type*} [Nonempty A] {sh : κ → ℝ} (hs : ∑ i, sh i ≤ Fintype.card ρ) (d : A → ℝ≥0∞)
    (h : ∀ a, ∀ ε > 0, ∃ w ∈ absZeroLe v fun i => sh i + ε,
      d a ≤ ENNReal.ofReal (sumMulLog v w) + ENNReal.ofReal ε) :
    ∃ w, NonnegZeroLe2 v sh w ∧ ∀ a, d a ≤ ENNReal.ofReal (sumMulLog v w) := by
  have one : ∀ a, ∃ w ∈ absZeroLe v sh, d a ≤ ENNReal.ofReal (sumMulLog v w) := fun a => by
    choose w hw hd using fun k : ℕ => h a (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
    have hw₁ : ∀ k, w k ∈ absZeroLe v fun i => sh i + 1 := fun k =>
      ⟨(hw k).1, (hw k).2.1, (hw k).2.2.1, fun i => ((hw k).2.2.2 i).trans <| by
        have : 1 / ((k : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) k]
        linarith⟩
    have : FirstCountableTopology (Matrix ρ κ ℝ) := inferInstanceAs (FirstCountableTopology (ρ → κ → ℝ))
    obtain ⟨w₀, h₀, φ, hφ, lim⟩ := (isCompact_absZero v _).tendsto_subseq hw₁
    have hε : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    refine ⟨w₀, ⟨h₀.1, h₀.2.1, h₀.2.2.1, fun i => ?_⟩, ?_⟩
    · have hc : Continuous fun w : Matrix ρ κ ℝ => ∑ j, w j i :=
        continuous_finsetSum _ fun j _ => (continuous_apply i).comp (continuous_apply j)
      refine le_of_tendsto_of_tendsto' ((hc.tendsto w₀).comp lim) ?_ fun k => (hw (φ k)).2.2.2 i
      simpa using hε.const_add (sh i)
    · refine ge_of_tendsto' (x := atTop) ?_ fun k => hd (φ k)
      simpa using (ENNReal.tendsto_ofReal (((continuous_sumMul v).tendsto w₀).comp lim)).add
        (ENNReal.tendsto_ofReal hε)
  obtain ⟨w₁, h₁, -⟩ := one (Classical.arbitrary A)
  obtain ⟨w, hw, max⟩ := (isCompact_absZero v sh).exists_isMaxOn ⟨w₁, h₁⟩ (continuous_sumMul v).continuousOn
  refine ⟨w, nonnegZero hs hw, fun a => ?_⟩
  obtain ⟨w', h', le⟩ := one a
  exact le.trans (ENNReal.ofReal_le_ofReal (max h'))

end NSZeroEqOne
end CoreLib
